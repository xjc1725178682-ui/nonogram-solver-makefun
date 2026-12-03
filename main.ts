// Deterministic nonogram solver. Plain JavaScript-compatible TypeScript,
// Node built-ins only. No wall-clock decisions: every search is bounded by
// fixed work budgets, so repeated runs produce byte-identical output.
//
// Method: bitset line-automaton propagation, belief-propagation decimation,
// and a CDCL SAT solver over cell variables with line-automaton theory
// propagation (lazy clause generation), combined in budgeted passes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

// Deterministic nonogram solver. Plain JavaScript-compatible TypeScript,
// Node built-ins only. No wall-clock decisions: search is bounded by fixed
// work budgets, so repeated runs produce byte-identical output.

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// ---------------------------------------------------------------------------
// Parsing
// ---------------------------------------------------------------------------

function clueFeasible(clue, n) {
  if (!clue) return false;
  let sum = 0;
  for (const v of clue) {
    if (!Number.isInteger(v) || v <= 0) return false;
    sum += v;
  }
  return clue.length === 0 || sum + clue.length - 1 <= n;
}

function parseClueLine(line, stripCount) {
  const t = line.trim();
  if (t === '' || t === '-' || t === '_' || t === '.' || t === '0') return [];
  // Strip a leading label such as "row 3:" if present.
  const body = t.replace(/^[A-Za-z][A-Za-z ]*\d*\s*[:=]\s*/, '');
  if (body === '' || body === '-' || body === '_') return [];
  const toks = body.split(/[\s,;|/]+/).filter((x) => x !== '');
  const nums = [];
  for (const tok of toks) {
    if (tok === '-' || tok === '_' || tok === '.') continue;
    if (!/^\d+$/.test(tok)) return null;
    nums.push(Number(tok));
  }
  if (nums.length === 0) return [];
  if (nums.length === 1 && nums[0] === 0) return [];
  let clue = nums.filter((v) => v > 0);
  if (stripCount && nums.length >= 2 && nums[0] === nums.length - 1) {
    clue = nums.slice(1).filter((v) => v > 0);
  }
  return clue;
}

function scoreParse(rows, cols, w, h) {
  if (!rows || !cols || rows.length !== h || cols.length !== w) return -Infinity;
  let sr = 0;
  let sc = 0;
  for (const c of rows) {
    if (!clueFeasible(c, w)) return -Infinity;
    sr += c.reduce((a, b) => a + b, 0);
  }
  for (const c of cols) {
    if (!clueFeasible(c, h)) return -Infinity;
    sc += c.reduce((a, b) => a + b, 0);
  }
  // Exact filled-cell agreement is the strongest signal that the encoding
  // (plain vs leading-count, blank handling) was read correctly.
  return sr === sc ? 1000000 + sr : -Math.abs(sr - sc);
}

export function parsePuzzle(text) {
  const rawLines = String(text).split(/\r?\n/);
  let headerIdx = -1;
  let w = 0;
  let h = 0;
  for (let i = 0; i < rawLines.length; i++) {
    const nums = rawLines[i].match(/\d+/g);
    if (nums && nums.length >= 2) {
      w = Number(nums[0]);
      h = Number(nums[1]);
      if (w > 0 && h > 0 && w <= 500 && h <= 500) {
        headerIdx = i;
        break;
      }
    }
  }
  if (headerIdx < 0) return null;
  let rest = rawLines.slice(headerIdx + 1);
  while (rest.length && rest[rest.length - 1].trim() === '') rest.pop();

  const isLabel = (l) => {
    const t = l.trim();
    return t !== '' && !/\d/.test(t) && t !== '-' && t !== '_' && t !== '.';
  };
  const variants = [];
  const seen = new Set();
  const addVariant = (lines) => {
    const key = lines.join('\n');
    if (!seen.has(key)) {
      seen.add(key);
      variants.push(lines);
    }
  };
  addVariant(rest);
  addVariant(rest.filter((l) => l.trim() !== ''));
  addVariant(rest.filter((l) => !isLabel(l)));
  addVariant(rest.filter((l) => !isLabel(l) && l.trim() !== ''));
  // One blank separator line somewhere (e.g. between row and column clues).
  for (let i = 0; i < rest.length; i++) {
    if (rest[i].trim() === '') addVariant(rest.slice(0, i).concat(rest.slice(i + 1)));
  }

  let best = null;
  let bestScore = -Infinity;
  for (const lines of variants) {
    if (lines.length !== h + w) continue;
    for (const stripCount of [false, true]) {
      const rows = lines.slice(0, h).map((l) => parseClueLine(l, stripCount));
      const cols = lines.slice(h).map((l) => parseClueLine(l, stripCount));
      if (rows.includes(null) || cols.includes(null)) continue;
      const s = scoreParse(rows, cols, w, h);
      if (s > bestScore) {
        bestScore = s;
        best = { width: w, height: h, rows, cols };
      }
    }
  }
  if (best && bestScore > 0) return best;

  // Last resort: all clue numbers in one stream, one clue per line assumed
  // impossible; also try interpreting the header as height width only if the
  // stated order produced nothing feasible at all.
  if (!best) {
    const lines = rest.filter((l) => !isLabel(l) && l.trim() !== '');
    if (lines.length === h + w) {
      for (const stripCount of [false, true]) {
        const rows = lines.slice(0, w).map((l) => parseClueLine(l, stripCount));
        const cols = lines.slice(w).map((l) => parseClueLine(l, stripCount));
        if (rows.includes(null) || cols.includes(null)) continue;
        const s = scoreParse(rows, cols, h, w);
        if (s > bestScore) {
          bestScore = s;
          best = { width: h, height: w, rows, cols, swapped: true };
        }
      }
    }
  }
  if (best) return best;
  return { width: w, height: h, rows: null, cols: null };
}


// Bitset line DP + propagation + probing + DFS
const W3=3;          // mask words (96 bits)
const C8=12;         // 8-state chunks

export class FastLine {
  constructor(clue){
    this.clue=clue; this.k=clue.length;
    this.offsets=[]; let s=0;
    for(let b=0;b<this.k;b++){this.offsets.push(s);s+=clue[b]+1;}
    this.terminal=s; this.states=s+1;
    this.trans=new Int32Array(this.states*2).fill(-1);
    for(let b=0;b<this.k;b++){
      const len=clue[b];
      for(let r=0;r<=len;r++){
        const id=this.offsets[b]+r;
        if(r===0)this.trans[id*2+EMPTY]=id;
        else if(r===len)this.trans[id*2+EMPTY]=b+1<this.k?this.offsets[b+1]:this.terminal;
        if(r<len)this.trans[id*2+FILLED]=id+1;
      }
    }
    this.trans[this.terminal*2+EMPTY]=this.terminal;
    this.start=this.k>0?this.offsets[0]:this.terminal;
    this.acceptMask=new Uint32Array(W3);
    const setBit=(m,st)=>{m[st>>5]|=1<<(st&31);};
    setBit(this.acceptMask,this.terminal);
    if(this.k>0)setBit(this.acceptMask,this.offsets[this.k-1]+clue[this.k-1]);
    // tables[v][chunk8][byte] -> mask
    this.transTable=new Uint32Array(2*C8*256*W3);
    this.predTable=new Uint32Array(2*C8*256*W3);
    for(let v=0;v<2;v++)for(let chunk=0;chunk<C8;chunk++){
      for(let byte=1;byte<256;byte++){
        const low=byte&-byte, bit=31-Math.clz32(low), prev=byte^low;
        const state=chunk*8+bit;
        const base=((v*C8+chunk)*256+byte)*W3;
        const pbase=((v*C8+chunk)*256+prev)*W3;
        for(let w=0;w<W3;w++){
          this.transTable[base+w]=this.transTable[pbase+w];
          this.predTable[base+w]=this.predTable[pbase+w];
        }
        if(state<this.states){
          const dest=this.trans[state*2+v];
          if(dest>=0)this.transTable[base+(dest>>5)]|=1<<(dest&31);
          for(let src=0;src<this.states;src++)
            if(this.trans[src*2+v]===state)this.predTable[base+(src>>5)]|=1<<(src&31);
        }
      }
    }
  }
}

function mapMask(table,v,src,srcOff,dst,dstOff){
  let a=0,b=0,c=0;
  for(let chunk=0;chunk<C8;chunk++){
    const byte=(src[srcOff+(chunk>>2)]>>>((chunk&3)*8))&255;
    if(!byte)continue;
    const base=((v*C8+chunk)*256+byte)*W3;
    a|=table[base];b|=table[base+1];c|=table[base+2];
  }
  dst[dstOff]=a;dst[dstOff+1]=b;dst[dstOff+2]=c;
}

export class FastSolver {
  constructor(p){
    this.w=p.width;this.h=p.height;this.p=p;
    this.rowLines=p.rows.map(c=>new FastLine(c));
    this.colLines=p.cols.map(c=>new FastLine(c));
    this.rowSum=p.rows.map(c=>c.reduce((a,b)=>a+b,0));
    this.colSum=p.cols.map(c=>c.reduce((a,b)=>a+b,0));
    this.maxN=Math.max(this.w,this.h);
    this.fwd=new Uint32Array((this.maxN+1)*W3);
    this.nextMask=new Uint32Array(this.maxN*2*W3); // per pos, per value
    this.vals=new Int8Array(this.maxN);
    this.before=new Int8Array(this.maxN);
    this.queue=new Int32Array(this.h+this.w);
    this.inQueue=new Uint8Array(this.h+this.w);
    this.work=0;this.budget=Infinity;this.nodes=0;
    this.bestGrid=null;this.bestKnown=-1;
    this.rngState=1;
  }
  // returns -1 contradiction else #changed; writes forced cells into grid
  solveLine(grid,isRow,idx){
    const n=isRow?this.w:this.h;
    const line=isRow?this.rowLines[idx]:this.colLines[idx];
    this.work+=n;
    const vals=this.vals;
    if(isRow){const base=idx*this.w;for(let i=0;i<n;i++)vals[i]=grid[base+i];}
    else for(let i=0;i<n;i++)vals[i]=grid[i*this.w+idx];
    const fwd=this.fwd,nextMask=this.nextMask;
    fwd.fill(0,0,(n+1)*W3);
    fwd[line.start>>5]=1<<(line.start&31);
    for(let i=0;i<n;i++){
      const cur=i*W3,nxt=(i+1)*W3;
      mapMask(line.transTable,EMPTY,fwd,cur,nextMask,(i*2+EMPTY)*W3);
      mapMask(line.transTable,FILLED,fwd,cur,nextMask,(i*2+FILLED)*W3);
      const v=vals[i];
      if(v!==FILLED){fwd[nxt]|=nextMask[(i*2+EMPTY)*W3];fwd[nxt+1]|=nextMask[(i*2+EMPTY)*W3+1];fwd[nxt+2]|=nextMask[(i*2+EMPTY)*W3+2];}
      if(v!==EMPTY){fwd[nxt]|=nextMask[(i*2+FILLED)*W3];fwd[nxt+1]|=nextMask[(i*2+FILLED)*W3+1];fwd[nxt+2]|=nextMask[(i*2+FILLED)*W3+2];}
      if(!(fwd[nxt]|fwd[nxt+1]|fwd[nxt+2]))return -1;
    }
    // backward pass
    let b0=line.acceptMask[0],b1=line.acceptMask[1],b2=line.acceptMask[2];
    if(!((fwd[n*W3]&b0)|(fwd[n*W3+1]&b1)|(fwd[n*W3+2]&b2)))return -1;
    let changed=0;
    const bwdNext=new Uint32Array(W3),bwdCur=new Uint32Array(W3),tmp=new Uint32Array(W3);
    for(let i=n-1;i>=0;i--){
      bwdNext[0]=b0;bwdNext[1]=b1;bwdNext[2]=b2;
      if(vals[i]===UNKNOWN){
        const eOff=(i*2+EMPTY)*W3,fOff=(i*2+FILLED)*W3;
        const canE=((nextMask[eOff]&b0)|(nextMask[eOff+1]&b1)|(nextMask[eOff+2]&b2))!==0;
        const canF=((nextMask[fOff]&b0)|(nextMask[fOff+1]&b1)|(nextMask[fOff+2]&b2))!==0;
        if(!canE&&!canF)return -1;
        if(canE!==canF){
          const nv=canF?FILLED:EMPTY;
          if(isRow)grid[idx*this.w+i]=nv;else grid[i*this.w+idx]=nv;
          changed++;
        }
      }
      // bwdCur = pred_empty(bwdNext) if empty allowed, union pred_filled if allowed
      bwdCur[0]=bwdCur[1]=bwdCur[2]=0;
      if(vals[i]!==FILLED){mapMask(line.predTable,EMPTY,bwdNext,0,tmp,0);bwdCur[0]|=tmp[0];bwdCur[1]|=tmp[1];bwdCur[2]|=tmp[2];}
      if(vals[i]!==EMPTY){mapMask(line.predTable,FILLED,bwdNext,0,tmp,0);bwdCur[0]|=tmp[0];bwdCur[1]|=tmp[1];bwdCur[2]|=tmp[2];}
      b0=bwdCur[0];b1=bwdCur[1];b2=bwdCur[2];
      if(!(b0|b1|b2))return -1;
    }
    return changed;
  }
  propagate(grid,seedLines){
    const total=this.h+this.w;
    this.inQueue.fill(0);
    let qh=0,qt=0,qn=0;
    const push=(l)=>{if(!this.inQueue[l]){this.inQueue[l]=1;this.queue[qt]=l;qt=(qt+1)%total;qn++;}};
    if(seedLines)for(const l of seedLines)push(l);
    else for(let l=0;l<total;l++)push(l);
    while(qn>0){
      if(this.work>this.budget)return false;
      const line=this.queue[qh];qh=(qh+1)%total;qn--;this.inQueue[line]=0;
      const isRow=line<this.h,idx=isRow?line:line-this.h;
      const n=isRow?this.w:this.h,before=this.before;
      if(isRow){const base=idx*this.w;for(let i=0;i<n;i++)before[i]=grid[base+i];}
      else for(let i=0;i<n;i++)before[i]=grid[i*this.w+idx];
      const changed=this.solveLine(grid,isRow,idx);
      if(changed<0)return false;
      if(changed>0)for(let i=0;i<n;i++){
        const now=isRow?grid[idx*this.w+i]:grid[i*this.w+idx];
        if(now!==before[i])push(isRow?this.h+i:i);
      }
    }
    return true;
  }
  unknownCount(grid){let u=0;for(let i=0;i<grid.length;i++)if(grid[i]===UNKNOWN)u++;return u;}
  noteBest(grid){const known=grid.length-this.unknownCount(grid);if(known>this.bestKnown){this.bestKnown=known;this.bestGrid=Int8Array.from(grid);}}
  candidates(grid,limit){
    const rowU=new Int32Array(this.h),colU=new Int32Array(this.w),rowF=new Int32Array(this.h),colF=new Int32Array(this.w);
    for(let r=0;r<this.h;r++){const base=r*this.w;for(let c=0;c<this.w;c++){const v=grid[base+c];if(v===UNKNOWN){rowU[r]++;colU[c]++;}else if(v===FILLED){rowF[r]++;colF[c]++;}}}
    const scored=[];
    for(let r=0;r<this.h;r++){
      if(!rowU[r])continue;const base=r*this.w;
      for(let c=0;c<this.w;c++){
        if(grid[base+c]!==UNKNOWN||!colU[c])continue;
        const score=1/rowU[r]+1/colU[c]+2/(rowU[r]+colU[c]);
        const p=((this.rowSum[r]-rowF[r])/rowU[r]+(this.colSum[c]-colF[c])/colU[c])/2;
        scored.push({idx:base+c,r,c,score,p});
      }
    }
    scored.sort((a,b)=>b.score-a.score||a.idx-b.idx);
    return scored.slice(0,limit);
  }
  // Probe up to maxCells candidates (Infinity = all unknown, best-first).
  probe(grid,maxCells){
    const cands=this.candidates(grid,maxCells===Infinity?grid.length:maxCells);
    let progress=false;
    for(const cand of cands){
      if(this.work>this.budget)break;
      if(grid[cand.idx]!==UNKNOWN)continue;
      const results=[];
      for(const v of [FILLED,EMPTY]){
        const copy=Int8Array.from(grid);copy[cand.idx]=v;
        results.push(this.propagate(copy,[cand.r,this.h+cand.c])?copy:null);
        if(this.work>this.budget)break;
      }
      const [a,b]=results;
      if(!a&&!b)return 'contradiction';
      if(!a||!b){grid.set(a||b);progress=true;if(!this.propagate(grid))return 'contradiction';continue;}
      let applied=false;
      for(let i=0;i<grid.length;i++)
        if(grid[i]===UNKNOWN&&a[i]!==UNKNOWN&&a[i]===b[i]){grid[i]=a[i];applied=true;}
      if(applied){progress=true;if(!this.propagate(grid))return 'contradiction';}
    }
    return progress?'progress':'none';
  }
  rand(){let a=this.rngState|0;a=(a+0x6d2b79f5)|0;this.rngState=a;let t=Math.imul(a^(a>>>15),1|a);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296;}
  dfs(grid,depth,probeDepth,probeCells,topK=1){
    if(this.work>this.budget)return null;
    this.nodes++;
    if(probeDepth>0&&depth<probeDepth){
      let rounds=0;
      while(rounds++<3){
        const res=this.probe(grid,probeCells);
        if(res==='contradiction')return null;
        if(res==='none')break;
        if(this.work>this.budget)return null;
      }
    }
    const unknown=this.unknownCount(grid);this.noteBest(grid);
    if(unknown===0)return grid;
    const cands=this.candidates(grid,Math.max(1,topK));
    if(!cands.length)return grid;
    let cand=cands[0];
    if(topK>1&&cands.length>1){
      let total=0;for(const c of cands)total+=c.score;
      let x=this.rand()*total;
      for(const c of cands){x-=c.score;if(x<=0){cand=c;break;}}
    }
    const firstFilled=topK>1?this.rand()<0.25+0.5*cand.p:cand.p>=0.5;
    for(const v of firstFilled?[FILLED,EMPTY]:[EMPTY,FILLED]){
      const copy=Int8Array.from(grid);copy[cand.idx]=v;
      if(this.propagate(copy,[cand.r,this.h+cand.c])){
        const solved=this.dfs(copy,depth+1,probeDepth,probeCells,topK);
        if(solved)return solved;
      }
      if(this.work>this.budget)return null;
    }
    return null;
  }
  solve(budget,probeDepth=2,probeCells=16,seed=1,topK=1){
    this.rngState=seed>>>0||1;this.work=0;this.nodes=0;this.budget=budget;
    const grid=new Int8Array(this.w*this.h).fill(UNKNOWN);
    if(!this.propagate(grid)){this.noteBest(grid);return null;}
    this.noteBest(grid);
    if(this.unknownCount(grid)===0)return grid;
    return this.dfs(grid,0,probeDepth,probeCells,topK);
  }
  verify(grid){
    const runs=(vals)=>{const out=[];let run=0;for(const v of vals){if(v===FILLED)run++;else if(run){out.push(run);run=0;}}if(run)out.push(run);return out;};
    const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
    for(let r=0;r<this.h;r++){const vals=[];for(let c=0;c<this.w;c++)vals.push(grid[r*this.w+c]);if(!eq(runs(vals),this.p.rows[r]))return false;}
    for(let c=0;c<this.w;c++){const vals=[];for(let r=0;r<this.h;r++)vals.push(grid[r*this.w+c]);if(!eq(runs(vals),this.p.cols[c]))return false;}
    return true;
  }
}


class BpSolver {
  constructor(p,opts={}){
    this.p=p;this.w=p.width;this.h=p.height;this.N=this.w*this.h;
    this.opts=Object.assign({iterations:30,damping:0.5,fixFrac:0.02,seed:1,noise:0},opts);
    this.rowLines=p.rows.map(c=>new FastLine(c));
    this.colLines=p.cols.map(c=>new FastLine(c));
    this.maxS=Math.max(...this.rowLines.concat(this.colLines).map(l=>l.states));
    this.maxN=Math.max(this.w,this.h);
    this.alpha=new Float64Array((this.maxN+1)*this.maxS);
    this.beta=new Float64Array((this.maxN+1)*this.maxS);
    this.rowMsg=new Float64Array(this.N);
    this.colMsg=new Float64Array(this.N);
    const rowSum=p.rows.map(c=>c.reduce((a,b)=>a+b,0));
    const colSum=p.cols.map(c=>c.reduce((a,b)=>a+b,0));
    let rngState=(this.opts.seed>>>0)||1;
    this.rand=()=>{let a=rngState|0;a=(a+0x6d2b79f5)|0;rngState=a;let t=Math.imul(a^(a>>>15),1|a);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296;};
    for(let r=0;r<this.h;r++)for(let c=0;c<this.w;c++){
      const i=r*this.w+c;
      this.rowMsg[i]=rowSum[r]/this.w;
      this.colMsg[i]=colSum[c]/this.h;
      if(this.opts.noise){
        this.rowMsg[i]=clamp01(this.rowMsg[i]+this.opts.noise*(this.rand()-0.5));
        this.colMsg[i]=clamp01(this.colMsg[i]+this.opts.noise*(this.rand()-0.5));
      }
    }
    this.assign=new Int8Array(this.N).fill(-1);
    this.work=0;this.budget=opts.budget??Infinity;
  }
  // One factor update. isRow: update rowMsg from colMsg incoming, or vice versa.
  updateLine(isRow,idx){
    const n=isRow?this.w:this.h;
    const line=isRow?this.rowLines[idx]:this.colLines[idx];
    const S=line.states,trans=line.trans;
    const alpha=this.alpha,beta=this.beta;
    this.work+=n*S;
    const cellAt=(i)=>isRow?idx*this.w+i:i*this.w+idx;
    const incoming=(i)=>{
      const cell=cellAt(i);
      if(this.assign[cell]!==-1)return this.assign[cell];
      return isRow?this.colMsg[cell]:this.rowMsg[cell];
    };
    alpha.fill(0,0,(n+1)*S);beta.fill(0,0,(n+1)*S);
    alpha[line.start]=1;
    for(let i=0;i<n;i++){
      const p=incoming(i),w0=1-p,w1=p;
      let sum=0;
      for(let s=0;s<S;s++){
        const a=alpha[i*S+s];if(!a)continue;
        let t=trans[s*2];if(t>=0&&w0>0){alpha[(i+1)*S+t]+=a*w0;}
        t=trans[s*2+1];if(t>=0&&w1>0){alpha[(i+1)*S+t]+=a*w1;}
      }
      for(let s=0;s<S;s++)sum+=alpha[(i+1)*S+s];
      if(sum>0)for(let s=0;s<S;s++)alpha[(i+1)*S+s]/=sum;
      else return false;
    }
    for(let s=0;s<S;s++)if(line.acceptMask[s>>5]&(1<<(s&31)))beta[n*S+s]=1;
    for(let i=n-1;i>=0;i--){
      const p=incoming(i),w0=1-p,w1=p;
      let sum=0;
      for(let s=0;s<S;s++){
        let val=0;
        let t=trans[s*2];if(t>=0)val+=w0*beta[(i+1)*S+t];
        t=trans[s*2+1];if(t>=0)val+=w1*beta[(i+1)*S+t];
        beta[i*S+s]=val;sum+=val;
      }
      if(sum>0)for(let s=0;s<S;s++)beta[i*S+s]/=sum;
      else return false;
    }
    const damp=this.opts.damping;
    for(let i=0;i<n;i++){
      const cell=cellAt(i);
      if(this.assign[cell]!==-1)continue;
      let m0=0,m1=0;
      for(let s=0;s<S;s++){
        const a=alpha[i*S+s];if(!a)continue;
        let t=trans[s*2];if(t>=0)m0+=a*beta[(i+1)*S+t];
        t=trans[s*2+1];if(t>=0)m1+=a*beta[(i+1)*S+t];
      }
      if(m0+m1<=0)return false;
      const computed=m1/(m0+m1);
      const target=isRow?this.rowMsg:this.colMsg;
      const old=target[cell];
      const lo=logit(old),lc=logit(clamp01(computed));
      target[cell]=sigmoid((1-damp)*lo+damp*lc);
    }
    return true;
  }
  runBp(iterations){
    const lines=[];
    for(let r=0;r<this.h;r++)lines.push([true,r]);
    for(let c=0;c<this.w;c++)lines.push([false,c]);
    for(let it=0;it<iterations;it++){
      // deterministic shuffle
      for(let i=lines.length-1;i>0;i--){const j=(this.rand()*(i+1))|0;[lines[i],lines[j]]=[lines[j],lines[i]];}
      for(const [isRow,idx] of lines){if(this.work>this.budget)return false;if(!this.updateLine(isRow,idx))return false;}
    }
    return true;
  }
  beliefs(){
    const b=new Float64Array(this.N);
    for(let i=0;i<this.N;i++){
      if(this.assign[i]!==-1){b[i]=this.assign[i];continue;}
      const lo=logit(clamp01(this.rowMsg[i]))+logit(clamp01(this.colMsg[i]));
      b[i]=sigmoid(lo);
    }
    return b;
  }
  solve(maxRounds=100){
    const fast=new FastSolver(this.p);
    // initial line propagation
    if(!fast.propagate(this.assign))return null;
    for(let round=0;round<maxRounds;round++){
      const unknown=[];
      for(let i=0;i<this.N;i++)if(this.assign[i]===-1)unknown.push(i);
      if(!unknown.length)return this.assign;
      if(this.opts.stopAtUnknownFrac&&unknown.length<=this.N*this.opts.stopAtUnknownFrac)return this.assign;
      if(!this.runBp(this.opts.iterations))return null;
      const b=this.beliefs();
      unknown.sort((x,y)=>Math.abs(logit(clamp01(b[y])))-Math.abs(logit(clamp01(b[x]))));
      const fixCount=Math.max(5,Math.ceil(unknown.length*this.opts.fixFrac));
      for(let k=0;k<Math.min(fixCount,unknown.length);k++){
        const cell=unknown[k];
        this.assign[cell]=b[cell]>=0.5?1:0;
      }
      if(!fast.propagate(this.assign))return null;
    }
    return null;
  }
}
function clamp01(x){return Math.min(1-1e-9,Math.max(1e-9,x));}
function logit(p){return Math.log(p/(1-p));}
function sigmoid(x){return 1/(1+Math.exp(-x));}

// CDCL SAT solver over cell variables + nonogram line propagators
// (lazy clause generation). Reasons for theory propagations are clauses over
// the assigned cells of the line.
class CdclNonogram {
  constructor(p,opts={}){ this.opts=opts;
    this.p=p;this.w=p.width;this.h=p.height;this.N=this.w*this.h;
    this.rowLines=p.rows.map(c=>new FastLine(c));
    this.colLines=p.cols.map(c=>new FastLine(c));
    this.maxN=Math.max(this.w,this.h);
    this.fwd=new Uint32Array((this.maxN+1)*W3);
    this.nextMask=new Uint32Array(this.maxN*2*W3);
    this.vals=new Int8Array(this.maxN);
    // CDCL state
    this.assign=new Int8Array(this.N).fill(-1);
    this.level=new Int32Array(this.N);
    this.reason=new Array(this.N).fill(null); // clause lits array, [0]=propagated lit
    this.reasonLine=new Int32Array(this.N).fill(-1);
    this.phase=new Int8Array(this.N);
    this.activity=new Float64Array(this.N);
    const rowSlack=p.rows.map(c=>this.w-(c.reduce((a,b)=>a+b,0)+Math.max(0,c.length-1)));
    const colSlack=p.cols.map(c=>this.h-(c.reduce((a,b)=>a+b,0)+Math.max(0,c.length-1)));
    const rowSum=p.rows.map(c=>c.reduce((a,b)=>a+b,0));
    const colSum=p.cols.map(c=>c.reduce((a,b)=>a+b,0));
    let rngState=(opts.seed??1)>>>0||1;
    const rand=()=>{let a=rngState|0;a=(a+0x6d2b79f5)|0;rngState=a;let t=Math.imul(a^(a>>>15),1|a);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296;};
    for(let r=0;r<this.h;r++)for(let c=0;c<this.w;c++){
      const i=r*this.w+c;
      this.activity[i]=1/(rowSlack[r]+colSlack[c]+2);
      if(opts.actJitter)this.activity[i]*=Math.exp(opts.actJitter*(rand()-0.5));
      const pr=rowSum[r]/this.w,pc=colSum[c]/this.h;
      this.phase[i]=(pr+pc)/2>=0.5?1:0;
      if(opts.phaseRand&&rand()<opts.phaseRand)this.phase[i]^=1;
      if(opts.phaseMode==='filled')this.phase[i]=1;
      if(opts.phaseMode==='empty')this.phase[i]=0;
      if(opts.phaseArray)this.phase[i]=opts.phaseArray[i];
      if(opts.activityBoost)this.activity[i]+=opts.activityBoost[i];
    }
    this.trail=[];this.trailLim=[];this.qhead=0;
    this.clauses=[]; // {lits, lbd}
    this.watches=Array.from({length:2*this.N},()=>[]);
    this.dirty=new Uint8Array(this.h+this.w);
    this.dirtyQueue=[];
    this.conflicts=0;this.decisions=0;this.propagations=0;this.theoryProps=0;this.lineAnalyses=0;
    this.work=0;this.budget=Infinity;
    this.varInc=1;
    this.seen=new Uint8Array(this.N);
    this.assignedBuf=new Int32Array(this.maxN);
    this.forcedCellBuf=new Int32Array(this.maxN);
    this.forcedValBuf=new Int8Array(this.maxN);
    this.bwdNextBuf=new Uint32Array(W3);
    this.tmpBuf=new Uint32Array(W3);
    this.dirtyHead=0;
    this.pool=new Int32Array(1<<16);this.poolLen=0;
    this.trailPoolMark=[];
    this.minConflict=opts.minConflict??false;
    this.minReason=opts.minReason??false;
    // var heap
    this.heap=[];this.heapPos=new Int32Array(this.N).fill(-1);
    for(let v=0;v<this.N;v++){this.heapPos[v]=this.heap.length;this.heap.push(v);}
    for(let i=(this.heap.length>>1)-1;i>=0;i--)this.heapDown(i);
  }
  heapLess(a,b){return this.activity[a]>this.activity[b]||(this.activity[a]===this.activity[b]&&a<b);}
  heapSwap(i,j){const a=this.heap[i],b=this.heap[j];this.heap[i]=b;this.heap[j]=a;this.heapPos[a]=j;this.heapPos[b]=i;}
  heapUp(i){while(i>0){const p=(i-1)>>1;if(!this.heapLess(this.heap[i],this.heap[p]))break;this.heapSwap(i,p);i=p;}}
  heapDown(i){const n=this.heap.length;for(;;){let m=i;const l=2*i+1,r=l+1;if(l<n&&this.heapLess(this.heap[l],this.heap[m]))m=l;if(r<n&&this.heapLess(this.heap[r],this.heap[m]))m=r;if(m===i)break;this.heapSwap(i,m);i=m;}}
  heapInsert(v){if(this.heapPos[v]>=0)return;this.heapPos[v]=this.heap.length;this.heap.push(v);this.heapUp(this.heap.length-1);}
  heapRemove(v){const i=this.heapPos[v];if(i<0)return;const last=this.heap.pop();this.heapPos[v]=-1;if(i<this.heap.length){this.heap[i]=last;this.heapPos[last]=i;if(i>0&&this.heapLess(last,this.heap[(i-1)>>1]))this.heapUp(i);else this.heapDown(i);}}
  decisionLevel(){return this.trailLim.length;}
  litValue(lit){
    const a=this.assign[lit>>1];
    if(a===-1)return -1;
    return a===(lit&1)?1:0;
  }
  poolAppend(lits){
    const mark=this.poolLen;
    if(this.poolLen+lits.length>this.pool.length){
      const np=new Int32Array(Math.max(this.pool.length*2,this.poolLen+lits.length));
      np.set(this.pool.subarray(0,this.poolLen));this.pool=np;
    }
    this.pool.set(lits,this.poolLen);this.poolLen+=lits.length;
    return{view:this.pool.subarray(mark,this.poolLen),mark};
  }
  enqueue(lit,reason,poolMark,lineIdx=-1){
    const v=lit>>1,val=lit&1;
    const cur=this.assign[v];
    if(cur!==-1)return cur===val;
    this.assign[v]=val;
    this.heapRemove(v);
    this.level[v]=this.decisionLevel();
    this.reason[v]=reason;
    this.reasonLine[v]=lineIdx;
    this.trail.push(lit);
    this.trailPoolMark.push(poolMark===undefined?this.poolLen:poolMark);
    const r=(v/this.w)|0,c=v%this.w;
    if(!this.dirty[r]){this.dirty[r]=1;this.dirtyQueue.push(r);}
    const cl=this.h+c;
    if(!this.dirty[cl]){this.dirty[cl]=1;this.dirtyQueue.push(cl);}
    return true;
  }
  addClause(lits,lbd){
    const clause={lits,lbd};
    const idx=this.clauses.length;
    this.clauses.push(clause);
    if(lits.length===1){
      this.watches[lits[0]^1].push(idx);
    }else{
      this.watches[lits[0]^1].push(idx);
      this.watches[lits[1]^1].push(idx);
    }
    return clause;
  }
  // Boolean clause propagation. Returns conflict clause lits or null.
  propagateClauses(){
    while(this.qhead<this.trail.length){
      const p=this.trail[this.qhead++];
      this.propagations++;
      const falseLit=p^1;
      const ws=this.watches[p];
      let i=0,j=0;
      while(i<ws.length){
        const cIdx=ws[i++];
        const clause=this.clauses[cIdx];
        const lits=clause.lits;
        if(lits.length===1){
          ws[j++]=cIdx;
          if(this.litValue(lits[0])===0){
            while(i<ws.length)ws[j++]=ws[i++];
            ws.length=j;
            return lits;
          }
          continue;
        }
        // ensure lits[1] is the watched false literal
        if(lits[0]===falseLit){lits[0]=lits[1];lits[1]=falseLit;}
        // if lits[0] true, clause satisfied
        if(this.litValue(lits[0])===1){ws[j++]=cIdx;continue;}
        // find new watch
        let found=false;
        for(let k=2;k<lits.length;k++){
          if(this.litValue(lits[k])!==0){
            const tmp=lits[1];lits[1]=lits[k];lits[k]=tmp;
            this.watches[lits[1]^1].push(cIdx);
            found=true;break;
          }
        }
        if(found)continue; // removed from this watch list
        ws[j++]=cIdx;
        const v0=this.litValue(lits[0]);
        if(v0===0){
          while(i<ws.length)ws[j++]=ws[i++];
          ws.length=j;
          return lits;
        }else{
          if(!this.enqueue(lits[0],lits)){
            while(i<ws.length)ws[j++]=ws[i++];
            ws.length=j;
            return lits;
          }
        }
      }
      ws.length=j;
    }
    return null;
  }
  // Analyze one line under current assignment.
  // Returns {contradiction:bool, forced:[[cell,val],...], assigned:[lit,...]}
  analyzeLine(isRow,idx){
    this.lineAnalyses++;
    const n=isRow?this.w:this.h;
    this.work+=n;
    const line=isRow?this.rowLines[idx]:this.colLines[idx];
    const vals=this.vals,assigned=this.assignedBuf;let assignedCount=0;
    for(let i=0;i<n;i++){
      const cell=isRow?idx*this.w+i:i*this.w+idx;
      vals[i]=this.assign[cell];
      if(vals[i]!==-1)assigned[assignedCount++]=cell*2+vals[i];
    }
    const fwd=this.fwd,nextMask=this.nextMask;
    fwd.fill(0,0,(n+1)*W3);
    fwd[line.start>>5]=1<<(line.start&31);
    for(let i=0;i<n;i++){
      const cur=i*W3,nxt=(i+1)*W3;
      mapMask(line.transTable,0,fwd,cur,nextMask,(i*2)*W3);
      mapMask(line.transTable,1,fwd,cur,nextMask,(i*2+1)*W3);
      const v=vals[i];
      if(v!==1){fwd[nxt]|=nextMask[(i*2)*W3];fwd[nxt+1]|=nextMask[(i*2)*W3+1];fwd[nxt+2]|=nextMask[(i*2)*W3+2];}
      if(v!==0){fwd[nxt]|=nextMask[(i*2+1)*W3];fwd[nxt+1]|=nextMask[(i*2+1)*W3+1];fwd[nxt+2]|=nextMask[(i*2+1)*W3+2];}
      if(!(fwd[nxt]|fwd[nxt+1]|fwd[nxt+2]))return{contradiction:true,forcedCount:0,assigned,assignedCount};
    }
    let b0=line.acceptMask[0],b1=line.acceptMask[1],b2=line.acceptMask[2];
    if(!((fwd[n*W3]&b0)|(fwd[n*W3+1]&b1)|(fwd[n*W3+2]&b2)))
      return{contradiction:true,forcedCount:0,assigned,assignedCount};
    let forcedCount=0;
    const bwdNext=this.bwdNextBuf,tmp=this.tmpBuf;
    for(let i=n-1;i>=0;i--){
      bwdNext[0]=b0;bwdNext[1]=b1;bwdNext[2]=b2;
      if(vals[i]===-1){
        const eOff=(i*2)*W3,fOff=(i*2+1)*W3;
        const canE=((nextMask[eOff]&b0)|(nextMask[eOff+1]&b1)|(nextMask[eOff+2]&b2))!==0;
        const canF=((nextMask[fOff]&b0)|(nextMask[fOff+1]&b1)|(nextMask[fOff+2]&b2))!==0;
        if(!canE&&!canF)return{contradiction:true,forcedCount:0,assigned,assignedCount};
        if(canE!==canF){
          const cell=isRow?idx*this.w+i:i*this.w+idx;
          this.forcedCellBuf[forcedCount]=cell;this.forcedValBuf[forcedCount]=canF?1:0;forcedCount++;
        }
      }
      let nb0=0,nb1=0,nb2=0;
      if(vals[i]!==1){mapMask(line.predTable,0,bwdNext,0,tmp,0);nb0|=tmp[0];nb1|=tmp[1];nb2|=tmp[2];}
      if(vals[i]!==0){mapMask(line.predTable,1,bwdNext,0,tmp,0);nb0|=tmp[0];nb1|=tmp[1];nb2|=tmp[2];}
      b0=nb0;b1=nb1;b2=nb2;
      if(!(b0|b1|b2))return{contradiction:true,forcedCount:0,assigned,assignedCount};
    }
    return{contradiction:false,forcedCount,assigned,assignedCount};
  }
  // Check a line under a subset of assigned lits. targetPos>=0: report
  // whether target cell is forced to targetVal (or contradiction).
  checkLine(isRow,idx,assignedLits,targetPos,targetVal){
    this.lineAnalyses++;
    const n=isRow?this.w:this.h;
    this.work+=n;
    const line=isRow?this.rowLines[idx]:this.colLines[idx];
    const vals=new Int8Array(n).fill(-1);
    for(const lit of assignedLits){
      const cell=lit>>1;
      const pos=isRow?cell%this.w:(cell/this.w)|0;
      vals[pos]=lit&1;
    }
    const fwd=this.fwd,nextMask=this.nextMask;
    fwd.fill(0,0,(n+1)*W3);
    fwd[line.start>>5]=1<<(line.start&31);
    for(let i=0;i<n;i++){
      const cur=i*W3,nxt=(i+1)*W3;
      mapMask(line.transTable,0,fwd,cur,nextMask,(i*2)*W3);
      mapMask(line.transTable,1,fwd,cur,nextMask,(i*2+1)*W3);
      const v=vals[i];
      if(v!==1){fwd[nxt]|=nextMask[(i*2)*W3];fwd[nxt+1]|=nextMask[(i*2)*W3+1];fwd[nxt+2]|=nextMask[(i*2)*W3+2];}
      if(v!==0){fwd[nxt]|=nextMask[(i*2+1)*W3];fwd[nxt+1]|=nextMask[(i*2+1)*W3+1];fwd[nxt+2]|=nextMask[(i*2+1)*W3+2];}
      if(!(fwd[nxt]|fwd[nxt+1]|fwd[nxt+2]))return{contradiction:true,forced:true};
    }
    let b0=line.acceptMask[0],b1=line.acceptMask[1],b2=line.acceptMask[2];
    if(!((fwd[n*W3]&b0)|(fwd[n*W3+1]&b1)|(fwd[n*W3+2]&b2)))return{contradiction:true,forced:true};
    const bwdNext=this.bwdNextBuf,tmp=this.tmpBuf;
    let forced=false;
    for(let i=n-1;i>=0;i--){
      bwdNext[0]=b0;bwdNext[1]=b1;bwdNext[2]=b2;
      if(i===targetPos){
        const eOff=(i*2)*W3,fOff=(i*2+1)*W3;
        const canE=((nextMask[eOff]&b0)|(nextMask[eOff+1]&b1)|(nextMask[eOff+2]&b2))!==0;
        const canF=((nextMask[fOff]&b0)|(nextMask[fOff+1]&b1)|(nextMask[fOff+2]&b2))!==0;
        forced=targetVal===1?(canF&&!canE):(canE&&!canF);
      }
      let nb0=0,nb1=0,nb2=0;
      if(vals[i]!==1){mapMask(line.predTable,0,bwdNext,0,tmp,0);nb0|=tmp[0];nb1|=tmp[1];nb2|=tmp[2];}
      if(vals[i]!==0){mapMask(line.predTable,1,bwdNext,0,tmp,0);nb0|=tmp[0];nb1|=tmp[1];nb2|=tmp[2];}
      b0=nb0;b1=nb1;b2=nb2;
      if(!(b0|b1|b2))return{contradiction:true,forced:true};
    }
    return{contradiction:false,forced};
  }
  minimizeAssigned(isRow,idx,assignedArray,targetCell,targetVal){
    let current=assignedArray.slice();
    const targetPos=targetCell<0?-1:(isRow?targetCell%this.w:(targetCell/this.w)|0);
    // Try removing most recent assignments first.
    const order=current.slice().sort((a,b)=>this.level[b>>1]-this.level[a>>1]);
    for(const lit of order){
      const trial=current.filter(l=>l!==lit);
      const res=this.checkLine(isRow,idx,trial,targetPos,targetVal);
      if(targetCell<0?res.contradiction:(res.contradiction||res.forced))current=trial;
    }
    return current;
  }
  // Full propagation: clauses + theory. Returns conflict lits or null.
  propagate(){
    for(;;){
      const conflict=this.propagateClauses();
      if(conflict)return conflict;
      if(this.dirtyHead>=this.dirtyQueue.length){this.dirtyQueue.length=0;this.dirtyHead=0;return null;}
      const lineIdx=this.dirtyQueue[this.dirtyHead++];
      this.dirty[lineIdx]=0;
      if(this.work>this.budget){this.failReason='budget work='+this.work;return null;}
      const isRow=lineIdx<this.h,idx=isRow?lineIdx:lineIdx-this.h;
      const res=this.analyzeLine(isRow,idx);
      if(res.contradiction){
        let assigned=[];
        for(let i=0;i<res.assignedCount;i++)assigned.push(res.assigned[i]);
        if(this.minConflict&&assigned.length>2)
          assigned=this.minimizeAssigned(isRow,idx,assigned,-1,0);
        return assigned.map(l=>l^1);
      }
      for(let fi=0;fi<res.forcedCount;fi++){
        const cell=this.forcedCellBuf[fi],val=this.forcedValBuf[fi];
        if(this.assign[cell]!==-1)continue;
        const lit=cell*2+val;
        const reasonLits=new Int32Array(res.assignedCount+1);
        reasonLits[0]=lit;
        for(let i=0;i<res.assignedCount;i++)reasonLits[i+1]=res.assigned[i]^1;
        this.theoryProps++;
        {const {view,mark}=this.poolAppend(reasonLits);this.enqueue(lit,view,mark,lineIdx);}
      }
    }
  }
  cancelUntil(level){
    if(this.decisionLevel()<=level)return;
    const target=this.trailLim[level];
    for(let i=this.trail.length-1;i>=target;i--){
      const lit=this.trail[i],v=lit>>1;
      this.phase[v]=this.assign[v];
      this.assign[v]=-1;
      this.reason[v]=null;
      this.reasonLine[v]=-1;
      this.heapInsert(v);
    }
    if(target<this.trail.length)this.poolLen=this.trailPoolMark[target];
    this.trail.length=target;
    this.trailPoolMark.length=target;
    this.qhead=Math.min(this.qhead,target);
    this.trailLim.length=level;
    // Keep dirty lines: unprocessed theory obligations for assignments that
    // remain must still be checked under the reduced assignment.
  }
  bumpVar(v){
    this.activity[v]+=this.varInc;
    if(this.heapPos[v]>=0)this.heapUp(this.heapPos[v]);
    if(this.activity[v]>1e100){
      for(let i=0;i<this.N;i++)this.activity[i]*=1e-100;
      this.varInc*=1e-100;
    }
  }
  analyze(conflict){
    const learnt=[0];
    let pathC=0;
    let p=-1;
    let idx=this.trail.length-1;
    let clause=conflict;
    const levelsSeen=new Set();
    do{
      for(let j=(p===-1?0:1);j<clause.length;j++){
        const lit=clause[j],v=lit>>1;
        if(!this.seen[v]&&this.level[v]>0){
          this.bumpVar(v);
          this.seen[v]=1;
          if(this.level[v]>=this.decisionLevel())pathC++;
          else{
            learnt.push(lit);
            levelsSeen.add(this.level[v]);
          }
        }
      }
      while(idx>=0&&!this.seen[this.trail[idx]>>1])idx--;
      p=this.trail[idx--];
      this.seen[p>>1]=0;
      pathC--;
      clause=this.reason[p>>1];
      if(this.minReason&&clause&&pathC>0&&this.reasonLine[p>>1]>=0&&clause.length>4){
        const lineIdx=this.reasonLine[p>>1];
        const isRow=lineIdx<this.h,idx=isRow?lineIdx:lineIdx-this.h;
        const assigned=[];
        for(let j=1;j<clause.length;j++)assigned.push(clause[j]^1);
        const minimized=this.minimizeAssigned(isRow,idx,assigned,p>>1,p&1);
        clause=[p,...minimized.map(l=>l^1)];
      }
      if(pathC>0&&!clause){
        // Should not happen: decision var reached with pathC>0 means bug.
        throw new Error('analyze: missing reason');
      }
    }while(pathC>0);
    learnt[0]=p^1;
    for(let i=1;i<learnt.length;i++)this.seen[learnt[i]>>1]=0;
    this.varInc*=1/0.95;
    // backjump level + put max-level lit second
    let btLevel=0,maxI=1;
    for(let i=1;i<learnt.length;i++){
      const lv=this.level[learnt[i]>>1];
      if(lv>btLevel){btLevel=lv;maxI=i;}
    }
    if(learnt.length>1){const tmp=learnt[1];learnt[1]=learnt[maxI];learnt[maxI]=tmp;}
    const lbd=levelsSeen.size+1;
    return{learnt,btLevel,lbd};
  }
  pickBranchVar(){
    if(this.opts.decisionOrder){
      for(const v of this.opts.decisionOrder)if(this.assign[v]===-1)return v;
      return -1;
    }
    while(this.heap.length&&this.assign[this.heap[0]]!==-1)this.heapRemove(this.heap[0]);
    return this.heap.length?this.heap[0]:-1;
  }
  solve(budget=Infinity){
    this.budget=budget;
    if(this.opts.initialAssign){
      for(let i=0;i<this.N;i++){
        const v=this.opts.initialAssign[i];
        if(v!==-1)this.enqueue(i*2+v,[i*2+v]);
      }
    }
    for(let l=0;l<this.h+this.w;l++){this.dirty[l]=1;this.dirtyQueue.push(l);}
    let conflict=this.propagate();
    if(conflict){this.failReason='initial-conflict';return null;}
    let restartBase=this.opts.restartBase??100,conflictsAtRestart=0,lubyIdx=1;
    const luby=(i)=>{
      // standard luby sequence
      let k=1;
      while((1<<k)-1<i)k++;
      if(i===(1<<k)-1)return 1<<(k-1);
      return luby(i-(1<<(k-1))+1);
    };
    while(true){
      if(this.work>this.budget){this.failReason='budget work='+this.work;return null;}
      conflict=this.propagate();
      if(conflict){
        this.conflicts++;
        if(this.decisionLevel()===0){this.failReason='level0-conflict';return null;}
        const {learnt,btLevel,lbd}=this.analyze(conflict);
        this.cancelUntil(btLevel);
        if(learnt.length===1){
          if(!this.enqueue(learnt[0],learnt)){this.failReason='unit-enqueue-false';return null;}
        }else{
          const clause=this.addClause(learnt,lbd);
          this.enqueue(learnt[0],clause.lits);
        }
        if(this.conflicts-conflictsAtRestart>=restartBase*luby(lubyIdx)){
          conflictsAtRestart=this.conflicts;lubyIdx++;
          this.cancelUntil(0);
        }
      }else{
        if(this.trail.length>=this.N)break;
        const v=this.pickBranchVar();
        if(v===-1)break;
        this.decisions++;
        this.trailLim.push(this.trail.length);
        this.enqueue(v*2+this.phase[v],null);
      }
    }
    const grid=new Int8Array(this.N);
    for(let i=0;i<this.N;i++)grid[i]=this.assign[i]===-1?0:this.assign[i];
    return grid;
  }
}


// ---------------------------------------------------------------------------
// Orchestration: budgeted passes across all instances, smallest first.
// Work "points" roughly calibrate the different solvers' counters to time:
// CDCL/DFS line analysis = 1 point per cell, BP DP cell-state = 0.08 points.
// ---------------------------------------------------------------------------

export const Solver = FastSolver;

function attemptSpecs(area, unknownFrac = 1) {
  const cdclBudget = Math.min(10000000, Math.max(1500000, area * 1800));
  if (unknownFrac < 0.05) {
    // Line propagation nearly finished: exact search first, BP is overkill.
    return [
      { kind: 'cdcl', seed: 404, budget: Math.min(12000000, Math.max(1500000, area * 2200)) },
      { kind: 'dfs', seed: 505, budget: area * 1200 },
      { kind: 'bp', seed: 101 },
      { kind: 'hybrid', seed: 202, stop: 0.2, cdclBudget },
      { kind: 'cdcl', seed: 808, budget: Math.min(12000000, Math.max(1500000, area * 2200)), phaseRand: 0.1, actJitter: 1 },
    ];
  }
  return [
    { kind: 'bp', seed: 101 },
    { kind: 'hybrid', seed: 202, stop: 0.2, cdclBudget },
    { kind: 'hybrid', seed: 303, stop: 0.2, cdclBudget, noise: 0.15 },
    { kind: 'cdcl', seed: 404, budget: Math.min(12000000, Math.max(1500000, area * 2200)) },
    { kind: 'dfs', seed: 505, budget: area * 1200 },
    { kind: 'bp', seed: 606, noise: 0.2 },
    { kind: 'hybrid', seed: 707, stop: 0.35, cdclBudget, noise: 0.15 },
    { kind: 'cdcl', seed: 808, budget: Math.min(12000000, Math.max(1500000, area * 2200)), phaseRand: 0.1, actJitter: 1 },
    { kind: 'hybrid', seed: 909, stop: 0.15, cdclBudget: cdclBudget * 1.5, noise: 0.2 },
  ];
}

function runAttempt(puzzle, spec, verifier) {
  const area = puzzle.width * puzzle.height;
  const seedBase = (spec.seed * 2654435761) ^ (area * 40503);
  if (spec.kind === 'bp') {
    const bp = new BpSolver(puzzle, {
      iterations: 5, damping: 0.5, fixFrac: 0.05,
      seed: seedBase, noise: spec.noise ?? 0,
      budget: area * 9000,
    });
    const grid = bp.solve();
    return { grid: grid && verifier.verify(grid) ? grid : null, points: bp.work * 0.08 };
  }
  if (spec.kind === 'hybrid') {
    const bp = new BpSolver(puzzle, {
      iterations: 5, damping: 0.5, fixFrac: 0.05,
      seed: seedBase, noise: spec.noise ?? 0,
      stopAtUnknownFrac: spec.stop,
      budget: area * 9000,
    });
    let partial = bp.solve();
    let points = bp.work * 0.08;
    if (partial && verifier.verify(partial)) return { grid: partial, points };
    if (!partial) {
      // BP decimation hit a contradiction; fall back to beliefs-guided CDCL
      // from the line-propagation assignment only.
      partial = new Int8Array(area).fill(UNKNOWN);
      verifier.propagate(partial);
    }
    const beliefs = bp.beliefs();
    const phaseArray = new Int8Array(area);
    const activityBoost = new Float64Array(area);
    for (let i = 0; i < area; i++) {
      phaseArray[i] = beliefs[i] >= 0.5 ? 1 : 0;
      const b = Math.min(1 - 1e-9, Math.max(1e-9, beliefs[i]));
      activityBoost[i] = Math.abs(Math.log(b / (1 - b))) * 0.1;
    }
    const solver = new CdclNonogram(puzzle, {
      minReason: true, initialAssign: partial, phaseArray, activityBoost,
      seed: seedBase ^ 0x51ab,
    });
    const grid = solver.solve(spec.cdclBudget);
    points += solver.work;
    return { grid: grid && verifier.verify(grid) ? grid : null, points };
  }
  if (spec.kind === 'cdcl') {
    const solver = new CdclNonogram(puzzle, {
      minReason: true, seed: seedBase,
      phaseRand: spec.phaseRand ?? 0, actJitter: spec.actJitter ?? 0,
    });
    const grid = solver.solve(spec.budget);
    return { grid: grid && verifier.verify(grid) ? grid : null, points: solver.work };
  }
  // dfs with probing
  const solver = new FastSolver(puzzle);
  const grid = solver.solve(spec.budget, 3, 96, seedBase, 10);
  return { grid: grid && verifier.verify(grid) ? grid : null, points: solver.work };
}

export function solvePuzzle(puzzle, pointsCap = 20000000) {
  if (!puzzle || !puzzle.rows || !puzzle.cols) return { grid: null, solver: null };
  const verifier = new FastSolver(puzzle);
  const area = puzzle.width * puzzle.height;
  // Line propagation alone may finish it.
  const grid0 = new Int8Array(area).fill(UNKNOWN);
  if (verifier.propagate(grid0)) {
    verifier.noteBest(grid0);
    if (verifier.unknownCount(grid0) === 0 && verifier.verify(grid0)) {
      return { grid: grid0, solver: verifier };
    }
  }
  let points = 0;
  const unknownFrac = verifier.unknownCount(grid0) / area;
  for (const spec of attemptSpecs(area, unknownFrac)) {
    if (points > pointsCap) break;
    const res = runAttempt(puzzle, spec, verifier);
    points += res.points;
    if (res.grid) return { grid: res.grid, solver: verifier };
  }
  return { grid: null, solver: verifier };
}

function gridToText(grid, w, h) {
  const rows = [];
  for (let r = 0; r < h; r++) {
    let s = '';
    for (let c = 0; c < w; c++) s += grid[r * w + c] === FILLED ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

// Global deterministic work cap across the whole set, keeping total runtime
// safely inside the limit even if every puzzle is hard.
const TOTAL_POINTS_CAP = 60000000;

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  let ids = [];
  try {
    ids = readdirSync(inputDir)
      .filter((id) => {
        try {
          return statSync(join(inputDir, id)).isDirectory();
        } catch {
          return false;
        }
      })
      .sort();
  } catch {
    ids = [];
  }

  const jobs = ids.map((id) => {
    let puzzle = null;
    try {
      puzzle = parsePuzzle(readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8'));
    } catch {
      puzzle = null;
    }
    return { id, puzzle, grid: null, verifier: null, unknownFrac: 1 };
  });

  const order = jobs
    .filter((j) => j.puzzle && j.puzzle.rows)
    .sort((a, b) => a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height);
  for (const job of order) {
    job.verifier = new FastSolver(job.puzzle);
    const area = job.puzzle.width * job.puzzle.height;
    const grid0 = new Int8Array(area).fill(UNKNOWN);
    if (job.verifier.propagate(grid0)) {
      job.unknownFrac = job.verifier.unknownCount(grid0) / area;
      job.verifier.noteBest(grid0);
      if (job.verifier.unknownCount(grid0) === 0 && job.verifier.verify(grid0)) {
        job.grid = grid0;
      }
    }
  }

  let totalPoints = 0;
  const maxAttempts = Math.max(...order.map((j) => attemptSpecs(j.puzzle.width * j.puzzle.height).length), 0);
  for (let ai = 0; ai < maxAttempts; ai++) {
    for (const job of order) {
      if (job.grid) continue;
      if (totalPoints > TOTAL_POINTS_CAP) break;
      const area = job.puzzle.width * job.puzzle.height;
      const spec = attemptSpecs(area, job.unknownFrac)[ai];
      if (!spec) continue;
      const res = runAttempt(job.puzzle, spec, job.verifier);
      totalPoints += res.points;
      if (res.grid) job.grid = res.grid;
    }
    if (order.every((j) => j.grid)) break;
  }

  for (const job of jobs) {
    const outDir = join(outputDir, job.id);
    mkdirSync(outDir, { recursive: true });
    let text;
    if (job.puzzle) {
      const { width: w, height: h } = job.puzzle;
      const grid =
        job.grid ??
        job.verifier?.bestGrid ??
        new Int8Array(w * h).fill(EMPTY);
      text = gridToText(grid, w, h);
    } else {
      text = '.\n';
    }
    writeFileSync(join(outDir, 'solution.txt'), text);
  }
}

const isMain =
  process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1];
if (isMain) main();
