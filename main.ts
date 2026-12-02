import fs from "node:fs";
const IN=process.env.MAKEFUN_INPUT_DIR||"/input",OUT=process.env.MAKEFUN_OUTPUT_DIR||"/output"; const M=Math,{min,max}=M;
const [DIV,VAL,REF,NAME,NA,NUM,CIRC]="#DIV/0! #VALUE! #REF! #NAME? #N/A #NUM! #CIRC!".split(" ").map((c)=>[c]);
const E=(v)=>Array.isArray(v),ky=(c,r)=>String.fromCharCode(65+c)+r;
function N(v){
if(E(v)||typeof v==="number") return v;
if(typeof v==="boolean") return v?1:0; if(v===null) return 0;
const t=v.trim(),p=t.endsWith("%"),u=(p?t.slice(0,-1):t).trim(),n=Number(u);
return !u||!isFinite(n)?VAL:p?n/100:n;}
function Bo(v){
if(E(v)||typeof v==="boolean") return v;
return v===null?false:typeof v==="number"?v!==0:{"true":true,"false":false}[v.trim().toLowerCase()]??VAL;}
function T(v){
if(E(v)||typeof v==="string") return v; return v===null?"":typeof v==="boolean"?(v?"TRUE":"FALSE"):String(+v.toPrecision(15));}
const bf=(v)=>typeof v==="number"?0:typeof v==="string"?"":false;
function C(a,b){
a??=b===null?0:bf(b); b??=bf(a); const ta=typeof a,tb=typeof b; if(ta!==tb) return ta==="number"?-1:tb==="number"?1:ta==="string"?-1:1;
if(typeof a==="string"){a=a.toLowerCase();b=b.toLowerCase();}
return a<b?-1:a>b?1:0;}
function Lk(cs,v,ty){
let f=-1; for(let i=0;i<cs.length;i++){
const c=cs[i]; if(c===null||E(c)||typeof c!==typeof v) continue;
const d=C(c,v); if(ty===0?d===0:d<=0){if(ty===0) return i;f=i;}else if(ty) break;}
return f;}
function fn(name,as,book){
if(name in {SUM:1,AVERAGE:1,MIN:1,MAX:1,COUNT:1,CONCAT:1}){
const ns=[]; let ct=0,tx=""; for(const a of as){
const it=a.b?book.cs(a.b):[a()];
for(const v of it){
if(name==="COUNT"){if(!E(v)&&(typeof v==="number"||(!a.b&&v!==null&&!E(N(v))))) ct++;}
else if(name==="CONCAT"){if(E(v)) return v;tx+=T(v);}
else if(E(v)) return v;
else{const n=a.b?(typeof v==="number"?v:null):N(v);if(E(n)) return n;if(n!==null) ns.push(n);}} }
if(name==="COUNT") return ct; if(name==="CONCAT") return tx;
const s=ns.reduce((x,y)=>x+y,0); if(!isFinite(s)) return NUM;
return name==="SUM"?s:name==="AVERAGE"?(ns.length?s/ns.length:DIV):ns.length?(name==="MIN"?min(...ns):max(...ns)):0;}
const na=as.length,e=(i)=>as[i](),ii=(i)=>{const n=N(e(i));return E(n)?n:M.trunc(n);}; switch(name){ case "IF":
if(na<2||na>3) return VAL;
const c=Bo(e(0)); if(E(c)) return c; return c?e(1):na===3?e(2):false;
case "VLOOKUP": case "MATCH": case "INDEX":
const isI=name==="INDEX";
if(na<(isI||name==="MATCH"?2:3)||na>(isI?3:4)) return VAL;
let v; if(!isI&&E(v=e(0))) return v;
const b=as[isI?0:1].b; if(!b) return VAL;
const W=b[2]-b[0]+1,H=b[3]-b[1]+1;
if(isI){
let row=ii(1),col=na<3?1:ii(2); if(row<1||col<1) return VAL;
if(row>H||col>W) return REF;
return book.get(b[0]+col-1,b[1]+row-1);}
if(name==="MATCH"){
let ty=na<3?1:M.sign(ii(2));
if(H>1&&W>1) return NA; const fd=Lk(book.cs(b),v,ty); return fd<0?NA:fd+1;}
const col=ii(2); let ap=na<4||Bo(e(3));
if(col<1) return VAL; if(col>W) return REF; const fd=Lk(book.cs(b).filter((x,i)=>i%W===0),v,ap?1:0);
return fd<0?NA:book.get(b[0]+col-1,b[1]+fd);
case "LEFT": case "RIGHT": case "LEN":
if(na>2||(name==="LEN"?na!==1:na<1)) return VAL;
const s=T(e(0)); if(E(s)) return s;
if(name==="LEN") return s.length; let n=na<2?1:ii(1); if(n<0) return VAL;
return name==="LEFT"?s.slice(0,n):s.slice(-n||s.length);
case "DATE": case "YEAR": case "MONTH": case "DAY":
if(name==="DATE"){ if(na!==3) return VAL;
const s=Date.UTC(ii(0),ii(1)-1,ii(2))/86400000+25569;
return s<61||s>2958465?NUM:s;}
if(na!==1) return VAL;
const t=new Date((M.floor(N(e(0)))-25569)*86400000); return name==="YEAR"?t.getUTCFullYear():name==="MONTH"?t.getUTCMonth()+1:t.getUTCDate();
default: return NAME;
}}
const PREC={"=":1,"<>":1,"<":1,">":1,"<=":1,">=":1,"&":2,"+":3,"-":3,"*":4,"/":4,"^":5}; function pf(src,book,refs){
const ts=[]; for(const m of src.matchAll(/(\d+(?:\.\d+)?)|"((?:[^"]|"")*)"|([A-Za-z$][\w$]*)|(<>|<=|>=|[-+*\/%^&(),:=<>])/g)) ts.push(m[1]!==undefined?[0,+m[1]]:m[2]!==undefined?[1,m[2].replace(/""/g,'"')]:m[3]!==undefined?[2,m[3]]:[3,m[4]]);
let pos=0; const eatOp=(v)=>{if(ts[pos]?.[0]===3&&ts[pos][1]===v){pos++;return true;}};
function expr(minP){
let l; if(eatOp("-")){const f=expr(6);l=()=>{const n=N(f());return E(n)?n:-n;};} else if(eatOp("+")) l=expr(6); else l=primary();
for(;;){
if(eatOp("%")){const f=l;l=()=>{const n=N(f());return E(n)?n:n/100;};continue;} const t=ts[pos],p=t?.[0]===3?PREC[t[1]]||0:0; if(p<minP) return l; const op=ts[pos++][1],lf=l,rf2=expr(p+1);
l=()=>{
const a=lf(); if(E(a)) return a; const b=rf2(); if(E(b)) return b;
if(op==="&") return T(a)+T(b);
const ci=["=","<>","<",">","<=",">="].indexOf(op);
if(ci>=0){const d=C(a,b);return [d===0,d!==0,d<0,d>0,d<=0,d>=0][ci];}
const x=N(a),y=N(b); if(E(x)) return x; if(E(y)) return y;
if(op==="/"&&y===0) return DIV; if(op==="^"&&x===0) return y===0?NUM:y<0?DIV:0;
const z=op==="+"?x+y:op==="-"?x-y:op==="*"?x*y:op==="/"?x/y:M.pow(x,y);
return !isFinite(z)?NUM:z;};
}}
function primary(){
const t=ts[pos++]; if(t[0]<2) return ()=>t[1];
if(t[0]===3){const e=expr(1);eatOp(")");return e;}
const up=t[1].toUpperCase(); if(eatOp("(")){
const as=[];
if(!eatOp(")")){do as.push(expr(1)); while(eatOp(","));eatOp(")");}
return ()=>fn(up,as,book);}
const ref=rf(t[1]); if(!ref) return up==="TRUE"||up==="FALSE"?()=>up==="TRUE":()=>NAME; refs.push(ky(ref.c,ref.r));
if(eatOp(":")){
const o=rf(ts[pos++][1]);
const b=[min(ref.c,o.c),min(ref.r,o.r),max(ref.c,o.c),max(ref.r,o.r)];
for(let r=b[1];r<=b[3];r++) for(let c=b[0];c<=b[2];c++) refs.push(ky(c,r));
const f=()=>VAL; f.b=b; return f;}
const f=()=>book.get(ref.c,ref.r); f.b=[ref.c,ref.r,ref.c,ref.r]; return f;}
return expr(1);} function rf(w){
const m=/^\$?([A-Za-z])\$?(\d+)$/.exec(w); if(m) return {c:(m[1].charCodeAt(0)&31)-1,r:+m[2]};}
for(const id of fs.readdirSync(IN)){
const cells=new Map(); const book={get:(c,r)=>by(ky(c,r)),cs:(b)=>{const vs=[];for(let r=b[1];r<=b[3];r++) for(let c=b[0];c<=b[2];c++) vs.push(book.get(c,r));return vs;}};
for(const line of fs.readFileSync(IN+"/"+id+"/workbook.txt","utf8").split("\n")){
const tab=line.indexOf("\t"),ref=line.slice(0,tab),content=line.slice(tab+1); if(content[0]==="="){const refs=[];cells.set(ref,{f:pf(content.slice(1),book,refs),refs});}
else cells.set(ref,{value:content[0]==="'"?content.slice(1):content==="TRUE"?true:content==="FALSE"?false:/^-?\d+(\.\d+)?$/.test(content)?+content:content});}
const cyc={}; for(const [ref,cell] of cells){ if(cell.f){
const seen={},stack=[...cell.refs]; while(stack.length){
const n=stack.pop(); if(n===ref){cyc[ref]=1;break;} if(!seen[n]){seen[n]=1;const d=cells.get(n);if(d?.f) stack.push(...d.refs);}}
}}
const memo={}; function by(ref){
const cell=cells.get(ref); if(!cell?.f) return cell?cell.value:null;
if(cyc[ref]) return CIRC; let v=memo[ref]; if(v===undefined) memo[ref]=v=cell.f(); return v;}
let out=""; for(const [ref,cell] of cells) if(cell.f){const v=by(ref);out+=ref+"\t"+(E(v)?v[0]:typeof v==="number"?String(v):typeof v==="boolean"?(v?"TRUE":"FALSE"):JSON.stringify(v))+"\n";}
const p=OUT+"/"+id; fs.mkdirSync(p,{recursive:true}); fs.writeFileSync(p+"/values.txt",out);
}
