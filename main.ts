import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const E=c=>({e:c});
const fail=c=>{throw E(c);};
const isE=v=>v?.e;
const TOK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const at=s=>[s.charCodeAt(0)-64,+s.slice(1)];
const fin=x=>Number.isFinite(x)?x:fail('#NUM!');
const NT=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
let m;
const toN=v=>typeof v=='number'?v:v===null?0:typeof v=='boolean'?v?1:0:(m=NT.exec(v))?m[2]?+m[1]/100:+m[1]:fail('#VALUE!');
const toT=v=>typeof v=='string'?v:v===null?'':typeof v=='boolean'?v?'TRUE':'FALSE':''+Number(v.toPrecision(15));
const toB=v=>typeof v=='boolean'?v:v===null?false:typeof v=='number'?v!==0:({TRUE:true,FALSE:false}[v.toUpperCase()]??fail('#VALUE!'));
const rk=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const ord=(a,b)=>{
if(a===null)a=typeof b=='number'?0:typeof b=='string'?'':false;
if(b===null)b=typeof a=='number'?0:typeof a=='string'?'':false;
const x=rk(a),y=rk(b);
if(x!==y)return x<y?-1:1;
if(x===1){a=a.toLowerCase();b=b.toLowerCase();}
return a<b?-1:a>b?1:0;
};
function parse(src){
const ts=[];TOK.lastIndex=0;
while(TOK.lastIndex<src.length&&(m=TOK.exec(src)))ts.push(m);
let i=0;
const op=v=>ts[i]&&ts[i][5]===v;
const bin=(nx,ops)=>()=>{let a=nx();while(ts[i]&&ops.includes(ts[i][5])){const o=ts[i++][5];a=['b',o,a,nx()];}return a;};
const prim=()=>{
const t=ts[i++];
if(t[1]!==undefined)return['l',+t[1]];
if(t[2]!==undefined)return['l',t[2].slice(1,-1).replaceAll('""','"')];
if(t[3]!==undefined){const s=t[3].replaceAll('$','').split(':'),p=at(s[0]),q=s[1]?at(s[1]):p;return['g',[Math.min(p[0],q[0]),Math.min(p[1],q[1]),Math.max(p[0],q[0]),Math.max(p[1],q[1])],!s[1]];}
if(t[4]!==undefined){
const w=t[4].toUpperCase();
if(op('(')){i++;const a=[];while(!op(')')){a.push(cmp());if(op(','))i++;}i++;return['f',w,a];}
return w==='TRUE'?['l',true]:w==='FALSE'?['l',false]:['w',w];
}
const e=cmp();i++;return e;
};
const un=()=>op('-')||op('+')?['u',ts[i++][5],un()]:prim();
const pct=()=>{let a=un();while(op('%')){i++;a=['p',a];}return a;};
const cmp=bin(bin(bin(bin(bin(pct,['^']),['*','/']),['+','-']),['&']),['=','<>','<','>','<=','>=']);
return cmp();
}
function workbook(text){
const C=new Map(),Q=[];
for(const line of text.split('\n')){
if(!line)continue;
const[ref,s]=line.split('\t'),c=ref.charCodeAt(0)-64,r=+ref.slice(1),x={c,r,ref};
if(s[0]==='='){x.f=1;x.ast=parse(s.slice(1));Q.push(x);}
else x.v=s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
C.set(r*32+c,x);
}
const F=[...C.values()].filter(x=>x.f);
const K=new Set();
for(const f of F){
const seen=new Set([f]),st=[f.ast];
let hit=false;
while(st.length&&!hit){
const a=st.pop(),k=a[0];
if(k==='g'){
const q=a[1];
if(a[2]){const g=C.get(q[1]*32+q[0]);if(g&&g.f){if(g===f)hit=true;else if(!seen.has(g)){seen.add(g);st.push(g.ast);}}}
else for(const g of F)if(g.c>=q[0]&&g.c<=q[2]&&g.r>=q[1]&&g.r<=q[3]){if(g===f){hit=true;break;}if(!seen.has(g)){seen.add(g);st.push(g.ast);}}
}
else if(k==='b')st.push(a[2],a[3]);
else if(k==='u')st.push(a[2]);
else if(k==='p')st.push(a[1]);
else if(k==='f')for(const x of a[2])st.push(x);
}
if(hit)K.add(f);
}
function G(c,r){
const x=C.get(r*32+c);
if(!x)return null;
if(!x.f)return x.v;
if(K.has(x))return E('#CIRC!');
if(x.v===undefined){try{x.v=ev(x.ast)??0;}catch(e){x.v=e;}}
return x.v;
}
const R=a=>a[0]==='g'?a[1]:null;
function A(q){const o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(G(c,r));return o;}
function N(a){
const o=[];
for(const x of a){
const q=R(x);
if(q){for(const v of A(q)){if(isE(v))throw v;if(typeof v=='number')o.push(v);}}
else o.push(toN(ev(x)));
}
return o;
}
function L(v,l,t){
let f=-1;
for(let k=0;k<l.length;k++){
const x=l[k];
if(x===null||v===null||isE(x)||isE(v)||typeof x!=typeof v)continue;
const o=ord(x,v);
if(t===0){if(o===0)return k;}
else if(t===1?o<=0:o>=0)f=k;
else break;
}
return f;
}
const W=a=>Math.trunc(toN(ev(a)));
function side(a,l){
const t=toT(ev(a[0]));
const n=a.length===2?W(a[1]):1;
n>=0||fail('#VALUE!');
return l?t.slice(0,n):n===0?'':t.slice(-n);
}
function part(a,k){
let n=toN(ev(a[0]));
n=Math.floor(n);
n>=61&&n<=2958465||fail('#NUM!');
const d=new Date(Date.UTC(1899,11,30)+n*864e5);
return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k];
}
const agg=(a,f)=>f(N(a));
const vw=a=>{const v=ev(a[0]);v===null&&fail('#N/A');const q=R(a[1]);q||fail('#VALUE!');return[v,q];};
const FN={
SUM:a=>agg(a,x=>fin(x.reduce((s,y)=>s+y,0))),
AVERAGE:a=>agg(a,x=>{x.length||fail('#DIV/0!');return fin(x.reduce((s,y)=>s+y,0)/x.length);}),
MIN:a=>agg(a,x=>x.length?Math.min(...x):0),
MAX:a=>agg(a,x=>x.length?Math.max(...x):0),
COUNT:a=>{let n=0;for(const x of a){const q=R(x);if(q){for(const v of A(q))if(typeof v=='number')n++;continue;}try{const v=ev(x);if(v===+v||typeof v=='boolean')n++;else if(typeof v=='string'){toN(v);n++;}}catch{}}return n;},
IF:a=>{const c=toB(ev(a[0]));return c?ev(a[1]):a.length===3?ev(a[2]):false;},
VLOOKUP:a=>{
const[v,q]=vw(a);
const c=W(a[2]);
const p=a.length===4?toB(ev(a[3])):true;
c>0||fail('#VALUE!');
c<=q[2]-q[0]+1||fail('#REF!');
const k=L(v,A([q[0],q[1],q[0],q[3]]),p?1:0);
k>=0||fail('#N/A');
return G(q[0]+c-1,q[1]+k);
},
INDEX:a=>{
const q=R(a[0]);q||fail('#VALUE!');
let r=W(a[1]);
let c=1;
if(a.length===3){c=W(a[2]);}
else if(q[1]===q[3]&&q[2]>q[0]){c=r;r=1;}
r>0&&c>0||fail('#VALUE!');
r<=q[3]-q[1]+1&&c<=q[2]-q[0]+1||fail('#REF!');
return G(q[0]+c-1,q[1]+r-1);
},
MATCH:a=>{
const[v,q]=vw(a);
let t=1;
if(a.length===3){t=W(a[2]);t=Math.sign(t);}
q[1]===q[3]||q[0]===q[2]||fail('#N/A');
const k=L(v,A(q),t);
k>=0||fail('#N/A');
return k+1;
},
CONCAT:a=>{let s='';for(const x of a){const q=R(x);for(const v of q?A(q):[ev(x)]){if(isE(v))throw v;s+=toT(v);}}return s;},
LEFT:a=>side(a,1),
RIGHT:a=>side(a,0),
LEN:a=>toT(ev(a[0])).length,
DATE:a=>{
const y=W(a[0]),mo=W(a[1]),d=W(a[2]);
y>=1900&&y<=9999||fail('#NUM!');
const s=(Date.UTC(y,mo-1,d)-Date.UTC(1899,11,30))/864e5;
s>=61&&s<=2958465||fail('#NUM!');
return s;
},
YEAR:a=>part(a,0),
MONTH:a=>part(a,1),
DAY:a=>part(a,2),
};
function ev(a){
const k=a[0];
if(k==='l')return a[1];
if(k==='g'){
a[2]||fail('#VALUE!');
const v=G(a[1][0],a[1][1]);
if(isE(v))throw v;
return v;
}
if(k==='w')fail('#NAME?');
if(k==='u'){const v=ev(a[2]);if(a[1]==='+')return v;const x=toN(v);return x===0?0:-x;}
if(k==='p')return toN(ev(a[1]))/100;
if(k==='f'){const f=FN[a[1]];f||fail('#NAME?');const r=f(a[2]);if(isE(r))throw r;return r;}
return bin(a[1],ev(a[2]),ev(a[3]));
}
function bin(op,a,b){
if(op==='&')return toT(a)+toT(b);
if('=<><><=>='.includes(op)){const o=ord(a,b);return{'=':o===0,'<>':o!==0,'<':o<0,'<=':o<=0,'>':o>0,'>=':o>=0}[op];}
const x=toN(a),y=toN(b);
if(op==='+')return fin(x+y);
if(op==='-')return fin(x-y);
if(op==='*')return fin(x*y);
if(op==='/')return y===0?fail('#DIV/0!'):fin(x/y);
if(x===0&&y===0)fail('#NUM!');
if(x===0&&y<0)fail('#DIV/0!');
return fin(Math.pow(x,y));
}
const fmt=v=>isE(v)?v.e:typeof v=='boolean'?v?'TRUE':'FALSE':typeof v=='string'?JSON.stringify(v):''+v;
return Q.map(x=>x.ref+'\t'+fmt(G(x.c,x.r))+'\n').join('');
}
for(const id of readdirSync(I).sort()){
const o=O+'/'+id;
mkdirSync(o,{recursive:true});
writeFileSync(o+'/values.txt',workbook(readFileSync(I+'/'+id+'/workbook.txt','utf8')));
}
