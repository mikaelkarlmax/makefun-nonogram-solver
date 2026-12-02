import*as f from"node:fs";
let I=process.env.MAKEFUN_INPUT_DIR||"/input",O=process.env.MAKEFUN_OUTPUT_DIR||"/output",W,H,R,C,mR,mC,N,E=new Float64Array(2701),B=new Float64Array(2701),P=new Float64Array(74),Z=new Int16Array(74),M=new Float64Array(73),w=new Float64Array(73);
let p=s=>(s=s.trim())=="0"||!s?[]:s.split(" ").map(Number);
function G(q,y,n,T){
let k=q.length,S=k+1;
P[0]=1;Z[0]=0;
for(let i=0;i<=n;i++){P[i+1]=y[i]==0?1:P[i]*y[i];Z[i+1]=Z[i]+(y[i]==0?1:0)}
T.fill(0);T[0]=1;
for(let i=0;i<=n;i++)for(let j=0;j<=k;j++){
let v=T[i*S+j];if(!v)continue;
T[(i+1)*S+j]+=v*(1-y[i]);
if(j<k){let l=q[j],e=i+l;if(e<=n){let g=Z[e]-Z[i]?0:P[e]/P[i];if(g)T[(e+1)*S+j+1]+=v*g*(1-y[e])}}
}
}
function L(q,y,n){
let u=q.slice().reverse();
y.subarray(0,n).reverse();
G(u,y,n,B);
y.subarray(0,n).reverse();
G(q,y,n,E);
let k=q.length,S=k+1,t=E[(n+1)*S+k];
if(!t)return 0;
M.fill(0);
for(let j=0;j<k;j++){let l=q[j];
for(let s=0;s+l<=n;s++){
let g=Z[s+l]-Z[s]?0:P[s+l]/P[s];if(!g)continue;
let h=E[s*S+j];if(!h)continue;
let d=h*g*B[(n-s-l)*S+k-j-1]/t;
if(d){M[s]+=d;M[s+l]-=d}
}}
let A=0;for(let i=0;i<n;i++){A+=M[i];M[i]=A}
return M;
}
function Y(g){
for(let id=0;id<H+W;id++){
let r=id<H,i=r?id:id-H,q=r?R[i]:C[i],n=r?W:H;
for(let j=0;j<n;j++){let e=r?i*W+j:j*W+i,V=g[e];w[j]=V==1?1:V==0?0:r?mC[e]:mR[e]}
w[n]=0;
let m=L(q,w,n);
if(!m)return 0;
for(let j=0;j<n;j++){
let e=r?i*W+j:j*W+i;
if(g[e]!=-1)continue;
if(m[j]===0)g[e]=0;
else if(m[j]===1)g[e]=1;
else{
let y=r?mC[e]:mR[e],o=m[j],A=o/y,U=(1-o)/(1-y),v=A/(A+U);
v=v<.001?.001:v>.999?.999:v;
if(r)mR[e]=.5*mR[e]+.5*v;else mC[e]=.5*mC[e]+.5*v;
}
}
}
return 1;
}
function s(g){
if(++N>2500)return 0;
let x=g.slice();
if(!Y(x))return 0;
let pi=-1,pv=1,be=-1;
for(let i=0;i<x.length;i++){
if(x[i]!=-1)continue;
let A=mR[i],D=mC[i],l=A*D/(A*D+(1-A)*(1-D)),e=Math.abs(l-.5);
if(e>be){be=e;pi=i;pv=l>=.5?1:0}
}
if(pi<0)return x;
for(let v of[pv,1-pv]){
let y=x.slice();y[pi]=v;
let r=s(y);
if(r)return r;
}
return 0;
}
for(let id of f.readdirSync(I).sort()){
let T=f.readFileSync(I+"/"+id+"/puzzle.txt","utf8").split("\n");
[W,H]=T[0].split(" ").map(Number);
R=[];C=[];
for(let i=0;i<H+W;i++)(i<H?R:C).push(p(T[1+i]||""));
mR=new Float64Array(W*H).fill(.5);
mC=new Float64Array(W*H).fill(.5);
N=0;
let g=new Int8Array(W*H).fill(-1);
let r=s(g);
if(!r){r=g;Y(r)}
let o="";
for(let i=0;i<r.length;i++){o+=r[i]==1?"#":".";if((i+1)%W==0)o+="\n"}
f.mkdirSync(O+"/"+id,{recursive:!0});
f.writeFileSync(O+"/"+id+"/solution.txt",o);
}
