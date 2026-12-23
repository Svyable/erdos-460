// Standalone numerical check, not a proof. node check.mjs [X]
const X=Number(process.argv[2]||2000000);
if(!Number.isSafeInteger(X)||X<2||X>20000000) throw Error("X out of range");
const p=new Uint32Array(X+1), depth=new Uint8Array(X+1), h=new Float64Array(X+1);
const sum=new Float64Array(32);
for(let i=2;i<=X;i++) if(!p[i]) {p[i]=i; if(i<=Math.sqrt(X)) for(let j=i*i;j<=X;j+=i) if(!p[j])p[j]=i;}
for(let i=1;i<=X;i++)h[i]=h[i-1]+1/i;
for(let m=2;m<X;m++){depth[m]=depth[m/p[m]]+1;sum[depth[m]]+=h[Math.min(p[m]-1,X-m)];}
console.log("X",X,"fixed-depth means",Array.from(sum.slice(1,9),v=>v/X));
// Independent brute reindex on a tiny prefix.
const Y=Math.min(X,500), direct=new Float64Array(32), folded=new Float64Array(32);
for(let n=2;n<=Y;n++)for(let a=1;a<n-1;a++){const m=n-a;if(p[m]>a)direct[depth[m]]+=1/a;}
for(let m=2;m<Y;m++)folded[depth[m]]+=h[Math.min(p[m]-1,Y-m)];
for(let k=1;k<32;k++)if(Math.abs(direct[k]-folded[k])>1e-8)throw Error("Reindex mismatch: "+k);
console.log("Independent tiny-prefix summation agrees.");
