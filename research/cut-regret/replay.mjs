function replay(){
 const ok=(b,m)=>{if(!b)throw Error(m)};
 let models=0,cutpairs=0,chains=0,optimalPairs=0;
 for(let a=1;a<=7;a++)for(let b=1;b<=7;b++)for(let c=1;c<=7;c++){
   const N=[a,b,c],w=[1,3,5],cap=[2,4,6];
   const F=U=>N.reduce((s,x,i)=>s+((x&~U)===0?w[i]:0),0);
   const D=U=>F(U)-cap.reduce((s,x,i)=>s+((U>>i)&1?x:0),0);
   const split=(U,V)=>N.reduce((s,x,i)=>s+((x&~(U|V))===0&&(x&~U)!==0&&(x&~V)!==0?w[i]:0),0);
   const cuts=Array.from({length:8},(_,i)=>i),M=Math.max(...cuts.map(D)),R=U=>M-D(U);
   for(const U of cuts)for(const V of cuts){
     const z=split(U,V);
     ok(R(U|V)+R(U&V)+z===R(U)+R(V),'regret identity');
     if(R(U)===0&&R(V)===0){ok(R(U|V)===0&&R(U&V)===0&&z===0,'optimal stability');optimalPairs++}
     for(const W of cuts){
       const r=R(U|V|W)+R(U&V)+R((U|V)&W)+z+split(U|V,W);
       ok(r===R(U)+R(V)+R(W),'chain accounting');chains++;
     }
     cutpairs++;
   }
   models++;
 }
 const X=(U)=>((3&~U)===0?3:0)-((U&1)?1:0)-((U&2)?1:0);
 ok(X(1)===-1&&X(2)===-1&&X(3)===1,'split');
 return {models,cutpairs,chains,optimalPairs};
}
console.log(JSON.stringify(replay()));
