function replay(){
 const require=(c,m)=>{if(!c)throw Error(m)};
 const bits=(a,n)=>Array.from({length:n},(_,i)=>i).filter(i=>(a>>i)&1);
 const f=(N,U)=>(N&~U)===0;
 const test=(N,w,c,U,V)=>{
  const M=T=>N.reduce((a,x,i)=>a+(f(x,T)?w[i]:0),0);
  const C=T=>c.reduce((a,x,i)=>a+((T>>i)&1?x:0),0);
  const d=T=>M(T)-C(T);
  const extra=N.reduce((a,x,i)=>a+(f(x,U|V)&&!f(x,U)&&!f(x,V)?w[i]:0),0);
  require(d(U|V)+d(U&V)===d(U)+d(V)+extra,'cut identity');
  return extra;
 };
 let abstract=0,coupled=0;
 for(let a=1;a<=7;a++)for(let b=1;b<=7;b++)for(let c=1;c<=7;c++)for(let U=0;U<=7;U++)for(let V=0;V<=7;V++){
  if(test([a,b,c],[1,3,5],[2,4,6],U,V)>0)coupled++;
  abstract++;
 }
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 function factors(m){const a=[];for(let p=2;p*p<=m;p++){if(m%p===0){a.push(p);while(m%p===0)m/=p}}if(m>1)a.push(m);return a;}
 let actual=0,split=0,first=null;
 for(let n=2;n<=180;n++){
  const owners=[],tau=new Map();
  for(let a=0;a<n;a++)if(owners.every(b=>gcd(n-a,n-b)===1)){
   owners.push(a);for(const p of factors(n-a))tau.set(p,a);
  }
  for(let a=1;a<n;a++)for(const p of factors(n-a)){
   const j=Math.floor(n/p)-(n-a)/p;
   const qs=factors((n-a)/p).filter(q=>q!==p&&q>1&&tau.has(q)&&tau.get(q)>0&&tau.get(q)<a&&q<p);
   if(!qs.length)continue;
   const bs=[...new Set(qs.map(q=>tau.get(q)))].sort((a,b)=>a-b);
   require(bs.every(b=>owners.includes(b)),'actual owner');
   actual++;
   const m=bs.length,mask=(1<<m)-1,U=1,V=mask^1;
   if(test([mask],[3],Array(m).fill(1),U,V)>0){
    split++;if(!first)first={n,a,p,j,qs,bs,owners};
   }
  }
 }
 require(first.n===35&&first.a===5&&first.p===5&&first.j===1&&JSON.stringify(first.qs)==='[2,3]'&&JSON.stringify(first.bs)==='[1,2]','genuine split witness');
 const d=(U)=>((3&~U)===0?3:0)-bits(U,2).length;
 require(d(1)===-1&&d(2)===-1&&d(3)===1,'singleton false inference');
 require(test([],[],[1,1],1,2)===0,'empty control');
 require(test([1],[1],[1],1,1)===0,'equal-cut boundary');
 return {abstract,coupled,actual,split,first};
}
console.log(JSON.stringify(replay()));
