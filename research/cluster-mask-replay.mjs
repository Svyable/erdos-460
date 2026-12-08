function replay() {
  const holes = [
    {N:128,n:192,j:3,B:11},
    {N:512,n:768,j:4,B:22},
    {N:4608,n:6960,j:5,B:67},
  ];
  const max=16000, spf=new Int32Array(max+1);
  for(let p=2;p<=max;p++) if(!spf[p])
    for(let m=p;m<=max;m+=p) if(!spf[m]) spf[m]=p;
  spf[1]=max+1;
  const R=(m,y)=>m>0 && m<=max && spf[m]>y;
  const mask=(m,y)=>!holes.some(({n,j,B})=>Math.abs(m-n)<=B && y>j);
  const A=(m,y)=>R(m,y)&&mask(m,y);
  const assert=(b)=>{if(!b) throw Error("identity failed");};
  let protectedTests=0, clusterTests=0, transportHits=0, windowTests=0, productFailures=0;
  for(const {N,n,j,B} of holes) {
    for(let d=1;d<=B;d++) assert(A(n-d,d)===(d===1));
    for(let h=0;h<=B;h++) for(let d=j+1;d<=B;d++){
      assert(!A(n+h-d,d)); clusterTests++;
    }
    for(let m=n-B;m<=n+B;m++) for(let y=1;y<=j;y++){
      assert(A(m,y)===R(m,y)); protectedTests++;
    }
    for(let h=0;h<=B;h++) for(let d=h+1;d<=8*B;d++) {
      if(A(n+h-d,d)){
        assert(A(n-(d-h),d-h)); transportHits++;
      }
    }
    for(let y of [j,j+1,B,2*B]) for(let H of [1,3,B,2*B,8*B]) {
      let lost=0, energy=0, peak=0;
      for(let x=n-B-H;x<=n+B;x++) {
        let c=0;
        for(let u=x+1;u<=x+H;u++) if(R(u,y)&&!A(u,y)) c++;
        lost+=c; energy+=c*c; peak=Math.max(peak,c);
      }
      const M=2*B+1;
      assert(lost<=H*M && peak<=Math.min(H,M) && energy<=H*M*Math.min(H,M));
      windowTests++;
    }
    for(let m=n-B;m<=n+B;m++) {
      const p=spf[m], u=m/p;
      if(u>1 && p>j && R(u,p-1) && A(p,j+1) && A(u,j+1) && !A(m,j+1))
        productFailures++;
    }
  }
  assert(productFailures>0);
  return {protectedTests,clusterTests,transportHits,windowTests,productFailures};
}
console.log(JSON.stringify(replay()));
