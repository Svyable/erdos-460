import subprocess
rows=[l.split(',') for l in open('test_scan.csv').read().splitlines()[1:]]
bad=0
for r in rows[::7]:
    n=int(r[0])
    for A,col in ((int(r[1]),2),(int(r[3]),4)):
        out=subprocess.run(['./rough_res',str(A),str(n),'x'],capture_output=True,text=True).stdout
        W=float(out.split()[5].split('=')[1])
        if abs(W-float(r[col]))>1e-5: bad+=1; print('bad',r,A,W)
print('checked',len(rows[::7]),'bad',bad)
