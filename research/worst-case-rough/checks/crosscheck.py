# Cross-check greedy.c against literal FC definition (literal.txt, gcd-based) for n<400,
# and rough sums against brute force.
lit={int(l.split()[0]):l.split()[1:] for l in open('literal.txt')}
bad=0
for l in open('greedy_small.txt'):
    d=dict(x.split('=') for x in l.split())
    t,r,ns=lit[int(d['n'])]
    if abs(float(t)-float(d['total']))>1e-8 or abs(float(r)-float(d['rough']))>1e-8 or int(ns)!=int(d['nsel']): bad+=1
print('greedy.c vs literal definition, 2<=n<400: mismatches =',bad)
print('selected(true,6) =', 'see GreedyScanTests: {1,5}; greedy n=6 output:', [l.strip() for l in open('greedy_small.txt') if l.startswith('n=6 ')])
