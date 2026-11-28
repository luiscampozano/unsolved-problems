M=283549
gates=[('or',2,4),('not',3),('or',1,2),('and',6,7),('or',5,8),('or',0,8),('and',5,10),('not',9),('or',11,12)]
def ev(x):
    v=list(x)
    for g in gates:
        if g[0]=='or': v.append(v[g[1]] or v[g[2]])
        elif g[0]=='and': v.append(v[g[1]] and v[g[2]])
        else: v.append(not v[g[1]])
    return v[13]
ok=True; edges=[]; loops=[]
for i in range(5):
    for j in range(5):
        x=[k in (i,j) for k in range(5)]
        want=(M>>(5*min(i,j)+max(i,j)))&1==1
        if ev(x)!=want: ok=False; print('FAIL',i,j)
        if i<j and want: edges.append((i,j))
        if i==j and want: loops.append(i)
print('ok',ok,'gates',len(gates)); print('edges',edges); print('diag on',loops)
print('bits used', sorted(5*min(i,j)+max(i,j) for i in range(5) for j in range(i,5)))
print(bin(M), M.bit_length())
