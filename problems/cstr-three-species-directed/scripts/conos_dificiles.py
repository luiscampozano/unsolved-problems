#!/usr/bin/env python3
"""Certificados de las redes difíciles, cono por cono: cada cono resuelto se guarda, así que varias pasadas con otra semilla y más tiempo se suman.
Uso: DIFICIL=1 TLP=2 python3 scripts/conos_dificiles.py ids.txt conos.jsonl segundos_por_cono semilla procesos [salida.jsonl]
Con salida.jsonl escribe, con el formato de no_biestables4.py, los certificados de las redes que ya tienen todos sus conos."""
import sys,json,signal,time,random
from multiprocessing import Pool
import no_biestables4 as z, no_biestables_conos as nb
from no_biestables_conos import *
L={int(l.split()[0]):tuple(map(int,l.split()[1:])) for l in open("catalog/redes4.txt")}
def conos(N):
    vis=set()
    for q in PR:
        n=tuple(q[r] for r in N)
        if frozenset(n) in vis: continue
        vis.add(frozenset(n)); mm=sum(1<<r for r in n)
        for k in range(20):
            if not any(mm&~s==0 for s in REG[k]): yield n,k
def uno(a):
    try: return uno_(a)
    except TimeoutError: signal.setitimer(signal.ITIMER_REAL,0); return a[0],a[1],a[2],None,'tiempo',a[3]   # la alarma llegó al cerrar
def uno_(a):
    i,n,k,T,sem=a; signal.signal(signal.SIGALRM,z.alarma); rng=np.random.default_rng([sem,i,k,*n]); t0=time.time(); r=None; m="tiempo"; signal.setitimer(signal.ITIMER_REAL,T,1)
    try:
        red=nb.Red(n)
        while r is None:
            o=nb.caso(red,k,{},rng); m=o[-1][0]
            if m in ('inf','ok'): r=json.loads(nb.forma(i,[(n,k,[[z_,C,list(a_.items()),d] for z_,C,a_,d in o])]))[1][0]
    except (TimeoutError,AssertionError): r=None
    finally: signal.signal(signal.SIGALRM,signal.SIG_IGN); signal.setitimer(signal.ITIMER_REAL,0)
    nb.LPC.clear(); nb.FAC.clear() if len(nb.FAC)>100000 else None
    return i,n,k,r,m,time.time()-t0
if __name__=="__main__":
    ids=[int(x) for x in open(sys.argv[1])]; F=sys.argv[2]; T=float(sys.argv[3]); sem=int(sys.argv[4]); he={}
    assert all(all(any(D[r][e] for r in L[i]) for e in range(3)) for i in ids)
    if os.path.exists(F):
        for l in open(F): i,r=json.loads(l); he[i,tuple(r[0]),r[1]]=r
    con={i for i in ids if os.environ.get('DELTA')!='1' or z.deltas(L[i])}   # DELTA=1: solo las redes que tienen ese peso
    ya1=set(he); ya0=sum((i,n,k) in ya1 for i in ids for n,k in conos(L[i]))
    J=[(i,n,k,T,sem) for i in ids if i in con for n,k in conos(L[i]) if (i,n,k) not in he]; J0=len(J)
    if os.environ.get('PARTE'): pp,ps=map(int,os.environ['PARTE'].split('/')); J=[x for x in J if (x[0]*7919+x[2]*31+sum(x[1]))%ps==pp]   # reparto entre máquinas
    random.Random(sem).shuffle(J); fa=Counter(); t0=time.time()
    with open(F,"a") as out, Pool(int(sys.argv[5]),maxtasksperchild=20) as P:
        for i,n,k,r,m,t in P.imap_unordered(uno,J):
            if r: he[i,n,k]=r; out.write(json.dumps([i,r],separators=(",",":"))+"\n"); out.flush()
            else: fa[i]+=1
    from cuenta import balance
    to={i:list(conos(L[i])) for i in ids}; nt=sum(map(len,to.values())); balance('conos_dificiles (conos de las redes -> conos resueltos en esta pasada)',nt,len(J)-sum(fa.values()),{'ya resuelto en una pasada anterior':ya0,'le toca a otra máquina (PARTE)':J0-len(J),'no se intentó: red sin peso Delta (pasada solo para ese peso)':sum((i,n,k) not in ya1 for i in ids if i not in con for n,k in to[i]),'sin resolver, sigue pendiente':sum(fa.values())})
    comp=[i for i in ids if all((i,n,k) in he for n,k in conos(L[i]))]
    print(f"semilla {sem}, {T:.0f} s: conos intentados {len(J)}, sin resolver {sum(fa.values())} | redes completas {len(comp)} de {len(ids)}; incompletas: {len(ids)-len(comp)} | {time.time()-t0:.0f} s",flush=True)
    if len(sys.argv)>6: open(sys.argv[6],"w").writelines(json.dumps([i,[he[i,n,k] for n,k in conos(L[i])]],separators=(",",":"))+"\n" for i in comp)
