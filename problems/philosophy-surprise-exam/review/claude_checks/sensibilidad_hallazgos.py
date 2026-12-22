import json,itertools,copy,os
d=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','resultados','matriz_principal.json')))
fam={v['id']:v['familia'] for v in d['variantes']}
M0={f:{c:x['veredicto'] for c,x in r.items()} for f,r in d['matriz'].items()}
CS=list(next(iter(M0.values())))
FD,FF='FALLO POR DISEÑO','FALLO DESCUBIERTO'
def an(M):
  P=lambda f,c:M[f][c]=='PASA'
  F=lambda f,c:M[f][c] in(FD,FF)
  cons=[f for f in M if f not in('F3-BS',) and not F(f,'C1')]
  inc=lambda i,j,cs:any(P(i,c)and F(j,c) for c in cs)and any(P(j,c)and F(i,c) for c in cs)
  pr=[p for p in itertools.combinations(cons,2) if inc(*p,CS)]
  loo=[p for p in pr if all(inc(*p,[c for c in CS if c!=x]) for x in CS)]
  fp={tuple(sorted((fam[a],fam[b]))) for a,b in pr if fam[a]!=fam[b]}
  clean=[f for f in cons if not any(F(f,c) for c in CS)]
  return len(cons),len(pr),len(loo),len(fp),clean,loo
def t(n,ch,drop=()):
  M=copy.deepcopy(M0)
  for f,c,v in ch: M[f][c]=v
  for f in drop: M.pop(f)
  print(n,an(M))
t('base',[])
oth=[('F3-WS','C10a',FD),('F3-BS','C10a','FUERA DE ALCANCE'),('F3-BS','C3',FD),('F1-HM','C5',FD),('F4-TOP','C6',FD),('F4-TOP','C7',FD)]
t('H2,H4,H5,H8',oth)
t('+F6-KR C4 FA',oth+[('F6-KR','C4','FUERA DE ALCANCE')])
t('F2Q C3 FA',[('F2-Q','C3','FUERA DE ALCANCE')])
t('F2Q C3 PASA',[('F2-Q','C3','PASA')])
