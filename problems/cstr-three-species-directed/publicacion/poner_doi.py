#!/usr/bin/env python3
"""Pone el DOI en los papers y catálogos y rehace los PDF.  Uso: python3 publicacion/poner_doi.py 10.5281/zenodo.NNN
No publica nada. Comprueba todo antes de escribir; si algo no encaja, no cambia ningún archivo."""
import os,re,shutil,subprocess,sys,datetime
P=os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); R=os.path.abspath(os.path.join(P,'..','..'))
if len(sys.argv)!=2 or not re.fullmatch(r'10\.5281/zenodo\.\d{6,}',sys.argv[1]): sys.exit(__doc__)
D=sys.argv[1]; U='https://doi.org/'+D; MD=f'[{D}]({U})'; C='problems/cstr-three-species-directed'
h=datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=-5))).date()
ES='enero febrero marzo abril mayo junio julio agosto septiembre octubre noviembre diciembre'.split(); EN='January February March April May June July August September October November December'.split()
pdf={'EN':'Campozano_2026_multistationarity_three_species_EN.pdf','ES':'Campozano_2026_multiestacionariedad_tres_especies_ES.pdf'}
fila=(f"| 18 | Chemical engineering (reaction networks) | Which three-species networks in a fully open CSTR can have several steady states, for any number of reactions? | Own problem, continuing no. 15; after [Joshi & Shiu (2012)](https://arxiv.org/abs/1108.5238) | "
 "Complete classification: a bimolecular network is multistationary if and only if it contains one of 1,292 atoms (22, 397, 515 and 358 with two, three, four and five reactions), up to permuting the species. 352 atoms are bistable and 940 are not. Computed, not in Lean: 251 minimal bistable networks with three reactions | "
 "✅ Classification and bistability of the atoms checked by the Lean kernel (no sorry, standard axioms only; clean rebuild 25 Dec 2026); two audit rounds by Gemini Helium (one gap found in the computed part, closed with a new lemma). One related manuscript could not be read | "
 f"[`{C}/`]({C}/) | [EN]({C}/paper/{pdf['EN']}) · [ES]({C}/paper/{pdf['ES']}) · DOI {MD} |\n")
fila2=(f"| Multistationarity of three-species networks: complete classification (Lean 4) | [PDF](../{C}/paper/{pdf['EN']}) | [PDF](../{C}/paper/{pdf['ES']}) | "
 f"[Gemini Helium](../{C}/review/gemini_review.md), [round 2](../{C}/review/gemini_review_2.md) · [response](../{C}/review/respuesta_gemini.md) | {MD} |\n")
tex=lambda f:f'\\date{{{f}\\\\[2pt] DOI: \\href{{{U}}}{{{D}}}}}'
def tras(s,ini,nueva):
    m=re.findall(r'(?m)^'+re.escape(ini)+r'.*\n',s); assert len(m)==1,ini; return s.replace(m[0],m[0]+nueva)
def uno(s,pat,nuevo):
    assert len(re.findall(pat,s))==1,pat; return re.sub(pat,lambda m:nuevo,s)
cambios={
 f'{P}/paper/main_es.tex':lambda s:uno(s,r'\\date\{.*DOI: pendiente\}',tex(f'{h.day} de {ES[h.month-1]} de {h.year}')),
 f'{P}/paper/main.tex':lambda s:uno(s,r'\\date\{.*DOI: pending\}',tex(f'{h.day} {EN[h.month-1]} {h.year}')),
 f'{P}/README.md':lambda s:uno(s,r'Borrador revisado por Gemini en dos rondas \(`review/`\), sin publicar, sin DOI\.',f'Revisado por Gemini en dos rondas (`review/`). DOI {MD}.'),
 f'{P}/TABLERO.md':lambda s:uno(s,r'\| Decisión de publicar \|.*\|',f'| Publicación | DOI {MD} | {h.isoformat()} | Ver `publicacion/PASOS.md` |'),
 f'{R}/README.md':lambda s:tras(s,'| 17 | ',fila),
 f'{R}/papers/README.md':lambda s:tras(s,'| Bistability of two-species networks',fila2)}
assert '\n| 18 | ' not in open(f'{R}/README.md').read(),'ya existe la fila 18'
nuevos={f:g(open(f).read()) for f,g in cambios.items()}
for f,s in nuevos.items(): open(f,'w').write(s); print('cambiado:',os.path.relpath(f,R))
for t,l in (('main','EN'),('main_es','ES')):
    for _ in range(2): subprocess.run(['pdflatex','-interaction=nonstopmode','-halt-on-error',t],cwd=f'{P}/paper',stdout=subprocess.DEVNULL,check=True)
    shutil.copy(f'{P}/paper/{t}.pdf',f'{P}/paper/{pdf[l]}')
    assert D in subprocess.run(['pdftotext','-l','1',f'{P}/paper/{pdf[l]}','-'],capture_output=True,text=True,check=True).stdout; print('PDF con el DOI:',pdf[l])
