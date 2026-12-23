"""Coordinación (Claude), 22-dic-2026. ¿Sobrevive (c) si se quitan TODAS las variantes cuya sorpresa
es trivial en su modelo testigo (diagnostico_sorpresa_trivial.md), y no solo F3-MIX?
Salida: consistentes, pares, pares que resisten quitar una prueba, pares de familias."""
import runpy, io, contextlib, os
with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sensibilidad_hallazgos.py'))
T = ['F3-MIX', 'F2-Q', 'F2-B', 'F2-C', 'F3-WS', 'F6-DZ']
for n, fuera in (('base', []), ('sin triviales', T), ('tampoco F4-TOP', T + ['F4-TOP']), ('tampoco F6-KR', T + ['F4-TOP', 'F6-KR'])):
    r = g['an']({f: v for f, v in g['M0'].items() if f not in fuera})
    print(f"{n}: consistentes={r[0]}, pares={r[1]}, LOO={r[2]}, pares de familias={r[3]}, sin fallos={r[4]}")
