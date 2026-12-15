"""Ronda 2, línea 2 (R2): las tres reglas de credibilidad en problemas hermanos.

Cada problema se describe con mundos (chance, n = veces que se vive la experiencia actual,
N = número total de observadores/despertares del mundo). Las reglas son las mismas del motor:
  tercio ∝ chance·n     Lewis ∝ chance·n/N     mitad ∝ chance·[n ≥ 1]
Salida: resultados/r2_hermanos.json
"""
import json, os
from fractions import Fraction as F

def cred(regla, mundos):
    if regla == 'tercio':
        p = [ch * n for ch, n, N in mundos]
    elif regla == 'lewis':
        p = [ch * F(n, N) for ch, n, N in mundos]
    else:
        p = [ch if n >= 1 else F(0) for ch, n, N in mundos]
    z = sum(p)
    return [x / z for x in p]

k = 10 ** 12
problemas = {
    # Bostrom (2002): dos teorías igual de probables; la grande tiene k veces más observadores.
    # Experiencia: "existo como observador" (la viven todos).  Pregunta: P(teoría grande).
    'Filósofo Presuntuoso, P(teoría grande), k=10^12': ([(F(1, 2), 1, 1), (F(1, 2), k, k)], 1),
    # Juicio Final (Carter–Leslie): humanidad total 200 mil millones o 200 billones (×1000);
    # experiencia: "mi número de nacimiento es r" (r ≤ ambas). Pregunta: P(humanidad pequeña).
    'Juicio Final, P(humanidad pequeña), factor 1000': ([(F(1, 2), 1, 1), (F(1, 2), 1, 1000)], 0),
    # Conitzer (2015, Phil. Stud.): dos monedas, despierta lunes y martes y ve la moneda del día.
    # Mundos HH, HT, TH (TT descartado al ver cara). Pregunta: P(ambas iguales | veo cara); el domingo es 1/2.
    'Dos monedas de Conitzer, P(iguales | veo cara)': ([(F(1, 4), 2, 2), (F(1, 4), 1, 2), (F(1, 4), 1, 2)], 0),
    # Bella original, después de "es lunes": n = 1 en ambos mundos, N = 1 (cara) o 2 (sello). P+(cara).
    'Bella original, P+(cara) tras "es lunes"': ([(F(1, 2), 1, 1), (F(1, 2), 1, 2)], 0),
    # Technicolor (Titelbaum 2008): cada despertar en cuarto rojo o azul al azar; con sello, un día
    # de cada color. Ve rojo: mundos cara-rojo (1/4), sello rojo-azul (1/4), sello azul-rojo (1/4). P(cara).
    'Technicolor (Titelbaum 2008), P(cara) al ver rojo': ([(F(1, 4), 1, 1), (F(1, 4), 1, 2), (F(1, 4), 1, 2)], 0),
    # Bella original al despertar: P(cara).
    'Bella original, P(cara) al despertar': ([(F(1, 2), 1, 1), (F(1, 2), 2, 2)], 0),
}
res = {}
for nombre, (mundos, idx) in problemas.items():
    res[nombre] = {r: str(cred(r, mundos)[idx]) for r in ('tercio', 'lewis', 'mitad')}
costos = {
    'tercio': 'Filósofo Presuntuoso: casi certeza en la teoría grande sin ningún experimento',
    'lewis': 'Juicio Final: 1000/1001 a favor del fin cercano solo por el número de nacimiento; y P+(cara) = 2/3 tras "es lunes"',
    'mitad': 'Technicolor: con un detalle al azar distinto en cada despertar da 1/3, igual que el tercerista; dos monedas: 1/3 a "iguales" sea cual sea la cara que vea, aunque el domingo sabía que es 1/2 (viola Reflexión); y no condicionaliza al saber "es lunes"',
}
out = {'credibilidades': res, 'costo_de_cada_regla': costos}
d = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'resultados')
json.dump(out, open(os.path.join(d, 'r2_hermanos.json'), 'w'), indent=1, ensure_ascii=False)
for k_, v in res.items():
    print(k_, v)
