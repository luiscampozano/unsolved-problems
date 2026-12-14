"""F5: simulación de frecuencias (lo que se puede MEDIR, no lo que se debe CREER).

Se simulan N corridas del experimento (moneda justa). Por corrida:
  cara  -> despertar lunes (H1); el martes duerme y sueña (H2 es un sueño)
  sello -> despertar lunes (T1) y martes (T2)
En la variante de Ackermans (2026) la Bella sueña lunes y martes antes de
cada día, en las cuatro ubicaciones H1, H2, T1, T2.
Reporta: fracción de corridas con cara (por corrida), fracción de despertares
con cara (por despertar), fracción de ubicaciones-sueño de cada tipo, y la
ganancia media de una apuesta a cara pagada por despertar o por corrida.
Analogía de planta: contar lotes vs. contar inspecciones; si un lote malo se
inspecciona dos veces, la fracción de inspecciones malas no es la de lotes.
Salida: resultados/f5_frecuencias.json
"""
import json, os
import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
SAL = os.path.join(AQUI, '..', 'resultados'); os.makedirs(SAL, exist_ok=True)
N = 1_000_000
rng = np.random.default_rng(20261214)          # semilla fija: reproducible
cara = rng.random(N) < 0.5
n_cara = int(cara.sum()); n_sello = N - n_cara

por_corrida = n_cara / N
despertares = n_cara * 1 + n_sello * 2
por_despertar = n_cara / despertares
# apuesta: paga +1 si cara, -1 si sello, por cada despertar o una vez por corrida
apuesta_despertar = (n_cara * 1 - n_sello * 2) / N
apuesta_corrida = (n_cara - n_sello) / N
# variante del sueño: 2 sueños por corrida (lunes y martes)
suenos = 2 * N
frac = {'H1': n_cara / suenos, 'H2': n_cara / suenos, 'T1': n_sello / suenos, 'T2': n_sello / suenos}
# condicionar en "me despiertan hoy" (descarta H2): fracción de cara
cond_despierto = frac['H1'] / (frac['H1'] + frac['T1'] + frac['T2'])
# entre despertares de lunes: fracción de cara
lunes = n_cara / (n_cara + n_sello)

r = {'N_corridas': N, 'semilla': 20261214,
     'cara_por_corrida': round(por_corrida, 5),
     'cara_por_despertar': round(por_despertar, 5),
     'cara_entre_despertares_de_lunes': round(lunes, 5),
     'ganancia_media_apuesta_cara_pagada_por_despertar': round(apuesta_despertar, 5),
     'ganancia_media_apuesta_cara_pagada_por_corrida': round(apuesta_corrida, 5),
     'sueño_fraccion_ubicaciones': {k: round(v, 5) for k, v in frac.items()},
     'sueño_condicionado_a_despertar_cara': round(cond_despierto, 5),
     'esperado': {'cara_por_corrida': 0.5, 'cara_por_despertar': 1/3, 'lunes': 0.5,
                  'apuesta_despertar': -0.5, 'apuesta_corrida': 0.0, 'H2': 0.25,
                  'sueño_condicionado': 1/3}}
ok = (abs(por_corrida - .5) < .003 and abs(por_despertar - 1/3) < .003 and abs(lunes - .5) < .003
      and abs(cond_despierto - 1/3) < .003 and abs(apuesta_despertar + .5) < .006)
r['coincide_con_lo_esperado'] = bool(ok)
json.dump(r, open(os.path.join(SAL, 'f5_frecuencias.json'), 'w'), ensure_ascii=False, indent=1)
print(json.dumps(r, ensure_ascii=False, indent=1))
assert ok
