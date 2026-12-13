"""F1c — Serie maestra de caudales mensuales afluentes (m3/s), 2011–2025.

Reglas (fijadas antes de calcular cualquier índice):
  1. Fuente principal: lo extraído de los informes de CENACE (f1b), fila 'usado'.
     Se construye 'Paute natural' = Mazar + Lateral Amaluza (afluente natural del
     complejo, sin el agua que ya pasó por Mazar).
  2. Relleno: insumos de Sterl et al. (2026) (f1a) SOLO para meses que CENACE no
     trae y SOLO si ese año de REVUB no es sintético.
  3. Un año de REVUB se declara 'sintético' (patrón medio reescalado, como
     advierte Sterl et al. 2026, Métodos) si su forma normalizada (Q/Q_medio_anual)
     es idéntica (±0,001) a la de otro año, o si su correlación con el patrón medio
     de los demás años es > 0,999 con desvío máximo < 0,03.
  4. Cada valor lleva su fuente: 'cenace', 'revub', o queda vacío.

Salidas:
  results/caudal_mensual_maestra.csv   (central, anio, mes, q_m3s, fuente)
  results/revub_anios_sinteticos.csv
"""
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"

rv = pd.read_csv(R / "revub_caudal_mensual.csv")
ce = pd.read_csv(R / "cenace_caudal_mensual.csv")
ce = ce[ce.usado & ~ce.duplicado]

NOMBRE_REVUB = {"Paute": "Paute natural", "Agoyán": "Agoyán",
                "Marcel LdW - Daule Peripa": "Daule-Peripa", "Delsitanisagua": "Delsitanisagua",
                "Coca Codo Sinclair": "Coca Codo Sinclair", "Minas SF": "Minas San Francisco"}
rv["central"] = rv.central.map(NOMBRE_REVUB)

# --- 3. detectar años sintéticos en REVUB
sint = []
for c, g in rv.dropna().groupby("central"):
    x = g.pivot(index="anio", columns="mes", values="q_m3s")
    forma = x.div(x.mean(axis=1), axis=0)
    for a in forma.index:
        otros = forma.drop(a)
        gemelo = (otros.sub(forma.loc[a], axis=1).abs().max(axis=1) < 1e-3).any()
        pat = otros.mean()
        r = np.corrcoef(forma.loc[a], pat)[0, 1]
        dev = (forma.loc[a] - pat).abs().max()
        if gemelo or (r > 0.999 and dev < 0.03):
            sint.append((c, a, bool(gemelo), round(r, 5), round(dev, 4)))
sint = pd.DataFrame(sint, columns=["central", "anio", "gemelo", "corr_patron", "desvio_max"])
sint.to_csv(R / "revub_anios_sinteticos.csv", index=False)

# --- 1. CENACE
piv = ce.pivot_table(index=["anio", "mes"], columns="central", values="q_m3s", aggfunc="first")
if {"Mazar", "Lateral Amaluza"} <= set(piv.columns):
    piv["Paute natural"] = piv["Mazar"] + piv["Lateral Amaluza"]
cen = piv.stack().rename("q_m3s").reset_index().rename(columns={"level_2": "central"}).dropna(subset=["q_m3s"])
cen["fuente"] = "cenace"

# --- 2. relleno con REVUB no sintético
rv = rv.dropna()
rv = rv.merge(sint[["central", "anio"]].assign(s=1), on=["central", "anio"], how="left")
rv = rv[rv.s.isna()].drop(columns="s")
rv["fuente"] = "revub"
clave = ["central", "anio", "mes"]
falta = rv.merge(cen[clave], on=clave, how="left", indicator=True)
falta = falta[falta._merge == "left_only"].drop(columns="_merge")
m = pd.concat([cen, falta[clave + ["q_m3s", "fuente"]]]).sort_values(clave)
# R1b (sesión 6, tras la auditoría): REVUB trae caudal 0 en meses previos a la operación
# (Coca Codo ene–abr 2016, Minas San Francisco ene–sep 2018). No son observaciones: se quitan.
m = m[m.q_m3s > 0]
m.to_csv(R / "caudal_mensual_maestra.csv", index=False, float_format="%.3f")

print("Años sintéticos en REVUB (no se usan):")
print(sint.to_string(index=False))
def etiqueta(s):
    if len(s) == 0:
        return "."
    if (s == "cenace").all():
        return "C" if len(s) == 12 else "c"
    if (s == "revub").all():
        return "R" if len(s) == 12 else "r"
    return "M"
cob = m.groupby(["central", "anio"])["fuente"].apply(etiqueta).unstack()
print("\nCobertura (C=CENACE 12 meses, R=Sterl/REVUB, M=mezcla, minúscula=año incompleto, .=sin dato):")
print(cob.fillna(".").to_string())
