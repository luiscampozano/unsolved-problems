"""F11 (pre-registrado, diario 2026-12-12, sesión 5): demanda servida y racionamientos.
1. Demanda de energía mensual (GWh) de las tablas "Comparación de demanda de energía..." de los
   informes anuales CENACE (data/raw/cenace/txt). Cada tabla trae el año anterior y el del informe;
   si un año aparece en dos informes gana el más reciente. La definición publicada puede cambiar
   entre informes (nacional / incluye exportaciones): se compara siempre dentro de una misma tabla.
2. Energía de racionamientos oficial (texto de los informes): 2023 = 130,0126 GWh; 2024 = 1.922,69 GWh.
3. Estimación propia 2024: Σ max(0, D2023·(1+g) − D2024) en abr y sep–dic, g = crecimiento medio
   ene–mar 2024 vs 2023 (misma tabla del informe 2024). Debe quedar a ≤ 25 % del oficial.
4. Fracción del déficit amazónico (F9b, F10c) que terminó en racionamiento, 2023 y 2024.
5. MW de F9b como % de la demanda media 2024.
Salidas: results/f11_demanda_mensual.csv, results/f11_racionamiento.csv
"""
import re
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]; R = BASE / "results"; TXT = BASE / "data/raw/cenace/txt"
MESES = {"ene": 1, "feb": 2, "mar": 3, "abr": 4, "may": 5, "jun": 6, "jul": 7, "ago": 8, "sep": 9, "oct": 10, "nov": 11, "dic": 12}
NUM = re.compile(r"(?<![\d.,])(\d{1,2}[ .]\d{3},\d{2}|\d{3,4},\d{2}|\d{1,2},\d{3}\.\d{2})(?![\d])")


def num(s):
    s = s.replace(" ", "")
    if re.fullmatch(r"\d{1,2},\d{3}\.\d{2}", s):
        return float(s.replace(",", ""))
    return float(s.replace(".", "").replace(",", "."))


filas = []
for f in sorted(TXT.glob("01_Parte_1_Informe_Anual_*.txt")):
    ra = int(re.search(r"Anual_(\d{4})", f.name).group(1))
    L = f.read_text(errors="ignore").split("\n")
    i = 0
    while i < len(L):
        ctx = " ".join(L[max(0, i - 6):i + 1]).upper()
        m = re.match(r"\s*MES\s+(\d{4})\s+(\d{4})", L[i])
        if m and "DEMANDA DE ENERG" in ctx and int(m.group(2)) == ra:
            y0, y1 = int(m.group(1)), int(m.group(2))
            for j in range(i + 1, min(i + 60, len(L))):
                t = L[j].strip()
                if t.upper().startswith("TOTAL") or re.match(r"\s*MES\s+\d{4}", L[j]):
                    break
                mm = re.match(r"([A-Za-zé]{3})\.?\s", t)
                if mm and mm.group(1).lower() in MESES:
                    ns = NUM.findall(t)
                    if len(ns) >= 2:
                        filas += [(ra, y0, MESES[mm.group(1).lower()], num(ns[0])), (ra, y1, MESES[mm.group(1).lower()], num(ns[1]))]
        i += 1
d = pd.DataFrame(filas, columns=["informe", "anio", "mes", "gwh"]).drop_duplicates()
cons = d.groupby(["anio", "mes"]).gwh.agg(["min", "max", "count"])
dif = cons[(cons["count"] > 1) & ((cons["max"] / cons["min"] - 1) > 0.005)]
if len(dif):
    print("meses con cifras distintas entre informes (> 0,5 %):", len(dif), "→ gana el informe más reciente")
dm = d.sort_values("informe").groupby(["anio", "mes"]).last().reset_index()
dm.to_csv(R / "f11_demanda_mensual.csv", index=False, float_format="%.2f")
print("Demanda servida mensual (GWh), por año:")
print(dm.pivot_table(index="anio", columns="mes", values="gwh").round(0).to_string())
print("totales:", dm.groupby("anio").gwh.agg(["sum", "count"]).round(1).to_dict("index"))

# 3) estimación propia de energía racionada 2024 (tabla del informe 2024)
t = d[d.informe == 2024].pivot_table(index="mes", columns="anio", values="gwh")
g = (t.loc[1:3, 2024] / t.loc[1:3, 2023] - 1).mean()
esp = t[2023] * (1 + g)
meses_rac = [4, 9, 10, 11, 12]
falt = (esp - t[2024]).clip(lower=0)
est = falt.loc[[m for m in meses_rac if m in falt.index]].sum()
OF24, OF23 = 1922.69, 130.0126
print(f"\n3) crecimiento ene–mar 2024 = {100 * g:.1f} %; energía racionada estimada 2024 = {est:.0f} GWh "
      f"(meses: {[m for m in meses_rac if m in falt.index]}); oficial = {OF24:.0f} → diferencia {100 * (est / OF24 - 1):+.0f} % "
      f"({'OK' if abs(est / OF24 - 1) <= 0.25 else 'FUERA DE 25 %'})")
print("   faltante por mes:", falt.round(0).to_dict())

# 4) fracción del déficit amazónico que terminó en racionamiento
f9 = pd.read_csv(R / "f9b_deficit_mensual.csv")
f10 = pd.read_csv(R / "f10c_deficit_observado.csv")
filas = []
for y, of in [(2023, OF23), (2024, OF24)]:
    lo = f9[f9.anio == y].def_sistema_obs.sum(); hi = f9[f9.anio == y].def_sistema_dis.sum(); ob = f10[f10.anio == y].deficit.sum()
    filas.append(dict(anio=y, racionamiento_oficial_gwh=of, deficit_amazonico_min=lo, deficit_amazonico_max=hi, deficit_observado=ob,
                      fraccion_min=of / hi, fraccion_max=of / lo, fraccion_obs=of / ob))
r = pd.DataFrame(filas)
# 5) MW como % de la demanda media 2024
dem24 = dm[dm.anio == 2024].gwh.sum() * 1000 / (366 * 24)
res = pd.read_csv(R / "f9b_resumen.csv")
r["demanda_media_2024_mw"] = dem24
r.to_csv(R / "f11_racionamiento.csv", index=False, float_format="%.3f")
print("\n4) racionamiento frente al déficit hidroeléctrico amazónico\n", r.round(2).to_string(index=False))
print(f"\n5) demanda media servida 2024 = {dem24:.0f} MW")
for _, x in res[res.recurso.str.contains("firme|mezcla")].iterrows():
    print(f"   {x.coca} {x.recurso}: P90 {x.MW_90:.0f} MW = {100 * x.MW_90 / dem24:.1f} % de la demanda media")
