"""F12 (pre-registrado, diario 2026-12-13, sesión 6): MW del sistema amazónico corregido tras la
auditoría de Gemini Hydrogen.
- R2: incluye San Francisco como cascada de Agoyán: E_SF = ρ·E_Agoyán(gemelo), ρ = mediana de la
  razón anual de energía SF/Agoyán (CENACE, años con ambos datos).
- R3: bandas de sensibilidad del tope efectivo Qc (Paute y Agoyán a −20 %, base, +20 %; k re-ajustado
  con Qc fijo en 2017–2021) y variante de Paute con caudal NATURAL de entrada a Mazar (30538).
- Coca Codo: potencial hidrológico con los dos supuestos de F9b ("obs" y "dis").
- Déficit = mediana del mes calendario (2017–2025) − energía del sistema, solo si > 0.
- R4: los MW solar/eólico con perfiles MSR son un PISO (año climatológico fijo, balance mensual).
Salidas: results/f12_gemelos.csv, results/f12_componentes_mensual.csv, results/f12_deficit_mensual.csv, results/f12_resumen.csv,
         results/f12_rango_final.csv
"""
import json
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]; R = BASE / "results"
A0, A1 = 2017, 2025
idx = pd.MultiIndex.from_product([range(A0, A1 + 1), range(1, 13)], names=["anio", "mes"])
horas = pd.Series([24 * pd.Period(f"{a}-{m:02d}").days_in_month for a, m in idx], index=idx)


def serie(carpeta, patron):
    f = []
    for p in sorted((BASE / carpeta).glob(patron)):
        for it in json.loads(p.read_text()).get("items", []):
            if it.get("valueedit") is not None:
                f.append(((pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).tz_localize(None).normalize(), float(it["valueedit"])))
    return pd.DataFrame(f, columns=["fecha", "v"]).drop_duplicates("fecha").set_index("fecha").v.sort_index().clip(lower=0)


def energia_mensual(e_diaria):
    g = e_diaria.groupby([e_diaria.index.year, e_diaria.index.month]).agg(["sum", "size"])
    g.index.names = ["anio", "mes"]
    return (g["sum"] / 1000)[g["size"] >= 28]


def ajustar(q, E, qcs):
    """Devuelve (Qc, k, error validación mediano %, simulación mensual) para el mejor Qc de la lista."""
    n = q.groupby([q.index.year, q.index.month]).size(); ok = n[n >= 28].index
    mejor = None
    for qc in qcs:
        x = (q.clip(upper=qc) * 24 / 1000).groupby([q.index.year, q.index.month]).sum().reindex(ok)
        x.index.names = ["anio", "mes"]
        d = pd.concat([x.rename("x"), E.rename("e")], axis=1).dropna()
        a = d.index.get_level_values(0); c = d[(a >= 2017) & (a <= 2021)]
        k = (c.x * c.e).sum() / (c.x ** 2).sum(); sse = ((k * c.x - c.e) ** 2).sum()
        if mejor is None or sse < mejor[0]:
            v = d[(a >= 2022) & (a <= 2025)]
            mejor = (sse, qc, k, float((100 * (k * v.x / v.e - 1)).abs().median()), k * x)
    return mejor[1:]


# --- datos
q_amal = serie("data/raw/celec_sur", "dia_24811_*.json")
q_maz = serie("data/raw/celec_sur", "dia_30538_*.json")
em = pd.read_csv(R / "celec_energia_mensual.csv"); em = em[em.dias >= 28]
g = em[em.central.isin(["Mazar", "Paute", "Sopladora"])].groupby(["anio", "mes"])
E_paute = g.gwh.sum()[g.central.nunique() == 3]
q_ago = serie("data/raw/celec", "dia_140537_*.json")
E_ago = energia_mensual(serie("data/raw/celec", "ener_ago_*.json"))
q_coca = serie("data/raw/celec", "dia_100037_*.json")

# --- R2: razón San Francisco / Agoyán
ea = pd.read_csv(R / "cenace_energia_anual.csv").drop_duplicates(["anio", "central"])
ra = ea.pivot_table(index="anio", columns="central", values="gwh")[["Agoyán", "San Francisco"]].dropna()
ra["razon"] = ra["San Francisco"] / ra["Agoyán"]
RHO = float(ra.razon.median())
print("R2 — razón anual San Francisco/Agoyán (CENACE):", ra.razon.round(3).to_dict(), "→ ρ =", round(RHO, 3))

# --- gemelos
filas, sims = [], {}
for nom, q, E, base_qc in [("paute", q_amal, E_paute, 105), ("agoyan", q_ago, E_ago, 90)]:
    for var, f in [("qc-20", 0.8), ("base", 1.0), ("qc+20", 1.2)]:
        qc, k, err, sim = ajustar(q, E, [round(base_qc * f)])
        sims[(nom, var)] = sim; filas.append(dict(central=nom, variante=var, Qc=qc, k=k, error_val_pct=err))
qc, k, err, sim = ajustar(q_maz, E_paute, range(80, 301, 5))
sims[("paute", "natural")] = sim
filas.append(dict(central="paute", variante="natural (entrada a Mazar)", Qc=qc, k=k, error_val_pct=err))
gem = pd.DataFrame(filas); gem["pasa_puerta_10pct"] = gem.error_val_pct < 10
gem.to_csv(R / "f12_gemelos.csv", index=False, float_format="%.3f")
print("\nGemelos (validación 2022–2025):\n", gem.round(3).to_string(index=False))

nq = q_coca.groupby([q_coca.index.year, q_coca.index.month]).size()
coca = {v: (k_ * q_coca.clip(upper=c_) * 24 / 1000).groupby([q_coca.index.year, q_coca.index.month]).sum()[nq >= 28]
        for v, k_, c_ in [("obs", 4.5838, 145), ("dis", 1500 / 222, 222)]}
for v in coca:
    coca[v].index.names = ["anio", "mes"]


def rellenar(s):
    s = s.reindex(idx)
    return s.fillna(pd.Series(s.groupby(level="mes").transform("median").values, index=idx))


# --- perfiles MSR (piso)
def perfil_msr(archivo, hoja):
    x = pd.read_excel(BASE / f"data/raw/zenodo_revub/{archivo}", sheet_name=hoja, header=None).to_numpy(float)
    filas = []
    for c in range(x.shape[1]):
        anio = 2011 + c
        s = pd.Series(x[:, c], index=pd.date_range(f"{anio}-01-01", periods=8784, freq="h"))
        s = s[s.index.year == anio]
        filas += [(anio, m, v) for m, v in s.groupby(s.index.month).mean().items()]
    cf = pd.DataFrame(filas, columns=["anio", "mes", "cf"]).set_index(["anio", "mes"]).cf
    return rellenar(cf)


cf_s = perfil_msr("data_CF_solar.xlsx", "Ecuador solar"); cf_w = perfil_msr("data_CF_wind.xlsx", "Ecuador wind")
RECS = {"firme (CF 0,90)": pd.Series(0.9, index=idx), "eólico MSR (piso)": cf_w,
        "mezcla 50/50 MSR (piso)": 0.5 * cf_s + 0.5 * cf_w, "solar MSR (piso)": cf_s}

# --- energía mensual por componente (para figuras)
comp_df = pd.DataFrame({f"paute_{v}": rellenar(sims[("paute", v)]) for v in ["qc-20", "base", "qc+20", "natural"]})
for v in ["qc-20", "base", "qc+20"]:
    comp_df[f"agoyan_{v}"] = rellenar(sims[("agoyan", v)]); comp_df[f"sanfrancisco_{v}"] = RHO * comp_df[f"agoyan_{v}"]
for v in coca:
    comp_df[f"coca_{v}"] = rellenar(coca[v])
comp_df.to_csv(R / "f12_componentes_mensual.csv", float_format="%.3f")

# --- escenarios
ESC = [(p, a, c) for p, a in [("base", "base"), ("qc-20", "qc-20"), ("qc+20", "qc+20"), ("natural", "base")] for c in ["obs", "dis"]]
filas, defs = [], {}
for p, a, c in ESC:
    P = rellenar(sims[("paute", p)]); Ag = rellenar(sims[("agoyan", a)]); SF = RHO * Ag; C = rellenar(coca[c])
    tot = P + Ag + SF + C
    dfc = (tot.groupby(level="mes").transform("median") - tot).clip(lower=0)
    nombre = f"Paute {p} | Agoyán {a} | Coca {c}"; defs[nombre] = dfc
    for rec, cf in RECS.items():
        need = dfc / (cf * horas) * 1000
        d24 = dfc.loc[2024]
        cub = lambda mw: float(np.minimum(mw * cf.loc[2024] * horas.loc[2024] / 1000, d24).sum() / d24.sum())
        filas.append(dict(escenario=nombre, paute=p, agoyan=a, coca=c, recurso=rec,
                          MW_90=np.quantile(need, 0.9), MW_95=np.quantile(need, 0.95),
                          deficit_2024=d24.sum(), deficit_2023=dfc.loc[2023].sum(),
                          cubre_2024_1000MW=cub(1000), cubre_2024_2000MW=cub(2000)))
res = pd.DataFrame(filas); res.to_csv(R / "f12_resumen.csv", index=False, float_format="%.3f")
pd.DataFrame(defs).to_csv(R / "f12_deficit_mensual.csv", float_format="%.2f")

# --- rango final: escenarios cuyos gemelos pasan la puerta (Paute natural solo si pasa)
nat_pasa = bool(gem[(gem.central == "paute") & gem.variante.str.startswith("natural")].pasa_puerta_10pct.iloc[0])
usa = res if nat_pasa else res[res.paute != "natural"]
fin = usa.groupby("recurso").agg(MW_90_min=("MW_90", "min"), MW_90_max=("MW_90", "max"),
                                 MW_95_min=("MW_95", "min"), MW_95_max=("MW_95", "max"),
                                 cubre_1000_min=("cubre_2024_1000MW", "min"), cubre_1000_max=("cubre_2024_1000MW", "max"),
                                 cubre_2000_min=("cubre_2024_2000MW", "min"), cubre_2000_max=("cubre_2024_2000MW", "max"))
fin["deficit_2024_min"] = usa.deficit_2024.min(); fin["deficit_2024_max"] = usa.deficit_2024.max()
fin["deficit_2023_min"] = usa.deficit_2023.min(); fin["deficit_2023_max"] = usa.deficit_2023.max()
fin.to_csv(R / "f12_rango_final.csv", float_format="%.2f")
pd.set_option("display.width", 250)
print(f"\nPaute natural pasa la puerta: {nat_pasa}")
print("\nMW P90 por escenario:\n", res.pivot_table(index="escenario", columns="recurso", values="MW_90").round(0).to_string())
print("\nDéficit 2024 por escenario (GWh):", res.groupby("escenario").deficit_2024.first().round(0).to_dict())
print("\nRANGO FINAL:\n", fin.round(2).to_string())

# --- controles con el déficit corregido
# (a) energía observada (F10c) + San Francisco ≈ ρ·Agoyán observado (supuesto R2)
O = pd.read_csv(R / "f10c_deficit_observado.csv").set_index(["anio", "mes"])
tot_o = O.paute_obs + O.coca_obs_energia + (1 + RHO) * O.agoyan_obs_energia
def_o = (tot_o.groupby(level="mes").transform("median") - tot_o).clip(lower=0)
d24o = def_o.loc[2024].sum()
print(f"\n(a) déficit 2024 con energía observada + San Francisco: {d24o:.0f} GWh "
      f"({'dentro' if fin.deficit_2024_min.iloc[0] <= d24o <= fin.deficit_2024_max.iloc[0] else 'FUERA'} del rango)")
# (b) racionamiento oficial / déficit corregido
for y, of in [(2023, 130.0126), (2024, 1922.69)]:
    lo, hi = fin[f"deficit_{y}_min"].iloc[0], fin[f"deficit_{y}_max"].iloc[0]
    print(f"(b) {y}: racionamiento {of:.0f} GWh = {of / hi:.2f}–{of / lo:.2f} del déficit amazónico corregido")
# (c) compensación del Pacífico (Minas SF + Manduriacu, como F9c) frente al déficit corregido
em2 = pd.read_csv(R / "celec_energia_mensual.csv")
msf = em2[(em2.central == "Minas San Francisco") & (em2.dias >= 28)].set_index(["anio", "mes"]).gwh
man = energia_mensual(serie("data/raw/celec", "ener_man_*.json"))
X = pd.DataFrame({"msf": msf.reindex(idx), "man": man.reindex(idx)})
exc = sum((X[c] - X[c].groupby(level="mes").transform("median")).clip(lower=0) for c in X)
filas = []
for nombre, dfc in defs.items():
    if "natural" in nombre and not nat_pasa:
        continue
    ok = exc.notna() & (dfc > 0); y = ok & (idx.get_level_values(0) == 2024)
    filas.append(dict(escenario=nombre, fraccion=np.minimum(exc[ok], dfc[ok]).sum() / dfc[ok].sum(),
                      fraccion_2024=np.minimum(exc[y], dfc[y]).sum() / dfc[y].sum()))
comp = pd.DataFrame(filas); comp.to_csv(R / "f12_compensacion_pacifico.csv", index=False, float_format="%.3f")
print(f"(c) Pacífico cubre {comp.fraccion.min():.3f}–{comp.fraccion.max():.3f} del déficit; 2024: "
      f"{comp.fraccion_2024.min():.3f}–{comp.fraccion_2024.max():.3f}")
