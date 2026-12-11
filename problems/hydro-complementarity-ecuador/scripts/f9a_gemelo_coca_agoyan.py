"""F9a (pre-registrado, diario sesión 3): gemelo diario de Coca Codo Sinclair y Agoyán.
E_mes = k · Σ_días min(Q, Qc)·24, Qc por grilla, k por mínimos cuadrados con 2017–2021;
validación 2022–2025; puerta: error mensual mediano de validación < 10 %.
Sensibilidad (declarada antes): error excluyendo meses con paradas no hidrológicas
(energía < 50 % del modelo y caudal del mes ≥ mediana de ese mes calendario).
F9a-2 (revisión declarada en el diario tras ver los datos; argumento "v2"): antes de ajustar se
excluyen (solo en Coca Codo) los meses con potencia media < 400 MW y caudal medio ≥ 200 m³/s (paradas no hidrológicas).
Salidas (sufijo _v2 en la revisión): results/f9a_validacion.csv, results/f9a_gemelos_mensual.csv (gwh_gemelo por central y mes)
"""
import json, sys
from pathlib import Path
import numpy as np, pandas as pd

BASE = Path(__file__).resolve().parents[1]
R = BASE / "results"; RAW = BASE / "data/raw/celec"
V2 = len(sys.argv) > 1 and sys.argv[1] == "v2"; SUF = "_v2" if V2 else ""


def serie(patron):
    f = []
    for p in sorted(RAW.glob(patron)):
        for it in json.loads(p.read_text()).get("items", []):
            if it.get("valueedit") is not None:
                f.append(((pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).tz_localize(None).normalize(),
                          float(it["valueedit"])))
    return pd.DataFrame(f, columns=["fecha", "v"]).drop_duplicates("fecha").set_index("fecha").v.sort_index()


CEN = {"Coca Codo Sinclair": (100037, "ccs", range(100, 401, 5)), "Agoyán": (140537, "ago", range(40, 251, 5))}
val, sim = [], []
for nom, (mrid, cod, grilla) in CEN.items():
    q = serie(f"dia_{mrid}_*.json").clip(lower=0)
    e = serie(f"ener_{cod}_*.json")
    E = e.groupby([e.index.year, e.index.month]).agg(["sum", "size"])
    E.index.names = ["anio", "mes"]; E = E[E["size"] >= 28]["sum"].rename("gwh") / 1000
    if V2 and cod == "ccs":
        qmm = q.groupby([q.index.year, q.index.month]).mean().reindex(E.index)
        mw = E * 1000 / (24 * pd.Series([pd.Period(f"{a}-{m:02d}").days_in_month for a, m in E.index], index=E.index))
        fuera = (mw < 400) & (qmm >= 200)
        print(f"{nom}: meses excluidos (F9a-2):", [f"{a}-{m:02d}" for a, m in E.index[fuera.values]])
        E = E[~fuera.values]
    dq = q.groupby([q.index.year, q.index.month]).size()
    ok = dq[dq >= 28].index
    mejor = None
    for qc in grilla:
        x = (q.clip(upper=qc) * 24 / 1000).groupby([q.index.year, q.index.month]).sum().reindex(ok).rename("x")
        dd = pd.concat([x, E], axis=1).dropna()
        a = dd.index.get_level_values(0)
        c = dd[(a >= 2017) & (a <= 2021)]
        k = (c.x * c.gwh).sum() / (c.x ** 2).sum()
        sse = ((k * c.x - c.gwh) ** 2).sum()
        if mejor is None or sse < mejor[0]:
            mejor = (sse, qc, k)
    _, QC, K = mejor
    x = (q.clip(upper=QC) * 24 / 1000).groupby([q.index.year, q.index.month]).sum().reindex(ok)
    qm = q.groupby([q.index.year, q.index.month]).mean().reindex(ok)
    dd = pd.concat([x.rename("x"), qm.rename("q_medio"), E], axis=1).dropna()
    dd.index.names = ["anio", "mes"]
    dd["gwh_modelo"] = K * dd.x
    a = dd.index.get_level_values(0)
    dd["uso"] = np.where((a >= 2017) & (a <= 2021), "cal", np.where((a >= 2022) & (a <= 2025), "val", "fuera"))
    dd["error_pct"] = 100 * (dd.gwh_modelo / dd.gwh - 1)
    medq = dd.groupby(level="mes").q_medio.transform("median")
    dd["parada_no_hidro"] = (dd.gwh < 0.5 * dd.gwh_modelo) & (dd.q_medio >= medq)
    dd["central"] = nom
    val.append(dd.reset_index())
    print(f"\n{nom}: Qc efectivo = {QC} m³/s, k = {K:.4f} GWh por 1000 m³/s·h")
    for u in ["cal", "val"]:
        g = dd[dd.uso == u]
        an = g.groupby(level=0)[["gwh", "gwh_modelo"]].sum(); n = g.groupby(level=0).size()
        ea = {y: round(100 * (r.gwh_modelo / r.gwh - 1), 1) for y, r in an.iterrows() if n[y] == 12}
        g2 = g[~g.parada_no_hidro]
        print(f"  {u}: meses={len(g)} error mensual mediano={g.error_pct.abs().median():.1f} % "
              f"(sin paradas no hidrológicas: {g2.error_pct.abs().median():.1f} %, {len(g) - len(g2)} meses excluidos)  anual={ea}")
    g = dd[dd.uso == "val"]
    print(f"  PUERTA (<10 %): {'PASA' if g.error_pct.abs().median() < 10 else 'NO PASA'}")
    # simulación con caudal de todos los meses completos
    s = (K * x).rename("gwh_gemelo").to_frame(); s.index.names = ["anio", "mes"]; s["central"] = nom
    sim.append(s.reset_index())
pd.concat(val).to_csv(R / f"f9a_validacion{SUF}.csv", index=False, float_format="%.3f")
pd.concat(sim).to_csv(R / f"f9a_gemelos_mensual{SUF}.csv", index=False, float_format="%.3f")
