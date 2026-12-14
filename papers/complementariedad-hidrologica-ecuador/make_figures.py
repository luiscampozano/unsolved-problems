"""Figuras del paper (ES y EN) a partir de los resultados del repositorio.
Uso: python make_figures.py  (desde esta carpeta). Lee ../../problems/hydro-complementarity-ecuador/.
"""
import json
from pathlib import Path
import numpy as np, pandas as pd
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.dates as mdates

AQUI = Path(__file__).resolve().parent
P = AQUI.parents[1] / "problems/hydro-complementarity-ecuador"
R = P / "results"
plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False,
                     "axes.grid": True, "grid.color": "#e3e3e3", "grid.linewidth": 0.6, "axes.axisbelow": True,
                     "font.family": "DejaVu Sans"})
C = {"Mazar": "#1f5f8b", "Coca": "#e08a1e", "Minas": "#2e8b57", "Manduriacu": "#8c6bb1",
     "Agoyán": "#7a9e7e", "SF": "#b7cfa0", "gris": "#9a9a9a"}
RAC = [("2024-04-16", "2024-04-30"), ("2024-09-22", "2024-12-19"), ("2023-10-27", "2023-12-15")]
T = {
    "es": dict(f1t="Anomalías diarias de caudal (media móvil de 30 días)", f1y="log(Q) − log(normal del día)",
               rac="racionamientos", mz="Mazar (Amazonía, Paute)", cc="Coca Codo (Amazonía)",
               ms="Minas San Francisco (Pacífico sur)", md="Manduriacu (Pacífico norte)",
               f2x="P(sequía en B | sequía en A)", ind="independencia (0,20)",
               f3y="GWh por mes", f3t="Déficit mensual frente a un mes normal (mediana 2017–2025)",
               pa="Complejo Paute", co="Coca Codo (supuesto «obs»)", ag="Agoyán", sf="San Francisco",
               f4x="MW para cubrir el déficit en ≥ 90 % (barra oscura) y ≥ 95 % de los meses (clara)",
               rec={"firme (CF 0,90)": "Firme (térmica u otra)", "eólico MSR (piso)": "Eólica, mejor sitio (piso)",
                    "mezcla 50/50 MSR (piso)": "Mitad solar, mitad eólica (piso)", "solar MSR (piso)": "Solar, mejor sitio (piso)"},
               pares=[("Mazar – Minas SF (diario)", "sur"), ("Coca – Agoyán (diario)", "am"), ("Coca – Mazar (diario)", "am"),
                      ("Paute – Jubones (INAMHI)", "sur"), ("Paute – Daule-Peripa (CENACE)", "norte"),
                      ("Mazar – Manduriacu (diario)", "norte"), ("Coca – Manduriacu (diario)", "norte"),
                      ("Paute – Quevedo (INAMHI)", "norte")],
               leg=dict(am="Amazonía – Amazonía", sur="Amazonía – Pacífico sur", norte="Amazonía – Pacífico norte")),
    "en": dict(f1t="Daily streamflow anomalies (30-day moving average)", f1y="log(Q) − log(day-of-year normal)",
               rac="rationing", mz="Mazar (Amazon, Paute)", cc="Coca Codo (Amazon)",
               ms="Minas San Francisco (southern Pacific)", md="Manduriacu (northern Pacific)",
               f2x="P(drought in B | drought in A)", ind="independence (0.20)",
               f3y="GWh per month", f3t="Monthly deficit against a normal month (2017–2025 median)",
               pa="Paute complex", co="Coca Codo (“obs” assumption)", ag="Agoyán", sf="San Francisco",
               f4x="MW to cover the deficit in ≥ 90 % (dark bar) and ≥ 95 % of months (light)",
               rec={"firme (CF 0,90)": "Firm (thermal or other)", "eólico MSR (piso)": "Wind, best site (floor)",
                    "mezcla 50/50 MSR (piso)": "Half solar, half wind (floor)", "solar MSR (piso)": "Solar, best site (floor)"},
               pares=[("Mazar – Minas SF (daily)", "sur"), ("Coca – Agoyán (daily)", "am"), ("Coca – Mazar (daily)", "am"),
                      ("Paute – Jubones (INAMHI)", "sur"), ("Paute – Daule-Peripa (CENACE)", "norte"),
                      ("Mazar – Manduriacu (daily)", "norte"), ("Coca – Manduriacu (daily)", "norte"),
                      ("Paute – Quevedo (INAMHI)", "norte")],
               leg=dict(am="Amazon – Amazon", sur="Amazon – southern Pacific", norte="Amazon – northern Pacific")),
}


def serie_json(carpeta, patron):
    f = []
    for p in sorted((P / carpeta).glob(patron)):
        for it in json.loads(p.read_text()).get("items", []):
            if it.get("valueedit") is not None:
                f.append(((pd.Timestamp(it["loctimestamp"]) - pd.Timedelta(hours=5)).tz_localize(None).normalize(), float(it["valueedit"])))
    return pd.DataFrame(f, columns=["fecha", "v"]).drop_duplicates("fecha").set_index("fecha").v.sort_index()


def anomalia(s):
    s = s[s > 0]; doy = s.index.day_of_year
    clim = pd.Series([s[(abs(doy - k) <= 15) | (abs(doy - k) >= 351)].median() for k in range(1, 367)], index=range(1, 367))
    return pd.Series(np.log(s.values) - np.log(clim.reindex(doy).values), index=s.index)


d = pd.read_csv(R / "celec_coca_ago_man_diario.csv", parse_dates=["fecha"]).set_index("fecha")
d["q_minas"] = serie_json("data/raw/celec_sur", "dia_650538_*.json")
an = {k: anomalia(d[c].dropna()).rolling(30, center=True, min_periods=20).mean()
      for k, c in [("Mazar", "q_mazar"), ("Coca", "q_coca"), ("Minas", "q_minas"), ("Manduriacu", "q_manduriacu")]}

# pares para la figura 2
f6f = pd.read_csv(R / "f6f_pares.csv").set_index("par"); f6d = pd.read_csv(R / "f6d_mazar_minas.csv").iloc[0]
f7c = pd.read_csv(R / "f7c_pares.csv"); f4a = pd.read_csv(R / "f4a_pares.csv")
def fila7(a, b):
    x = f7c[(f7c.amazonia == a) & (f7c.pacifico.str.startswith(b))].iloc[0]; return x.p_P_dado_A, x.p_P_dado_A_ic05, x.p_P_dado_A_ic95
def fila4(a, b):
    x = f4a[(f4a.amazonia == a) & (f4a.pacifico == b)].iloc[0]; return x.p_P_dado_A, x.p_P_dado_A_ic05, x.p_P_dado_A_ic95
def fila6(par):
    x = f6f.loc[par]; return x.p, x.p_lo, x.p_hi
VAL = [(f6d.p, f6d.p_ic05, f6d.p_ic95), fila6("q_coca–q_agoyan"), fila6("q_coca–q_mazar"),
       fila7("Paute en Paute", "Jubones"), fila4("Paute natural", "Daule-Peripa"),
       fila6("q_mazar–q_manduriacu"), fila6("q_coca–q_manduriacu"), fila7("Paute en Paute", "Quevedo")]
COLP = {"am": "#1f5f8b", "sur": "#2e8b57", "norte": "#8c6bb1"}

comp = pd.read_csv(R / "f12_componentes_mensual.csv").set_index(["anio", "mes"])
def deficit(s):
    return (s.groupby(level="mes").transform("median") - s).clip(lower=0)
dpa, dco, dag, dsf = (deficit(comp[c]) for c in ["paute_base", "coca_obs", "agoyan_base", "sanfrancisco_base"])
fechas = pd.to_datetime([f"{a}-{m:02d}-15" for a, m in comp.index])
rango = pd.read_csv(R / "f12_rango_final.csv").set_index("recurso")

for L, t in T.items():
    # Figura 1
    fig, ax = plt.subplots(figsize=(7.2, 3.7))
    for a, b in RAC:
        ax.axvspan(pd.Timestamp(a), pd.Timestamp(b), color="#f2d7d5", lw=0, zorder=0)
    for k, lab in [("Mazar", t["mz"]), ("Coca", t["cc"]), ("Minas", t["ms"]), ("Manduriacu", t["md"])]:
        s = an[k]["2023-01-01":"2025-06-30"]
        ax.plot(s.index, s.values, color=C[k], lw=1.6 if k != "Manduriacu" else 1.2,
                ls="-" if k != "Manduriacu" else "--", label=lab)
    ax.axhline(0, color="#555", lw=0.7)
    ax.set_ylabel(t["f1y"]); ax.set_title(t["f1t"], fontsize=9.5, loc="left")
    ax.xaxis.set_major_locator(mdates.MonthLocator(bymonth=[1, 7])); ax.xaxis.set_major_formatter(mdates.DateFormatter("%Y-%m"))
    h, l = ax.get_legend_handles_labels()
    h.append(plt.Rectangle((0, 0), 1, 1, color="#f2d7d5")); l.append(t["rac"])
    ax.legend(h, l, fontsize=7.5, frameon=False, ncol=3, loc="upper center", bbox_to_anchor=(0.5, -0.12))
    fig.tight_layout(); fig.savefig(AQUI / f"fig1_{L}.pdf"); plt.close(fig)

    # Figura 2
    fig, ax = plt.subplots(figsize=(7.2, 3.2))
    for i, ((lab, g), (p, lo, hi)) in enumerate(zip(t["pares"], VAL)):
        y = len(VAL) - 1 - i
        ax.plot([lo, hi], [y, y], color=COLP[g], lw=2.2, solid_capstyle="round")
        ax.plot(p, y, "o", color=COLP[g], ms=6, mec="white", mew=1.2)
    ax.axvline(0.2, color="#555", lw=0.9, ls=":")
    ax.text(0.205, len(VAL) - 0.45, t["ind"], fontsize=7.5, color="#444")
    ax.set_yticks(range(len(VAL))); ax.set_yticklabels([x[0] for x in t["pares"]][::-1], fontsize=8)
    ax.set_xlim(0, 1); ax.set_xlabel(t["f2x"]); ax.grid(axis="y", visible=False)
    for g in ["am", "sur", "norte"]:
        ax.plot([], [], color=COLP[g], lw=2.2, label=t["leg"][g])
    ax.legend(fontsize=7.5, frameon=False, loc="lower right")
    fig.tight_layout(); fig.savefig(AQUI / f"fig2_{L}.pdf"); plt.close(fig)

    # Figura 3
    fig, ax = plt.subplots(figsize=(7.2, 3.2))
    w = 25
    ax.bar(fechas, dpa, width=w, color=C["Mazar"], label=t["pa"])
    ax.bar(fechas, dco, width=w, bottom=dpa, color=C["Coca"], label=t["co"])
    ax.bar(fechas, dag, width=w, bottom=dpa + dco, color=C["Agoyán"], label=t["ag"])
    ax.bar(fechas, dsf, width=w, bottom=dpa + dco + dag, color=C["SF"], label=t["sf"])
    for a, b in RAC:
        ax.axvspan(pd.Timestamp(a), pd.Timestamp(b), color="#f2d7d5", lw=0, zorder=0)
    ax.set_ylabel(t["f3y"]); ax.set_title(t["f3t"], fontsize=9.5, loc="left")
    h, l = ax.get_legend_handles_labels(); h.append(plt.Rectangle((0, 0), 1, 1, color="#f2d7d5")); l.append(t["rac"])
    ax.legend(h, l, fontsize=7.5, frameon=False, loc="upper left")
    fig.tight_layout(); fig.savefig(AQUI / f"fig3_{L}.pdf"); plt.close(fig)

    # Figura 4
    fig, ax = plt.subplots(figsize=(7.2, 2.6))
    orden = ["firme (CF 0,90)", "eólico MSR (piso)", "mezcla 50/50 MSR (piso)", "solar MSR (piso)"]
    for i, r in enumerate(orden):
        y = len(orden) - 1 - i; x = rango.loc[r]
        ax.barh(y, x.MW_95_max - x.MW_95_min, left=x.MW_95_min, height=0.32, color="#c9d7e6")
        ax.barh(y + 0.0, x.MW_90_max - x.MW_90_min, left=x.MW_90_min, height=0.55, color="#1f5f8b")
        ax.text(x.MW_95_max + 30, y + 0.05, f"{x.MW_90_min:.0f}–{x.MW_90_max:.0f}", va="center", fontsize=8)
    ax.set_yticks(range(len(orden))); ax.set_yticklabels([t["rec"][r] for r in orden][::-1], fontsize=8)
    ax.set_xlabel(t["f4x"], fontsize=8); ax.grid(axis="y", visible=False); ax.set_xlim(0, 2800)
    fig.tight_layout(); fig.savefig(AQUI / f"fig4_{L}.pdf"); plt.close(fig)
print("ok")
