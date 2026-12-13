"""F3-F5 — S1 (registros frente a NEC-15), S2 (forma espectral), S3 (residuos de GMPE), S5 (acero).
Criterios: pre-registro (diario 9.2) con la desviación documentada en 9.3 (control de sensores F1b).
Salidas en results/: f3_s1_nec.csv, f3_s2_forma.csv, f3_s3_residuos.csv, f3_s3_ranking.csv,
f3_s5_acero.csv, f3_resumen.json y figuras.
"""
import json, os, sys, warnings
import numpy as np
import pandas as pd
warnings.filterwarnings("ignore")
BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(BASE, "src"))
import nec
from openquake.hazardlib import valid
from openquake.hazardlib.contexts import simple_cmaker
from openquake.hazardlib.geo import Point, Mesh
from openquake.hazardlib.geo.surface.planar import PlanarSurface
from openquake.hazardlib.scalerel import WC1994
from openquake.hazardlib.scalerel.strasser2010 import StrasserInterface, StrasserIntraslab

RNG = np.random.default_rng(20261212)
PER = [0.05, 0.1, 0.2, 0.3, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0]
IMTS = ["PGA"] + [f"SA({T})" for T in PER]
COLS = ["pga_g"] + [f"sa_{T:g}" for T in PER]

GMPE = {
    "interfase": {"era_nec": ["YoungsEtAl1997SInter", "AtkinsonBoore2003SInter", "ZhaoEtAl2006SInter",
                              "McVerry2006SInter", "LinLee2008SInter"],
                  "moderna": ["AbrahamsonEtAl2015SInter", "MontalvaEtAl2017SInter",
                              '[ParkerEtAl2020SInter]\nregion="SA"\nsaturation_region="SA_N"', '[KuehnEtAl2020SInter]\nregion="SAM"',
                              '[AbrahamsonGulerce2020SInter]\nregion="SAM"', "ArtetaEtAl2021InterVs30"]},
    "intraplaca": {"era_nec": ["YoungsEtAl1997SSlab", "AtkinsonBoore2003SSlab", "ZhaoEtAl2006SSlab",
                               "McVerry2006SSlab", "LinLee2008SSlab"],
                   "moderna": ["AbrahamsonEtAl2015SSlab", "MontalvaEtAl2017SSlab",
                               '[ParkerEtAl2020SSlab]\nregion="SA"\nsaturation_region="SA_N"', '[KuehnEtAl2020SSlab]\nregion="SAM"',
                               '[AbrahamsonGulerce2020SSlab]\nregion="SAM"', "ArtetaEtAl2021SlabVs30"]},
    "cortical": {"era_nec": ["BooreAtkinson2008", "AkkarBommer2010"],
                 "moderna": ["BooreEtAl2014", "ChiouYoungs2014", "AbrahamsonEtAl2014", "ArtetaEtAl2023_Vs30"]},
}
GEOM = {"interfase": (StrasserInterface(), 20.0, 90.0, 2.0),
        "intraplaca": (StrasserIntraslab(), 45.0, -90.0, 1.5),
        "cortical": (WC1994(), 60.0, 0.0, 1.5)}


def tipo(prof, lon):
    if prof > 50: return "intraplaca"
    if lon < -79.2: return "interfase"
    return "cortical"


def corto(n):
    return n.split("\n")[0].strip("[]")


def _ctx(cm, sub, tp):
    msr, dip, rake, ar = GEOM[tp]
    ctx = cm.new_ctx(len(sub))
    for i, (_, r) in enumerate(sub.iterrows()):
        hyp = Point(r.lon_ev, r.lat_ev, r.prof_km)
        surf = PlanarSurface.from_hypocenter(hyp, msr, r.mag, ar, 20.0, dip, rake,
                                             ztor=max(0.0, r.prof_km - 30) if tp != "cortical" else 0.0)
        mesh = Mesh(np.array([r.lon_st]), np.array([r.lat_st]), np.array([0.0]))
        vals = dict(mag=r.mag, rake=rake, dip=dip, hypo_depth=r.prof_km, ztor=surf.get_top_edge_depth(),
                    width=surf.get_width(), rrup=surf.get_min_distance(mesh)[0],
                    rjb=surf.get_joyner_boore_distance(mesh)[0], rx=surf.get_rx_distance(mesh)[0],
                    ry0=surf.get_ry0_distance(mesh)[0], rhypo=r.rhypo_km, rvolc=0.0, vs30=r.vs30,
                    vs30measured=False, z1pt0=-999.0, z2pt5=-999.0, backarc=bool(r.backarc))
        for kname, val in vals.items():
            if kname in ctx.dtype.names:
                ctx[kname][i] = val
    return ctx


def predecir(df):
    """dict gsim -> {tipo: (indices, mu[n, nimt], sig, tau, phi)} en ln(g); NaN donde la GMPE no
    define el periodo (no se extrapola)."""
    out = {}
    for tp, sub in df.groupby("tipo"):
        n = len(sub)
        for nm in GMPE[tp]["era_nec"] + GMPE[tp]["moderna"]:
            g = valid.gsim(nm)
            arr = np.full((4, n, len(IMTS)), np.nan)
            ctx = None
            for j, imt in enumerate(IMTS):
                try:
                    cm = simple_cmaker([g], [imt])
                    if ctx is None:
                        ctx = _ctx(cm, sub, tp)
                    m_, s_, t_, p_ = cm.get_mean_stds([ctx])
                    arr[:, :, j] = np.stack([m_[0, 0], s_[0, 0], t_[0, 0], p_[0, 0]])
                except Exception:
                    pass
            out.setdefault(corto(nm), {})[tp] = (sub.index.values, arr[0], arr[1], arr[2], arr[3])
    return out


def efectos_aleatorios(res, ev, tau, phi):
    """deltaB por evento (Abrahamson y Youngs 1992, con tau/phi del modelo); devuelve dB por fila y dW."""
    dB = np.zeros_like(res)
    for e in np.unique(ev):
        m = ev == e; nn = m.sum()
        dB[m] = tau[m] ** 2 * res[m].sum() / (nn * tau[m] ** 2 + phi[m] ** 2)
    return dB, res - dB


def llh(res, sig):
    from scipy.stats import norm
    return float(-np.mean(np.log2(norm.pdf(res, 0, sig))))


def main():
    R = os.path.join(BASE, "results")
    d = pd.read_csv(os.path.join(R, "f1_im.csv"))
    q = pd.read_csv(os.path.join(R, "f1b_control.csv"))[["evento", "estacion", "verificable"]]
    vs = pd.read_csv(os.path.join(BASE, "data/catalog/vs30_pendiente.csv"))[["estacion", "vs30"]]
    d = d.merge(q, on=["evento", "estacion"]).merge(vs, on="estacion")
    d["tipo"] = [tipo(p, lo) for p, lo in zip(d.prof_km, d.lon_ev)]
    d["backarc"] = (d.lon_st > -78.7) & (d.lat_st > -2.5)
    d = d.reset_index(drop=True)
    resumen = {"registros": int(len(d)), "eventos": int(d.evento.nunique()),
               "verificables": int(d.verificable.sum()),
               "verificables_por_estacion": d[d.verificable].groupby("estacion").size().to_dict(),
               "tipos_verificables": d[d.verificable].groupby("tipo").size().to_dict()}

    # ---------------- S3: residuos (solo registros verificables) ----------------
    v = d[d.verificable].copy()
    pred = predecir(v)
    filas, rank = [], []
    for g, por_tipo in pred.items():
        for tp, (idx, mu, sig, tau, phi) in por_tipo.items():
            sub = v.loc[idx]
            for j, (imt, col) in enumerate(zip(IMTS, COLS)):
                obs = pd.to_numeric(sub[col], errors="coerce").values
                ok = np.isfinite(obs) & (obs > 0) & np.isfinite(mu[:, j])
                if ok.sum() < 3: continue
                res = np.log(obs[ok]) - mu[ok, j]
                ev = sub.evento.values[ok]
                dB, dW = efectos_aleatorios(res, ev, tau[ok, j], phi[ok, j])
                eventos = np.unique(ev)
                medias = []
                for _ in range(2000):
                    mues = RNG.choice(eventos, eventos.size)
                    rr = np.concatenate([res[ev == e] for e in mues]); medias.append(rr.mean())
                medias = np.array(medias)
                p = 2 * min((medias <= 0).mean(), (medias >= 0).mean())
                filas.append(dict(gmpe=g, tipo=tp, imt=imt, n=int(ok.sum()), n_ev=int(eventos.size),
                                  sesgo=float(res.mean()), ic95_inf=float(np.percentile(medias, 2.5)),
                                  ic95_sup=float(np.percentile(medias, 97.5)), p_boot=float(max(p, 1 / 2000)),
                                  media_dB=float(np.mean([dB[ev == e][0] for e in eventos])),
                                  sd_dW=float(dW.std(ddof=1)), phi_modelo=float(np.mean(phi[ok, j])),
                                  tau_modelo=float(np.mean(tau[ok, j])), llh=llh(res, sig[ok, j]),
                                  grupo="era_nec" if any(corto(x) == g for x in GMPE[tp]["era_nec"]) else "moderna"))
    s3 = pd.DataFrame(filas)
    # Holm por GMPE y tipo sobre las 11 IMT
    s3["sesgo_significativo_holm"] = False
    for (g, tp), sub in s3.groupby(["gmpe", "tipo"]):
        orden = sub.sort_values("p_boot")
        m = len(orden)
        for k, (i, r) in enumerate(orden.iterrows()):
            if r.p_boot <= 0.05 / (m - k):
                s3.loc[i, "sesgo_significativo_holm"] = True
            else:
                break
    s3.to_csv(os.path.join(R, "f3_s3_residuos.csv"), index=False)
    rk = (s3.groupby(["tipo", "gmpe", "grupo"])
            .agg(llh_medio=("llh", "mean"), sesgo_medio=("sesgo", "mean"), n=("n", "max"), n_ev=("n_ev", "max"),
                 imt_con_sesgo=("sesgo_significativo_holm", "sum"))
            .reset_index().sort_values(["tipo", "llh_medio"]))
    rk.to_csv(os.path.join(R, "f3_s3_ranking.csv"), index=False)

    # ---------------- S1: frente a NEC-15 (estaciones en Ecuador) ----------------
    filas = []
    modernas_por_tipo = {tp: [corto(x) for x in GMPE[tp]["moderna"]] for tp in GMPE}
    for i, r in d.iterrows():
        if r.estacion not in nec.ESTACIONES_NEC: continue
        meta = nec.ESTACIONES_NEC[r.estacion]
        for suelo_lbl, suelo in (("pendiente", nec.clase_suelo(r.vs30)), ("C", "C"), ("D", "D")):
            for T, col in zip(PER, COLS[1:]):
                obs = pd.to_numeric(pd.Series([r[col]]), errors="coerce").iloc[0]
                if not np.isfinite(obs): continue
                sa_d = float(nec.espectro_nec15(T, meta["Z"], suelo, meta["region"]))
                fila = dict(evento=r.evento, fecha=r.fecha, mag=r.mag, tipo=r.tipo, estacion=r.estacion,
                            verificable=bool(r.verificable), repi_km=r.repi_km, suelo=suelo_lbl, clase=suelo,
                            T=T, sa_obs=obs, sa_nec=sa_d, R=obs / sa_d)
                filas.append(fila)
    s1 = pd.DataFrame(filas)
    # epsilon respecto del ensamble moderno (solo verificables)
    eps = {}
    for g in set(sum(modernas_por_tipo.values(), [])):
        if g not in pred: continue
        for tp, (idx, mu, sig, tau, phi) in pred[g].items():
            for k, ii in enumerate(idx):
                for j, T in enumerate(PER):
                    eps.setdefault((ii, T), []).append((mu[k, j + 1], sig[k, j + 1]))
    s1["eps_ens"] = np.nan
    key = {(r.evento, r.estacion): i for i, r in d.iterrows()}
    for ii, row in s1.iterrows():
        k = (key[(row.evento, row.estacion)], row["T"])
        if k in eps and row.sa_obs > 0:
            mus = np.array(eps[k]); s1.loc[ii, "eps_ens"] = (np.log(row.sa_obs) - mus[:, 0].mean()) / mus[:, 1].mean()
    s1.to_csv(os.path.join(R, "f3_s1_nec.csv"), index=False)
    s1v = s1[s1.verificable]
    resumen["S1"] = {
        lbl: {"n_pares": int(len(g_)), "max_R": float(g_.R.max()) if len(g_) else None,
              "frac_R_mayor_1": float((g_.R > 1).mean()) if len(g_) else None,
              "max_R_registro": (g_.loc[g_.R.idxmax(), ["fecha", "estacion", "T", "sa_obs", "sa_nec"]].astype(str).to_dict() if len(g_) else None)}
        for lbl, g_ in s1v.groupby("suelo")}
    resumen["S1_todos_no_verificables_max_R"] = float(s1[(~s1.verificable) & (s1.suelo == "pendiente")].R.max())
    resumen["S1_eps_mediana_verificables"] = float(s1v[s1v.suelo == "pendiente"].eps_ens.median())

    # ---------------- S2: forma espectral rho = Sa(0.1)/PGA ----------------
    filas = []
    for i, r in d.iterrows():
        if r.estacion not in nec.ESTACIONES_NEC: continue
        rho = pd.to_numeric(pd.Series([r["forma_0.1"]]), errors="coerce").iloc[0]
        if not np.isfinite(rho): continue
        filas.append(dict(evento=r.evento, estacion=r.estacion, region=nec.ESTACIONES_NEC[r.estacion]["region"],
                          tipo=r.tipo, mag=r.mag, repi_km=r.repi_km, rho_obs=rho,
                          eta_nec=nec.ETA[nec.ESTACIONES_NEC[r.estacion]["region"]]))
    s2 = pd.DataFrame(filas)
    s2.to_csv(os.path.join(R, "f3_s2_forma.csv"), index=False)
    out2 = {}
    for reg, g_ in s2.groupby("region"):
        ev = g_.evento.unique(); med = []
        for _ in range(2000):
            mm = RNG.choice(ev, ev.size); med.append(np.median(np.concatenate([g_[g_.evento == e].rho_obs.values for e in mm])))
        out2[reg] = dict(n=int(len(g_)), n_ev=int(ev.size), estaciones=sorted(g_.estacion.unique()),
                         mediana_rho=float(g_.rho_obs.median()), ic95=[float(np.percentile(med, 2.5)), float(np.percentile(med, 97.5))],
                         eta_nec=float(g_.eta_nec.iloc[0]))
    resumen["S2"] = out2
    # rho que predicen las GMPE modernas para los registros verificables
    rp = []
    for g in set(sum(modernas_por_tipo.values(), [])):
        if g not in pred: continue
        for tp, (idx, mu, sig, tau, phi) in pred[g].items():
            rp.extend(np.exp(mu[:, 2] - mu[:, 0]))
    resumen["S2_rho_predicho_modernas_mediana"] = float(np.nanmedian(rp))

    # ---------------- S5: acero ----------------
    ta_min = nec.periodo_aprox(3, "acero_arriostrado"); ta_max = nec.periodo_aprox(30, "acero_sin_arriostrar")
    banda = s1v[(s1v.suelo == "pendiente") & (s1v["T"] >= ta_min) & (s1v["T"] <= ta_max)]
    s5 = []
    for (R_lbl, Rv) in nec.R_ACERO.items():
        dem = banda.sa_obs / (banda.sa_nec / Rv)
        s5.append(dict(sistema=R_lbl, R=Rv, Ta_banda=[round(ta_min, 3), round(ta_max, 3)],
                       demanda_max=float(dem.max()), frac_supera_elastico=float((dem > Rv).mean()),
                       frac_requiere_ductilidad=float((dem > 1).mean()), n=int(len(dem))))
    pd.DataFrame(s5).to_csv(os.path.join(R, "f3_s5_acero.csv"), index=False)
    resumen["S5"] = s5
    resumen["S3_mejor_por_tipo"] = {tp: g_.iloc[0][["gmpe", "llh_medio", "sesgo_medio", "imt_con_sesgo"]].astype(str).to_dict()
                                    for tp, g_ in rk.groupby("tipo")}
    json.dump(resumen, open(os.path.join(R, "f3_resumen.json"), "w"), indent=1, ensure_ascii=False, default=str)
    print(json.dumps(resumen, indent=1, ensure_ascii=False, default=str))
    print(rk.to_string())


if __name__ == "__main__":
    main()
