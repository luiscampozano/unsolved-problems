#!/usr/bin/env python3
"""
05_diagnose_and_plot.py
1) Evalúa DCL2_BOTTLE = FCL2_FIN - FCL2_SDS > 0 bajo LOUO.
2) Resume sesgo persistente por planta.
3) Genera 3 figuras reproducibles leyendo todas las métricas directamente de los JSON.
"""
import json
from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd
from sklearn.linear_model import Ridge
from sklearn.metrics import mean_absolute_error, mean_squared_error, r2_score

PRED_CSV = Path("results/04_predictions_louo.csv")
KINETIC_JSON = Path("results/04_kinetic_model.json")
OUT_JSON = Path("results/05_diagnostics.json")
FIG_DIR = Path("results/figures")
FIG_DIR.mkdir(parents=True, exist_ok=True)


def metrics(y_true: np.ndarray, y_pred: np.ndarray) -> dict:
    return {
        "n": int(len(y_true)),
        "r2": float(r2_score(y_true, y_pred)),
        "rmse_ug_l": float(np.sqrt(mean_squared_error(y_true, y_pred))),
        "mae_ug_l": float(mean_absolute_error(y_true, y_pred)),
    }


def main() -> None:
    sub = pd.read_csv(PRED_CSV, low_memory=False)
    kres = json.loads(KINETIC_JSON.read_text())

    b = sub[sub["FCL2_FIN"].notna() & sub["FCL2_SDS"].notna()].copy()
    b["DCL2_BOTTLE"] = b["FCL2_FIN"] - b["FCL2_SDS"]
    b = b[b["DCL2_BOTTLE"] > 0.02].reset_index(drop=True)

    def run_louo_ridge(df_in: pd.DataFrame, cols_fn) -> np.ndarray:
        pred = np.zeros(len(df_in))
        for pws in df_in["ICRPWSID"].unique():
            m = (df_in["ICRPWSID"] == pws).to_numpy()
            tr, te = df_in.loc[~m], df_in.loc[m]
            y_tr = np.log(tr["TTHM_SDS"].to_numpy())
            reg = Ridge(alpha=1.0).fit(cols_fn(tr), y_tr)
            smear = float(np.mean(np.exp(y_tr - reg.predict(cols_fn(tr)))))
            pred[m] = np.exp(reg.predict(cols_fn(te))) * smear
        return pred

    p_amy_b = run_louo_ridge(b, lambda d: np.column_stack([
        np.log(d["TOC_FIN"]), np.log(d["UV254_FIN"]), np.log(d["CL2_DOSE_PLANT"]),
        np.log(d["DSCNT_TM"]), np.log(d["TEMP_SDS"]), np.log(d["PH_SDS"]), np.log(d["BR_EFF"] + 0.01)
    ]))
    p_bot_b = run_louo_ridge(b, lambda d: np.column_stack([
        np.log(d["DCL2_BOTTLE"]), np.log(d["SUVA_FIN"]), np.log(d["TOC_FIN"]),
        np.log(d["DSCNT_TM"]), d["INV_TEMP_K"], d["PH_SDS"] - 7.0, np.log(d["BR_EFF"] + 0.01)
    ]))

    g3 = sub.groupby("ICRPWSID").filter(lambda g: len(g) >= 3).copy()
    util_bias = g3.groupby("ICRPWSID").agg(
        mean_resid=("RESID_HGBR", "mean"), msrc=("MSRC_CAT", "first"),
        epareg=("EPAREG", "first"), n=("TTHM_SDS", "count"),
        mean_suva=("SUVA_FIN", "mean"), mean_br=("BR_EFF", "mean"), mean_tthm=("TTHM_SDS", "mean"),
    ).reset_index()

    diag = {
        "bottle_dcl2_positive_subset": {
            "n": int(len(b)), "n_utilities": int(b["ICRPWSID"].nunique()),
            "amy_louo": metrics(b["TTHM_SDS"].to_numpy(), p_amy_b),
            "kinetic_bottle_dcl2_louo": metrics(b["TTHM_SDS"].to_numpy(), p_bot_b),
        },
        "utility_mean_residual_summary": {
            "n_utilities_ge3": int(len(util_bias)),
            "p10_bias_ug_l": float(util_bias["mean_resid"].quantile(0.10)),
            "p90_bias_ug_l": float(util_bias["mean_resid"].quantile(0.90)),
            "min_bias_ug_l": float(util_bias["mean_resid"].min()),
            "max_bias_ug_l": float(util_bias["mean_resid"].max()),
        },
    }
    OUT_JSON.write_text(json.dumps(diag, indent=2))

    lc = kres["louo_comparison"]
    sg = kres["sw_to_gw_comparison"]
    icc = kres["between_utility_heterogeneity_anova"]["icc_anova"]
    icc_lo = kres["between_utility_heterogeneity_anova"]["icc_ci95_low"]
    icc_hi = kres["between_utility_heterogeneity_anova"]["icc_ci95_high"]

    plt.rcParams.update({"font.size": 10, "axes.spines.top": False, "axes.spines.right": False})
    fig, axes = plt.subplots(1, 2, figsize=(11, 4.8), sharex=True, sharey=True)
    for ax, col, title, m_dict in [
        (axes[0], "PRED_AMY", "Amy log-lineal (LOUO)", lc["amy_loglinear"]),
        (axes[1], "PRED_HGBR", "Gradient Boosting 17 vars (LOUO)", lc["hgbr_all_features"]),
    ]:
        sw_m, gw_m = sub["MSRC_CAT"] == "SW", sub["MSRC_CAT"] == "GW"
        ax.scatter(sub.loc[sw_m, "TTHM_SDS"], sub.loc[sw_m, col], alpha=0.45, s=20, c="#1f77b4", label="Superficial (SW)")
        ax.scatter(sub.loc[gw_m, "TTHM_SDS"], sub.loc[gw_m, col], alpha=0.80, s=30, c="#d62728", marker="^", label="Subterránea (GW)")
        ax.plot([0, 160], [0, 160], "k--", lw=1.2, label="1:1")
        ax.axvline(80, color="gray", ls=":", lw=1.0)
        ax.axhline(80, color="gray", ls=":", lw=1.0)
        ax.set_xlim(0, 160); ax.set_ylim(0, 160)
        ax.set_xlabel("TTHM SDS observado (µg/L)")
        ax.set_title(f"{title}\nR² = {m_dict['r2']:.3f} | RMSE = {m_dict['rmse_ug_l']:.2f} µg/L")
        ax.legend(frameon=False, fontsize=8.5)
    axes[0].set_ylabel("TTHM SDS predicho (µg/L)")
    fig.suptitle(f"Validación fuera de planta (LOUO, n={kres['n_total']}, {kres['n_utilities']} empresas)", fontsize=12, fontweight="bold")
    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_louo_observed_vs_predicted.png", dpi=130)
    plt.close(fig)

    models = ["Amy\nlog-lineal", "Cinético\n(con FCL2_SDS)", "Cinético\n(sin FCL2_SDS)", "HGBR\n(17 vars)"]
    louo_rmse = [lc["amy_loglinear"]["rmse_ug_l"], lc["kinetic_dcl2_log"]["rmse_ug_l"], lc["kinetic_apriori_no_fcl2sds"]["rmse_ug_l"], lc["hgbr_all_features"]["rmse_ug_l"]]
    swgw_rmse = [sg["amy_loglinear"]["rmse_ug_l"], sg["kinetic_dcl2_log_with_fcl2sds"]["rmse_ug_l"], sg["kinetic_apriori_no_fcl2sds"]["rmse_ug_l"], sg["hgbr_all_features"]["rmse_ug_l"]]
    x, w = np.arange(len(models)), 0.36
    fig, ax = plt.subplots(figsize=(8.6, 4.6))
    b1 = ax.bar(x - w / 2, louo_rmse, w, label=f"LOUO global (n={kres['n_total']})", color="#2b5c8f")
    b2 = ax.bar(x + w / 2, swgw_rmse, w, label=f"Transferencia SW → GW (n={sg['amy_loglinear']['n']})", color="#d95f02")
    ax.bar_label(b1, fmt="%.1f", padding=3, fontsize=8.5); ax.bar_label(b2, fmt="%.1f", padding=3, fontsize=8.5)
    ax.set_xticks(x); ax.set_xticklabels(models); ax.set_ylabel("RMSE (µg/L)"); ax.set_ylim(0, 42)
    ax.set_title("Error fuera de muestra: LOUO global vs. transferencia Superficial → Subterránea")
    ax.legend(frameon=False); fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_louo_vs_sw_to_gw_rmse.png", dpi=130); plt.close(fig)

    util_sorted = util_bias.sort_values("mean_resid").reset_index(drop=True)
    colors = ["#d62728" if m == "GW" else "#1f77b4" for m in util_sorted["msrc"]]
    fig, ax = plt.subplots(figsize=(9.5, 4.4))
    ax.bar(range(len(util_sorted)), util_sorted["mean_resid"], color=colors, width=0.8)
    ax.axhline(0, color="black", lw=1.0)
    ax.set_xlabel(f"Empresas de agua potable ({len(util_sorted)} empresas con ≥ 3 muestras, ordenadas por sesgo)")
    ax.set_ylabel("Sesgo medio residual (Obs − Pred, µg/L)")
    ax.set_title(f"Heterogeneidad entre plantas (ANOVA ICC = {icc:.2f}, IC 95%: {icc_lo:.2f}–{icc_hi:.2f})")
    fig.tight_layout(); fig.savefig(FIG_DIR / "fig3_utility_persistent_bias_icc.png", dpi=130); plt.close(fig)


if __name__ == "__main__":
    main()
