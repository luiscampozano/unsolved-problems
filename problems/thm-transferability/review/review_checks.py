# Independent checks for the THM review (Claude). Run after scripts 01-04.
import json, numpy as np, pandas as pd
sub = pd.read_csv('thm_work/results/04_predictions_louo.csv', low_memory=False)
out = {}
# 1) ICC: one-way random-effects ANOVA estimator vs. naive variance share
g3 = sub.groupby('ICRPWSID').filter(lambda g: len(g) >= 3)
grp = g3.groupby('ICRPWSID')['RESID_HGBR']
k = grp.ngroups; N = len(g3); ni = grp.size().to_numpy()
gm = grp.mean().to_numpy(); m = g3['RESID_HGBR'].mean()
ssb = float((ni * (gm - m) ** 2).sum()); ssw = float(((g3['RESID_HGBR'] - grp.transform('mean')) ** 2).sum())
msb, msw = ssb / (k - 1), ssw / (N - k)
n0 = (N - (ni ** 2).sum() / N) / (k - 1)
s2b = max((msb - msw) / n0, 0.0)
out['icc_anova'] = {'k': k, 'N': N, 'n0': n0, 'icc': s2b / (s2b + msw)}
# bootstrap over utilities for the ANOVA ICC
rng = np.random.default_rng(0); ids = g3['ICRPWSID'].unique(); vals = []
for _ in range(1000):
    pick = rng.choice(ids, len(ids), replace=True)
    parts = [g3[g3.ICRPWSID == i]['RESID_HGBR'].to_numpy() for i in pick]
    n_ = np.array([len(p) for p in parts]); N_ = n_.sum(); allv = np.concatenate(parts); mm = allv.mean()
    ssb_ = sum(len(p) * (p.mean() - mm) ** 2 for p in parts); ssw_ = sum(((p - p.mean()) ** 2).sum() for p in parts)
    msb_, msw_ = ssb_ / (len(parts) - 1), ssw_ / (N_ - len(parts)); n0_ = (N_ - (n_ ** 2).sum() / N_) / (len(parts) - 1)
    s2 = max((msb_ - msw_) / n0_, 0); vals.append(s2 / (s2 + msw_))
out['icc_anova']['ci95'] = [float(np.quantile(vals, .025)), float(np.quantile(vals, .975))]
# 2) SW -> GW: how many groundwater utilities, and utility-level bootstrap of the RMSE gain (kinetic vs Amy)
import importlib.util
spec = importlib.util.spec_from_file_location('k', '04_kinetic_model.py'); K = importlib.util.module_from_spec(spec); spec.loader.exec_module(K)
d = K.prepare_data(); sw, gw = d[d.MSRC_CAT == 'SW'], d[d.MSRC_CAT == 'GW'].copy()
gw['P_AMY'] = K.fit_pred_amy(sw, gw); gw['P_KIN'] = K.fit_pred_kinetic_log(sw, gw)
out['sw_to_gw'] = {'n_samples': int(len(gw)), 'n_utilities': int(gw.ICRPWSID.nunique()), 'n_plants': int(gw.groupby(['ICRPWSID', 'ICRWTPID']).ngroups)}
gains = []; gids = gw.ICRPWSID.unique()
for _ in range(2000):
    pick = rng.choice(gids, len(gids), replace=True); b = pd.concat([gw[gw.ICRPWSID == i] for i in pick])
    r_a = np.sqrt(np.mean((b.P_AMY - b.TTHM_SDS) ** 2)); r_k = np.sqrt(np.mean((b.P_KIN - b.TTHM_SDS) ** 2)); gains.append((r_k - r_a) / r_a)
out['sw_to_gw']['rmse_change_kin_vs_amy_ci95'] = [float(np.quantile(gains, .025)), float(np.quantile(gains, .975))]
out['sw_to_gw']['share_boot_kin_better'] = float(np.mean(np.array(gains) < 0))
# 3) Kinetic model without the end-of-test residual (FCL2_SDS is measured at the end of the same SDS test)
def fit_pred_kin_noleak(tr, te):
    from sklearn.linear_model import Ridge
    X = lambda q: np.column_stack([np.log(q.CL2_DOSE_PLANT), np.log(q.TOC_FIN), np.log(q.SUVA_FIN), np.log(q.DSCNT_TM), q.INV_TEMP_K, q.PH_SDS - 7.0, np.log(q.BR_EFF + 0.01), np.log(q.BR_TOC_RATIO + 0.005)])
    y = np.log(tr.TTHM_SDS.to_numpy()); r = Ridge(alpha=1.0).fit(X(tr), y); s = float(np.mean(np.exp(y - r.predict(X(tr)))))
    return np.exp(r.predict(X(te))) * s
p = fit_pred_kin_noleak(sw, gw)
out['sw_to_gw']['kinetic_without_end_residual_rmse'] = float(np.sqrt(np.mean((p - gw.TTHM_SDS) ** 2)))
# 4) Amy (1987) if its output is read as umol/L: convert with each sample's measured THM molar mass mix
df = pd.read_csv('thm_work/data/icr_sds_clean.csv', low_memory=False)
f = df[df.IS_FREE_CL2].copy()
f['BR_EFF'] = np.where(f.BR_RAW_MGL.notna(), f.BR_RAW_MGL, np.where(f.BR_RAW_ND == True, 0.01, np.nan))
req = ['TTHM_SDS', 'TOC_FIN', 'UV254_FIN', 'PH_SDS', 'TEMP_SDS', 'DSCNT_TM', 'CL2_DOSE_PLANT', 'BR_EFF']
s = f.dropna(subset=req); s = s[(s.TTHM_SDS > 0) & (s.TOC_FIN > 0) & (s.UV254_FIN > 0) & (s.PH_SDS > 2.6) & (s.TEMP_SDS > 0) & (s.DSCNT_TM > 0) & (s.CL2_DOSE_PLANT > 0)]
pred = 0.0031 * ((s.UV254_FIN * s.TOC_FIN) ** 0.44) * (s.CL2_DOSE_PLANT ** 0.409) * (s.DSCNT_TM ** 0.265) * (s.TEMP_SDS ** 1.06) * ((s.PH_SDS - 2.6) ** 0.715) * ((s.BR_EFF + 1) ** 0.0358)
y = s.TTHM_SDS.to_numpy()
from sklearn.metrics import r2_score
for lab, fac in [('as_ug_per_L', 1.0), ('as_umol_per_L_x119.4', 119.38)]:
    q = pred.to_numpy() * fac
    out.setdefault('amy1987_units', {})[lab] = {'r2': float(r2_score(y, q)), 'rmse': float(np.sqrt(np.mean((q - y) ** 2))), 'bias': float(np.mean(q - y))}
json.dump(out, open('thm_work/results/claude_review_checks.json', 'w'), indent=2)
print(json.dumps(out, indent=2))
# 5) Region-4 fit: in-sample vs. leave-one-utility-out inside the region (fair baseline for the +64.6 % claim)
from sklearn.linear_model import LinearRegression
s['BR_EFF'] = s['BR_EFF']
sw4 = s[(s.MSRC_CAT == 'SW')]; reg4 = int(sw4.EPAREG.value_counts().index[0]); h = sw4[sw4.EPAREG == reg4].reset_index(drop=True)
X = lambda q: np.column_stack([np.log(q.TOC_FIN), np.log(q.UV254_FIN), np.log(q.CL2_DOSE_PLANT), np.log(q.DSCNT_TM), np.log(q.TEMP_SDS), np.log(q.PH_SDS), np.log(q.BR_EFF + 0.01)])
pr = np.zeros(len(h))
for u in h.ICRPWSID.unique():
    m = (h.ICRPWSID == u).to_numpy(); yt = np.log(h.TTHM_SDS[~m]); r = LinearRegression().fit(X(h[~m]), yt); sm = np.mean(np.exp(yt - r.predict(X(h[~m]))))
    pr[m] = np.exp(r.predict(X(h[m]))) * sm
out['region4_louo_inside'] = {'region': reg4, 'n': int(len(h)), 'utilities': int(h.ICRPWSID.nunique()), 'rmse': float(np.sqrt(np.mean((pr - h.TTHM_SDS) ** 2))), 'r2': float(r2_score(h.TTHM_SDS, pr))}
json.dump(out, open('thm_work/results/claude_review_checks.json', 'w'), indent=2)
print(json.dumps(out['region4_louo_inside'], indent=2))
