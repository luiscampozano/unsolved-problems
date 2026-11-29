#!/usr/bin/env python3
"""Figures for the THM transferability paper (ES/EN). Run from problems/thm-transferability after scripts 01-06:
python3 ../../papers/thm-transferability/make_figures.py <out_dir>"""
import json, sys
from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

out = Path(sys.argv[1] if len(sys.argv) > 1 else '.'); out.mkdir(parents=True, exist_ok=True)
k = json.load(open('results/04_kinetic_model.json'))
sub = pd.read_csv('results/04_predictions_louo.csv', low_memory=False)
L = {
 'es': dict(models=['Amy\nlog-lineal', 'Cinético\ncon FCL2_SDS', 'Cinético\nsin FCL2_SDS', 'HGBR\n17 variables'],
            louo='Dejando fuera cada empresa (n=%d)', swgw='Ajuste en superficial → subterránea (n=%d)',
            ylab='RMSE (µg/L)', xb='Empresas con ≥ 3 muestras, ordenadas por sesgo medio', yb='Sesgo medio, obs. − pred. (µg/L)',
            sw='Agua superficial', gw='Agua subterránea'),
 'en': dict(models=['Amy-type\nlog-linear', 'Kinetic\nwith FCL2_SDS', 'Kinetic\nwithout FCL2_SDS', 'HGBR\n17 variables'],
            louo='Leave-one-utility-out (n=%d)', swgw='Fit on surface → groundwater (n=%d)',
            ylab='RMSE (µg/L)', xb='Utilities with ≥ 3 samples, sorted by mean bias', yb='Mean bias, obs. − pred. (µg/L)',
            sw='Surface water', gw='Groundwater'),
}
keys_l = ['amy_loglinear', 'kinetic_dcl2_log', 'kinetic_apriori_no_fcl2sds', 'hgbr_all_features']
keys_g = ['amy_loglinear', 'kinetic_dcl2_log_with_fcl2sds', 'kinetic_apriori_no_fcl2sds', 'hgbr_all_features']
lo = [k['louo_comparison'][m]['rmse_ug_l'] for m in keys_l]; sg = [k['sw_to_gw_comparison'][m]['rmse_ug_l'] for m in keys_g]
nl, ng = k['louo_comparison']['amy_loglinear']['n'], k['sw_to_gw_comparison']['amy_loglinear']['n']
g3 = sub.groupby('ICRPWSID').filter(lambda g: len(g) >= 3)
ub = g3.groupby('ICRPWSID').agg(b=('RESID_HGBR', 'mean'), src=('MSRC_CAT', 'first')).sort_values('b').reset_index(drop=True)
plt.rcParams.update({'font.size': 9, 'axes.spines.top': False, 'axes.spines.right': False})
for lang, t in L.items():
    fig, ax = plt.subplots(figsize=(6.4, 3.4)); x = np.arange(4); w = 0.38
    b1 = ax.bar(x - w / 2, lo, w, color='#2b5c8f', label=t['louo'] % nl); b2 = ax.bar(x + w / 2, sg, w, color='#d95f02', label=t['swgw'] % ng)
    ax.bar_label(b1, fmt='%.1f', padding=2, fontsize=8); ax.bar_label(b2, fmt='%.1f', padding=2, fontsize=8)
    ax.set_xticks(x); ax.set_xticklabels(t['models']); ax.set_ylabel(t['ylab']); ax.set_ylim(0, max(sg) * 1.25); ax.legend(frameon=False, fontsize=8)
    fig.tight_layout(); fig.savefig(out / f'fig_rmse_{lang}.pdf'); plt.close(fig)
    fig, ax = plt.subplots(figsize=(6.4, 3.0)); c = ['#d62728' if s == 'GW' else '#1f77b4' for s in ub['src']]
    ax.bar(range(len(ub)), ub['b'], color=c, width=0.85); ax.axhline(0, color='black', lw=0.8)
    from matplotlib.patches import Patch
    ax.legend(handles=[Patch(color='#1f77b4', label=t['sw']), Patch(color='#d62728', label=t['gw'])], frameon=False, fontsize=8, loc='upper left')
    ax.set_xlabel(t['xb']); ax.set_ylabel(t['yb']); fig.tight_layout(); fig.savefig(out / f'fig_bias_{lang}.pdf'); plt.close(fig)
print('ok', len(ub))
