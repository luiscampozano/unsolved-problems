#!/usr/bin/env python3
"""Figure for the per-plant correction (paper v2, ES/EN). Run from problems/thm-transferability after script 07:
python3 ../../papers/thm-transferability/make_fig_correction.py <out_dir>"""
import json, sys
from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

out = Path(sys.argv[1] if len(sys.argv) > 1 else '.'); out.mkdir(parents=True, exist_ok=True)
r = json.load(open('results/07_general_plus_correction.json'))['runs']['main_plant_nmin5']
rnd, chr_ = r['random_calibration'], r['chronological']
ks = [1, 2, 3, 4]
series = [('sh', rnd, '#2b5c8f', 'o'), ('nv', rnd, '#9e9e9e', 's'), ('sh', chr_, '#d95f02', 'D')]
L = {'es': dict(lab=['F encogido, muestras al azar', 'Promedio simple, muestras al azar', 'F encogido, primeras k muestras → posteriores'],
                x='Muestras propias de la planta usadas para calibrar (k)', y='Cambio del RMSE vs. sin corregir (%)'),
     'en': dict(lab=['Shrunk F, random samples', 'Simple mean, random samples', 'Shrunk F, first k samples → later ones'],
                x='Own-plant samples used for calibration (k)', y='Change in RMSE vs. uncorrected (%)')}
plt.rcParams.update({'font.size': 9, 'axes.spines.top': False, 'axes.spines.right': False})
for lang, t in L.items():
    fig, ax = plt.subplots(figsize=(6.4, 3.4))
    for i, (x, d, c, mk) in enumerate(series):
        off = (i - 1) * 0.12
        pt = np.array([d[str(k)][f'change_{x}_pct'] for k in ks])
        lo = np.array([d[str(k)][f'change_{x}_ci95'][0] for k in ks]); hi = np.array([d[str(k)][f'change_{x}_ci95'][1] for k in ks])
        ax.errorbar(np.array(ks) + off, pt, yerr=[pt - lo, hi - pt], fmt=mk + '-', color=c, ms=5, lw=1.2, capsize=3, label=t['lab'][i])
    ax.axhline(0, color='black', lw=0.8); ax.set_xticks(ks); ax.set_xlabel(t['x']); ax.set_ylabel(t['y'])
    ax.set_ylim(-62, 22); ax.legend(frameon=False, fontsize=8, loc='upper right'); fig.tight_layout(); fig.savefig(out / f'fig_correction_{lang}.pdf'); plt.close(fig)
print('ok')
