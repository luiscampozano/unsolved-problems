"""Validaciones de F0/F1.

v01  NEC: Guayaquil (Z=0.40, zona V, costa, suelo D) debe dar techo 1.80*0.40*1.20 = 0.864 g, valor
     reportado de forma independiente por la tesis UPS-GT007485 (2026) para la NEC vigente.
     Tc = 0.55*1.28*1.19/1.20 = 0.6981 s.
v02a Oscilador ante seno: la amplitud estacionaria debe coincidir con la solución analítica (<0.5 %).
v02b Nigam-Jennings frente a Newmark (aceleración promedio) con paso 1/20 e interpolación lineal
     del registro: PSA coincide en <1 % para un registro sintético de banda ancha.
v02c RotD50 de dos componentes idénticas a 45° equivale a sqrt(2)*PSA de una de ellas (máximo
     direccional constante en ángulo) -> en ese caso RotD50 = sqrt(2) * PSA(a) exactamente para
     u1=u2 (la proyección cos+sin tiene máximo sqrt(2) en 45° y la mediana sobre 0-179° es
     sqrt(2)*|cos(theta-45°)| mediana = sqrt(2)*cos(45°)=1 -> RotD50 = PSA(a)).
"""
import os, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "src"))
import nec, espectros as es

fallos = 0
def chequeo(nombre, cond, detalle):
    global fallos
    print(("OK   " if cond else "FALLA"), nombre, detalle)
    fallos += (not cond)

# v01
Sa0 = float(nec.espectro_nec15(0.2, 0.40, "D", "costa"))
chequeo("v01 techo Guayaquil D", abs(Sa0 - 0.864) < 1e-9, f"{Sa0:.4f} g (esperado 0.864)")
Fa, Fd, Fs = nec.coeficientes(0.40, "D")
Tc = 0.55 * Fs * Fd / Fa
Sa1 = float(nec.espectro_nec15(2 * Tc, 0.40, "D", "costa"))
chequeo("v01 bajada r=1", abs(Sa1 - 0.432) < 1e-9, f"Sa(2Tc)={Sa1:.4f} (esperado 0.432), Tc={Tc:.4f}")
chequeo("v01 suelo por Vs30", [nec.clase_suelo(v) for v in (1600, 800, 400, 200, 150)] == list("ABCDE"), "A..E")
chequeo("v01 Ta acero h=10 m", abs(nec.periodo_aprox(10, "acero_sin_arriostrar") - 0.072 * 10 ** 0.8) < 1e-12, "")

Sa_t0 = float(nec.espectro_nec15(0.05, 0.40, "C", "sierra", rama_t0=True))
esp = 0.40 * 1.2 * (1 + 1.48 * 0.05 / (0.10 * 1.11 * 1.11 / 1.2))
chequeo("v01 rama T0 (OTAV, C, T=0.05)", abs(Sa_t0 - esp) < 1e-9 and abs(Sa_t0 - 0.8258) < 1e-3, f"{Sa_t0:.4f} g (auditoría: 0,826)")
chequeo("v01 sin rama T0 = techo", abs(float(nec.espectro_nec15(0.05, 0.40, "C", "sierra")) - 2.48 * 0.40 * 1.2) < 1e-12, "")

# v02a
dt = 0.001; t = np.arange(0, 60, dt)
for (Tn, Tf) in [(0.5, 0.7), (1.0, 1.0), (0.2, 0.1)]:
    Om = 2 * np.pi / Tf; w = 2 * np.pi / Tn; xi = 0.05; r = Om / w
    a = np.sin(Om * t)
    u = es.respuesta_desplazamiento(a, dt, [Tn], xi)[0]
    amp_num = np.abs(u[len(u) // 2:]).max()
    amp_ana = 1.0 / (w ** 2 * np.sqrt((1 - r ** 2) ** 2 + (2 * xi * r) ** 2))
    err = abs(amp_num / amp_ana - 1)
    chequeo(f"v02a seno Tn={Tn} Tf={Tf}", err < 5e-3, f"error relativo {err:.2e}")

# v02b
rng = np.random.default_rng(1)
dt = 0.01; n = 4000
ruido = rng.standard_normal(n)
env = np.exp(-((np.arange(n) * dt - 12) / 6) ** 2)
from numpy.fft import rfft, irfft, rfftfreq
f = rfftfreq(n, dt); X = rfft(ruido * env); X[(f < 0.1) | (f > 20)] = 0
acc = irfft(X, n); acc /= np.abs(acc).max()
Ps = np.array([0.05, 0.1, 0.2, 0.5, 1.0, 2.0, 3.0])
nj = es.psa(acc, dt, Ps)
def newmark(acc, dt, T, xi=0.05, sub=20):
    tt = np.arange(acc.size) * dt; tf = np.arange(0, tt[-1], dt / sub); af = np.interp(tf, tt, acc)
    h = dt / sub; w = 2 * np.pi / T; m = 1; c = 2 * xi * w; k = w ** 2
    u = v = 0.0; a_ = -af[0]; um = 0.0
    kh = k + 2 * c / h + 4 / h ** 2
    for i in range(1, af.size):
        dp = -(af[i] - af[i - 1]) + (4 / h + 2 * c) * v + 2 * a_
        du = dp / kh; dv = 2 * du / h - 2 * v
        u += du; v += dv; a_ = -af[i] - c * v - k * u
        um = max(um, abs(u))
    return w ** 2 * um
nm = np.array([newmark(acc, dt, T) for T in Ps])
err = np.abs(nj / nm - 1).max()
chequeo("v02b Nigam-Jennings vs Newmark", err < 1e-2, f"error máx {err:.2e}")

# v02c
r50 = es.rotd(acc, acc, dt, Ps)
err = np.abs(r50 / nj - 1).max()
chequeo("v02c RotD50 componentes iguales", err < 1e-2, f"error máx {err:.2e}")

print("TODO OK" if fallos == 0 else f"{fallos} FALLAS")
sys.exit(1 if fallos else 0)
