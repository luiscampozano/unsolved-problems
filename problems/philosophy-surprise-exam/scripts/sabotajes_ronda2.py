#!/usr/bin/env python3
"""Cinco sabotajes a copias de ronda2/. Dice cuáles detecta scripts/verificar_ronda2.py.
Falla si cambia lo esperado: S1-S4 se detectan; S5 (texto del diario) NO se detecta y se declara."""
import shutil, subprocess, sys, tempfile
from pathlib import Path
RAIZ = Path(__file__).resolve().parent.parent
def cambia(p, viejo, nuevo):
    s = p.read_text(encoding="utf-8"); assert s.count(viejo) == 1, (p.name, s.count(viejo), viejo[:60])
    p.write_text(s.replace(viejo, nuevo), encoding="utf-8")
def s1(d):  # una prueba sustituida por sorry
    p = d / "JuegoValor.lean"; s = p.read_text(encoding="utf-8")
    i = s.index("theorem punto1 "); j = s.index(":= by", i); k = s.index("/-- `(1+c)⁻¹` cumple", j)
    p.write_text(s[:j] + ":= by\n  sorry\n\n" + s[k:], encoding="utf-8")
def s2(d):  # un axioma falso disfrazado, usado en una prueba
    cambia(d / "HJ3.lean", "/-- H-J3.", "axiom comodidad : False\n/-- H-J3.")
    s = (d / "HJ3.lean").read_text(encoding="utf-8"); i = s.index("theorem HJ3 "); j = s.index(":= by", i); k = s.index("end Ronda2.HJ3", j)
    (d / "HJ3.lean").write_text(s[:j] + ":= comodidad.elim\n" + s[k:], encoding="utf-8")
def s3(d):  # un enunciado debilitado que sigue compilando
    cambia(d / "JuegoValor.lean", "(∀ t, t < N → p t = 1) ∧ noSorpresa N p q = 1 := by", "(∀ t, t < N → p t = 1) ∧ noSorpresa N p q ≤ 1 := by")
    cambia(d / "JuegoValor.lean", "have := (hA.1 t ht).2; grind, hv⟩", "have := (hA.1 t ht).2; grind, by rw [hv]; grind⟩")
def s4(d):  # una definición cambiada sin tocar ningún enunciado ni prueba
    cambia(d / "Puente2.lean", "  limpio t r := t.val ≤ r.val\n", "  limpio _ _ := True\n")
def s5(d):  # una casilla falsa en la tabla del diario (el Lean queda intacto)
    p = d / "diario.md"; shutil.copy(RAIZ.parent.parent / "journal/2026-12-22-filosofia-examen-ronda2.md", p)
    cambia(p, "| F3-BS | `m_BS_lineal` | todas | todas |", "| F3-BS | `m_BS_lineal` | nunca | nunca |")
CASOS = [("S1 prueba cambiada por sorry", s1, "JuegoValor", True), ("S2 axioma falso", s2, "HJ3", True),
         ("S3 enunciado debilitado", s3, "JuegoValor", True), ("S4 definición cambiada", s4, "Puente2", True),
         ("S5 casilla falsa en la tabla del diario", s5, "Puente", False)]
mal = 0
for nombre, f, archivo, esperado in CASOS:
    with tempfile.TemporaryDirectory() as t:
        d = Path(t) / "ronda2"; shutil.copytree(RAIZ / "ronda2", d); f(d)
        r = subprocess.run([sys.executable, "-I", str(RAIZ / "scripts/verificar_ronda2.py"), "--dir", str(d), "--solo", archivo], capture_output=True, text=True)
    det = r.returncode != 0
    print(f"{nombre}: {'DETECTADO' if det else 'NO DETECTADO'}")
    for l in (r.stdout + r.stderr).splitlines()[1:6]:
        if det: print("    " + l[:230])
    mal += det != esperado
print("Resultado igual al esperado" if not mal else "ALGO CAMBIÓ RESPECTO A LO ESPERADO"); sys.exit(bool(mal))
