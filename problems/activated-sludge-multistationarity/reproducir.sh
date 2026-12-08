#!/usr/bin/env bash
# Reproduce las comprobaciones principales del proyecto. Termina con "TODO OK" si todo da lo esperado.
# Requisitos: Lean (elan) en el PATH, Python 3 con requirements.txt. Las búsquedas largas (barridos, evolución
# diferencial) no están aquí: ver la sección "C" de REVIEW.md para correrlas por separado.
set -u
cd "$(dirname "$0")"
FALLAS=0
check () {   # check "descripción" "patrón esperado" comando...
  local desc="$1" pat="$2"; shift 2
  local out; out="$("$@" 2>&1)"
  if echo "$out" | grep -q -- "$pat"; then echo "  OK    $desc"; else echo "  FALLA $desc"; echo "$out" | tail -5; FALLAS=$((FALLAS+1)); fi
}
echo "== Lean (desde cero)"
( cd lean && lake exe cache get >/dev/null 2>&1; rm -rf .lake/build && lake build 2>&1 | tail -1 ) | grep -q "Build completed successfully" \
  && echo "  OK    lake build" || { echo "  FALLA lake build"; FALLAS=$((FALLAS+1)); }
cat > /tmp/_ax.lean <<'LEAN'
import Sludge
#print axioms Sludge.L13_unique
#print axioms Sludge.two_equilibria
#print axioms Sludge.L13_at_most_two
#print axioms Sludge.eq_scale_D
#print axioms Sludge.L13_seed_unique
#print axioms Sludge.haldane_two_equilibria
#print axioms Sludge.L21_unique
#print axioms Sludge.L21_seed_unique
#print axioms Sludge.L22_unique_coexistence
#print axioms Sludge.L22_no_nitrification_hysteresis
#print axioms Sludge.L24_unique
#print axioms Sludge.L24_no_nitrification_hysteresis
#print axioms Sludge.L24_seed_unique
#print axioms Sludge.L24_seed_no_nitrification_hysteresis
#print axioms Sludge.asm3_unique
#print axioms Sludge.asm3_at_most_two
#print axioms Sludge.asm3_two_equilibria
#print axioms Sludge.asm3_seed_unique
#print axioms Sludge.L21_amon_unique
LEAN
AX="$(cd lean && lake env lean /tmp/_ax.lean 2>&1)"
N_OK=$(echo "$AX" | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]")
if [ "$N_OK" -eq 19 ] && ! grep -rqn "sorry" lean/Sludge; then echo "  OK    19 teoremas, solo axiomas estándar, sin sorry"; else echo "  FALLA axiomas ($N_OK/19)"; echo "$AX" | head; FALLAS=$((FALLAS+1)); fi

echo "== Scripts"
cd scripts
check "L1.3: reducción a cuadrático"            "OK: c2 = D d"            python3 fase1_L13.py
check "L1.3: testigo exacto (dos equilibrios)"  "residuo exactamente 0"  python3 fase1_L13_witness.py
check "estabilidad exacta de los testigos"      "S = 200: Hurwitz no todos > 0" python3 estabilidad_exacta.py
check "ASM3: testigo exacto"                    "^OK"                     python3 fase4_asm3.py
check "L2.2: reducción del balance de O"        "OK: reducción exacta"    python3 -W ignore fase2_L22_kla.py
check "L2.4: reducción contra simulación"       "raíces: 1"               python3 -W ignore fase2_L24_check.py
check "L2.1 N exacto: validación"               "validación: simulación"  python3 -W ignore -c "from fase2_L21_Nexacto import validate; validate()"
check "L2.3: identidad Ψ"                       "OK: Ψ"                   python3 -W ignore fase2_L23_psi_check.py
check "L2.3 caja2: dos coexistencias (intervalos)" "al menos 2 equilibrios" env DPS=150 python3 -W ignore fase2_L23_krawczyk.py caja2
check "L2.3 tri: tres coexistencias (intervalos)"  "al menos 3 equilibrios" env DPS=150 python3 -W ignore fase2_L23_krawczyk.py tri
check "L2.3 con siembra: validación"            "validación: simulación"  python3 -W ignore fase5_siembra_L23.py validar
check "ASM3 + nitrif., kLa fijo: contraejemplo (2 estables)" "2 estados estables" env ASM3_COMPLETO=1 python3 -W ignore fase6_asm3_kla_full.py 92.4
check "  … y la siembra (10 mg/L) lo elimina"        "1 estados estables" env ASM3_COMPLETO=1 XHIN=10 python3 -W ignore fase6_asm3_kla_full.py 92.4
check "Amonificación exacta: condición de L21_amon_unique (BSM1, ASM1)" "TRS 100: 1.10" python3 fase7_L21_amon_cond.py
check "ASM3 + nitrif., kLa fijo: 3 equilibrios, 2 estables (intervalos)" "DEMOSTRADO" env DPS=200 python3 -W ignore fase6_asm3_kla_krawczyk.py
check "L2.3 con siembra 0,05 mg/L: 3 coexistencias, 2 estables (intervalos)" "DEMOSTRADO" env DPS=60 python3 -W ignore fase8_L23_siembra_krawczyk.py 1/20
check "B8: subcaja de muestra (O 0,003–0,0216, TRS 3–9,5 d), bolas Arb" "DEMOSTRADO" python3 -W ignore fase9_asm3_kla_prueba.py 50 0.003 3 9.4868 0.021558
check "B10: los registros certificados cubren toda la caja" "COBERTURA COMPLETA" python3 fase11_cobertura.py
check "B9-T (10–20 °C): los registros certificados cubren toda la caja" "B9 CON TEMPERATURA: COBERTURA COMPLETA" python3 verificar_b9t.py
check "B8-T y B10-T (10–20 °C): los registros certificados cubren toda la caja" "B8 Y B10 CON TEMPERATURA: COBERTURA COMPLETA" python3 verificar_b8t_b10t.py
echo "  (la prueba completa de B8 tarda ≈ 4–5 h: scripts/fase9_correr_prueba.sh)"
echo "  (B9 y B10 completas: flujos prueba-L24amon*.yml y prueba-L23siembra*.yml de GitHub Actions)"
echo "  (con temperatura: listas de scripts/tareas/ con tareas-lodos.yml; registros en scripts/datos/temp/ y */oracle/)"
echo
if [ "$FALLAS" -eq 0 ]; then echo "TODO OK"; else echo "$FALLAS comprobación(es) fallaron"; exit 1; fi
