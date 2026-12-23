theory Resumen
  imports Nucleo Semana Plausibilidad PAL Demostrabilidad
begin

text \<open>Réplica F7: lista final. "thm_oracles" debe decir "oracles: none" en cada teorema.\<close>

ML \<open>
  val finales = [
    ("P1_choque_general_T", @{thms P1_choque_general_T}),
    ("P2_choque_general_D", @{thms P2_choque_general_D}),
    ("P3_choque_n1_T", @{thms P3_choque_n1_T}),
    ("P3_choque_n1_ES", @{thms P3_choque_n1_ES}),
    ("P3_choque_n1_D_KK", @{thms P3_choque_n1_D_KK}),
    ("P4_semana_modelo", @{thms P4_semana_modelo}),
    ("P5_F2Q_modelo", @{thms P5_F2Q_modelo}),
    ("P6_H1b", @{thms P6_H1b}),
    ("P7_D5_T_R1", @{thms P7_D5_T_R1}),
    ("P8_F6KR_contramodelo", @{thms P8_F6KR_contramodelo}),
    ("P9_F3MIX_modelo", @{thms P9_F3MIX_modelo}),
    ("P9_F3MIX_vispera", @{thms P9_F3MIX_vispera}),
    ("P10_F3BS_colapso", @{thms P10_F3BS_colapso}),
    ("P11_intercambio_n1", @{thms P11_intercambio_n1}),
    ("P12_PAL_no_persistente", @{thms P12_PAL_no_persistente}),
    ("P12_PAL_forma_Lean", @{thms P12_PAL_forma_Lean}),
    ("C1_sin_KK_no_hay_choque", @{thms C1_sin_KK_no_hay_choque}),
    ("C6_H1b_no_trivial", @{thms C6_H1b_no_trivial}),
    ("C7_D5_sin_T_consistente", @{thms C7_D5_sin_T_consistente})];
  val _ = finales |> List.app (fn (n, ths) =>
    if null (Thm_Deps.all_oracles ths) then writeln ("SIN ORACULOS: " ^ n)
    else error ("ORACULO en " ^ n));
\<close>

thm P1_choque_general_T P2_choque_general_D P3_choque_n1_T P3_choque_n1_ES P3_choque_n1_D_KK
thm P4_semana_modelo P5_F2Q_modelo P6_H1b P7_D5_T_R1 P8_F6KR_contramodelo
thm P9_F3MIX_modelo P9_F3MIX_vispera P10_F3BS_colapso P11_intercambio_n1
thm P12_PAL_no_persistente P12_PAL_forma_Lean

end
