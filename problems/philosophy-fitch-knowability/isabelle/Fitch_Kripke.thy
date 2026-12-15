(* F7 — Segundo motor independiente (Isabelle/HOL + Nitpick) para los resultados clave de la
   semántica S1 (Kripke normal, inmersión superficial). Misma lectura que lean/Fitch/Kripke.lean.
   Fuentes: textos/citas.md. Diario: journal/2026-12-14-filosofia-fitch.md, §11 y siguientes. *)
theory Fitch_Kripke
  imports Main
begin

typedecl w
type_synonym \<sigma> = "w \<Rightarrow> bool"

definition K :: "(w \<Rightarrow> w \<Rightarrow> bool) \<Rightarrow> \<sigma> \<Rightarrow> \<sigma>"
  where "K r p \<equiv> \<lambda>x. \<forall>y. r x y \<longrightarrow> p y"
definition Dia :: "(w \<Rightarrow> w \<Rightarrow> bool) \<Rightarrow> \<sigma> \<Rightarrow> \<sigma>"
  where "Dia r p \<equiv> \<lambda>x. \<exists>y. r x y \<and> p y"
definition KP :: "(w \<Rightarrow> w \<Rightarrow> bool) \<Rightarrow> (w \<Rightarrow> w \<Rightarrow> bool) \<Rightarrow> bool"
  where "KP rk rm \<equiv> \<forall>p x. p x \<longrightarrow> Dia rm (K rk p) x"

text \<open>La paradoja (SEP \<section>2, "K Paradox").\<close>
theorem fitch:
  assumes refl: "\<forall>x. rk x x" and kp: "KP rk rm"
  shows "\<forall>p x. p x \<longrightarrow> K rk p x"
proof (intro allI impI)
  fix p :: \<sigma> and x :: w assume px: "p x"
  show "K rk p x"
  proof (rule ccontr)
    assume nk: "\<not> K rk p x"
    have "Dia rm (K rk (\<lambda>u. p u \<and> \<not> K rk p u)) x"
      using kp[unfolded KP_def, rule_format, of "\<lambda>u. p u \<and> \<not> K rk p u" x] px nk by simp
    then obtain y where ky: "K rk (\<lambda>u. p u \<and> \<not> K rk p u) y"
      unfolding Dia_def by blast
    hence a: "\<forall>z. rk y z \<longrightarrow> p z \<and> \<not> K rk p z" unfolding K_def by simp
    hence "\<not> K rk p y" using refl by blast
    moreover have "K rk p y" using a unfolding K_def by blast
    ultimately show False by blast
  qed
qed

text \<open>Teorema 5 (SEP \<section>1): solo usa la factividad.\<close>
theorem teorema5:
  assumes refl: "\<forall>x. rk x x" and h: "p x \<and> \<not> K rk p x"
  shows "\<exists>q. q x \<and> \<not> Dia rm (K rk q) x"
proof -
  have nk: "\<not> K rk (\<lambda>u. p u \<and> \<not> K rk p u) y" for y
  proof
    assume hk: "K rk (\<lambda>u. p u \<and> \<not> K rk p u) y"
    have a: "rk y z \<Longrightarrow> p z \<and> \<not> K rk p z" for z
      using hk unfolding K_def by simp
    have "\<not> K rk p y" using a refl by simp
    moreover have "K rk p y" unfolding K_def using a by simp
    ultimately show False by simp
  qed
  have d: "\<not> Dia rm (K rk (\<lambda>u. p u \<and> \<not> K rk p u)) x"
    unfolding Dia_def using nk by simp
  show ?thesis
    using d h by (auto intro!: exI[of _ "\<lambda>u. p u \<and> \<not> K rk p u"])
qed

text \<open>D7: Brogaard y Salerno (SEP \<section>5.3), con KK = transitividad.\<close>
theorem brogaard_salerno:
  assumes trans: "\<forall>a b c. rk a b \<longrightarrow> rk b c \<longrightarrow> rk a c"
    and skp_p: "p x \<longrightarrow> Dia rm (K rk p) x"
    and skp_Kp: "Dia rm (K rk (K rk p)) x \<longrightarrow> K rk p x"
  shows "\<not> (p x \<and> \<not> K rk p x)"
proof
  assume h: "p x \<and> \<not> K rk p x"
  then obtain v where rv: "rm x v" and kv: "K rk p v"
    using skp_p unfolding Dia_def by blast
  have "K rk (K rk p) v"
    unfolding K_def
  proof (intro allI impI)
    fix u z assume "rk v u" "rk u z"
    hence "rk v z" using trans by blast
    thus "p z" using kv unfolding K_def by blast
  qed
  hence "Dia rm (K rk (K rk p)) x" using rv unfolding Dia_def by blast
  hence "K rk p x" using skp_Kp by blast
  thus False using h by blast
qed

text \<open>D6: el argumento de Williamson contra Tennant es válido (En rígida).\<close>
theorem williamson_valido:
  assumes refl: "\<forall>x. rk x x" and rig: "\<forall>a b. e a = e b"
    and kp1: "p x \<and> (K rk p x \<longrightarrow> e x) \<longrightarrow> Dia rm (K rk (\<lambda>u. p u \<and> (K rk p u \<longrightarrow> e u))) x"
    and kp2: "p x \<and> (K rk p x \<longrightarrow> \<not> e x) \<longrightarrow> Dia rm (K rk (\<lambda>u. p u \<and> (K rk p u \<longrightarrow> \<not> e u))) x"
  shows "\<not> (p x \<and> \<not> K rk p x)"
proof
  assume h: "p x \<and> \<not> K rk p x"
  obtain v where v: "K rk (\<lambda>u. p u \<and> (K rk p u \<longrightarrow> e u)) v"
    using kp1 h unfolding Dia_def by blast
  obtain v' where v': "K rk (\<lambda>u. p u \<and> (K rk p u \<longrightarrow> \<not> e u)) v'"
    using kp2 h unfolding Dia_def by blast
  have "K rk p v" using v unfolding K_def by blast
  hence ev: "e v" using v refl unfolding K_def by blast
  have "K rk p v'" using v' unfolding K_def by blast
  hence "\<not> e v'" using v' refl unfolding K_def by blast
  thus False using ev rig by blast
qed

text \<open>Nitpick, independencia de la factividad: sin relación reflexiva hay contramodelo.\<close>
lemma sin_factividad_no_hay_paradoja:
  "KP rk rm \<Longrightarrow> \<forall>p x. p x \<longrightarrow> K rk p x"
  nitpick [expect = genuine, card w = 1-4]
  oops

text \<open>Nitpick, salida de Fan con KP global: dominio P cerrado bajo complemento y K
  (no bajo conjunción), KP para P en todos los estados y, aun así, sin omnisciencia.\<close>
lemma fan_global_sin_omnisciencia:
  "\<lbrakk>\<forall>x. rk x x; \<forall>q. P q \<longrightarrow> P (\<lambda>x. \<not> q x); \<forall>q. P q \<longrightarrow> P (K rk q);
    \<forall>q x. P q \<and> q x \<longrightarrow> Dia rm (K rk q) x\<rbrakk>
   \<Longrightarrow> \<forall>q x. P q \<and> q x \<longrightarrow> K rk q x"
  nitpick [expect = genuine, card w = 1-3]
  oops


text \<open>Diario \<section>27, lectura 1 de Tennant (2001, p. 263): la formula
  \<psi> = (p \<and> \<not>Kp) \<or> \<diamond>(p \<and> \<not>\<diamond>Kp) colapsa la restriccion cartesiana. Misma prueba que
  lean/Fitch/TennantSintactico.lean, tennant_lectura1_colapso.\<close>
theorem tennant_lectura1_colapso:
  fixes rk rm :: "w \<Rightarrow> w \<Rightarrow> bool" and p psi :: \<sigma> and w0 :: w
  assumes refl: "\<forall>x. rk x x"
    and tkp_p: "\<forall>x. p x \<longrightarrow> Dia rm (K rk p) x"
    and psi_def: "\<forall>x. psi x = ((p x \<and> \<not> K rk p x) \<or> Dia rm (\<lambda>y. p y \<and> \<not> Dia rm (K rk p) y) x)"
    and tkp_psi: "psi w0 \<longrightarrow> Dia rm (K rk psi) w0"
  shows "\<not> (p w0 \<and> \<not> K rk p w0)"
proof
  assume m: "p w0 \<and> \<not> K rk p w0"
  have "psi w0" using m psi_def by blast
  then have "Dia rm (K rk psi) w0" using tkp_psi by blast
  then obtain u where ku: "K rk psi u" unfolding Dia_def by blast
  have th: "\<forall>x. \<not> Dia rm (\<lambda>y. p y \<and> \<not> Dia rm (K rk p) y) x"
  proof (intro allI notI)
    fix x assume "Dia rm (\<lambda>y. p y \<and> \<not> Dia rm (K rk p) y) x"
    then obtain y where py: "p y" and ny: "\<not> Dia rm (K rk p) y" unfolding Dia_def by blast
    from tkp_p py have "Dia rm (K rk p) y" by blast
    with ny show False by blast
  qed
  have allp: "\<forall>x. rk u x \<longrightarrow> p x \<and> \<not> K rk p x"
  proof (intro allI impI)
    fix x assume "rk u x"
    with ku have "psi x" unfolding K_def by blast
    with psi_def th show "p x \<and> \<not> K rk p x" by blast
  qed
  have "K rk p u" unfolding K_def using allp by blast
  moreover have "\<not> K rk p u" using allp refl by blast
  ultimately show False by blast
qed

end
