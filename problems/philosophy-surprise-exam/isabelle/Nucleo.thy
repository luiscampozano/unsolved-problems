theory Nucleo
  imports Main
begin

text \<open>Réplica F7. Bloque 1: núcleo epistémico temporal (piezas 1, 2, 3 y 11).
  Los días son naturales menores que N y los mundos forman un conjunto explícito W
  (en Lean: Fin N y un tipo de mundos). Las pruebas son propias: se toma el ÚLTIMO
  día de examen que el alumno considera posible, sin inducción hacia atrás.\<close>

definition K :: "'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool" where
  "K W R t P w \<longleftrightarrow> (\<forall>v\<in>W. R t w v \<longrightarrow> P v)"

definition unico :: "nat \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool" where
  "unico N E w \<longleftrightarrow> (\<exists>d<N. E d w) \<and> (\<forall>d<N. \<forall>e<N. E d w \<longrightarrow> E e w \<longrightarrow> d = e)"

definition sorpresa :: "nat \<Rightarrow> 'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool" where
  "sorpresa N W E R w \<longleftrightarrow> (\<forall>d<N. E d w \<longrightarrow> \<not> K W R d (E d) w)"

definition anuncio :: "nat \<Rightarrow> 'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool" where
  "anuncio N W E R w \<longleftrightarrow> unico N E w \<and> sorpresa N W E R w"

subsection \<open>Condiciones locales, en el mundo real y la víspera (t = 0)\<close>

definition T0 :: "(nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool" where
  "T0 R w0 \<longleftrightarrow> R 0 w0 w0"

definition D0 :: "'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool" where
  "D0 W R w0 \<longleftrightarrow> (\<exists>v\<in>W. R 0 w0 v)"

definition KK0 :: "'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool" where
  "KK0 W R w0 \<longleftrightarrow> (\<forall>u\<in>W. \<forall>v\<in>W. R 0 w0 u \<longrightarrow> R 0 u v \<longrightarrow> R 0 w0 v)"

subsection \<open>Condiciones globales\<close>

definition Tg :: "nat \<Rightarrow> 'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> bool" where
  "Tg N W R \<longleftrightarrow> (\<forall>t<N. \<forall>w\<in>W. R t w w)"

definition Dg :: "nat \<Rightarrow> 'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> bool" where
  "Dg N W R \<longleftrightarrow> (\<forall>t<N. \<forall>w\<in>W. \<exists>v\<in>W. R t w v)"

definition Symg :: "nat \<Rightarrow> 'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> bool" where
  "Symg N W R \<longleftrightarrow> (\<forall>t<N. \<forall>w\<in>W. \<forall>v\<in>W. R t w v \<longrightarrow> R t v w)"

definition KKg :: "nat \<Rightarrow> 'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> bool" where
  "KKg N W R \<longleftrightarrow> (\<forall>t<N. \<forall>w\<in>W. \<forall>u\<in>W. \<forall>v\<in>W. R t w u \<longrightarrow> R t u v \<longrightarrow> R t w v)"

definition Obs :: "nat \<Rightarrow> 'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> bool" where
  "Obs N W E R \<longleftrightarrow> (\<forall>t<N. \<forall>w\<in>W. (\<forall>j<t. \<not> E j w) \<longrightarrow> (\<forall>v\<in>W. R t w v \<longrightarrow> (\<forall>j<t. \<not> E j v)))"

definition Ret :: "nat \<Rightarrow> 'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> bool" where
  "Ret N W R \<longleftrightarrow> (\<forall>t<N. \<forall>r<t. \<forall>w\<in>W. \<forall>v\<in>W. R t w v \<longrightarrow> R r w v)"

definition RetAnt :: "nat \<Rightarrow> 'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> bool" where
  "RetAnt N W R \<longleftrightarrow> (\<forall>t<N. \<forall>r<t. \<forall>w\<in>W. \<forall>u\<in>W. \<forall>v\<in>W. R r w u \<longrightarrow> R t u v \<longrightarrow> R r w v)"

subsection \<open>Argumento del último día posible\<close>

lemma sin_mundos_posibles:
  assumes ka: "K W R 0 (anuncio N W E R) w0"
    and obs: "Obs N W E R" and ret: "Ret N W R" and kk: "KK0 W R w0"
    and vW: "v \<in> W" and vR: "R 0 w0 v"
  shows False
proof -
  define D where "D = {d. d < N \<and> (\<exists>x\<in>W. R 0 w0 x \<and> E d x)}"
  have fin: "finite D"
    by (rule finite_subset[of _ "{..<N}"]) (auto simp: D_def)
  have an: "anuncio N W E R x" if "x \<in> W" "R 0 w0 x" for x
    using ka that unfolding K_def by blast
  have "\<exists>d<N. E d v"
    using an[OF vW vR] unfolding anuncio_def unico_def by blast
  then have ne: "D \<noteq> {}"
    using vW vR unfolding D_def by blast
  define d where "d = Max D"
  have dD: "d \<in> D"
    unfolding d_def by (rule Max_in[OF fin ne])
  have mx: "e \<le> d" if "e \<in> D" for e
    unfolding d_def by (rule Max_ge[OF fin that])
  from dD obtain x where dN: "d < N" and xW: "x \<in> W" and xR: "R 0 w0 x" and xE: "E d x"
    unfolding D_def by blast
  have ux: "unico N E x" and sx: "sorpresa N W E R x"
    using an[OF xW xR] unfolding anuncio_def by blast+
  from sx dN xE have "\<not> K W R d (E d) x"
    unfolding sorpresa_def by blast
  then obtain u where uW: "u \<in> W" and uR: "R d x u" and uE: "\<not> E d u"
    unfolding K_def by blast
  have "R 0 x u"
  proof (cases "d = 0")
    case True
    with uR show ?thesis by simp
  next
    case False
    then have "0 < d" by simp
    with ret dN xW uW uR show ?thesis unfolding Ret_def by blast
  qed
  with kk xW uW xR have u0: "R 0 w0 u"
    unfolding KK0_def by blast
  have "\<exists>e<N. E e u"
    using an[OF uW u0] unfolding anuncio_def unico_def by blast
  then obtain e where eN: "e < N" and eE: "E e u" by blast
  have "e \<in> D"
    using eN eE uW u0 unfolding D_def by blast
  then have "e \<le> d" by (rule mx)
  moreover have "e \<noteq> d" using eE uE by blast
  ultimately have ed: "e < d" by simp
  have "\<not> E j x" if "j < d" for j
  proof
    assume "E j x"
    moreover have "j < N" using that dN by simp
    ultimately have "j = d" using ux dN xE unfolding unico_def by blast
    with that show False by simp
  qed
  with obs dN xW uW uR ed have "\<not> E e u"
    unfolding Obs_def by blast
  with eE show False by contradiction
qed

subsection \<open>Pieza 1: choque general con T\<close>

theorem P1_choque_general_T:
  assumes "1 \<le> N" and "w0 \<in> W"
    and "K W R 0 (anuncio N W E R) w0"
    and "Obs N W E R" and "Ret N W R" and "KK0 W R w0"
    and "T0 R w0"
  shows False
  using assms sin_mundos_posibles[of W R N E w0 w0] unfolding T0_def by blast

subsection \<open>Pieza 2: sin T, con D y KK\<close>

theorem P2_choque_general_D:
  assumes "1 \<le> N" and "w0 \<in> W"
    and "K W R 0 (anuncio N W E R) w0"
    and "Obs N W E R" and "Ret N W R" and "KK0 W R w0"
    and "D0 W R w0"
  shows False
  using assms sin_mundos_posibles[of W R N E w0] unfolding D0_def by blast

subsection \<open>Pieza 3: N = 1, sin Obs ni Ret\<close>

lemma anuncio_1: "anuncio 1 W E R w \<longleftrightarrow> E 0 w \<and> \<not> K W R 0 (E 0) w"
  unfolding anuncio_def unico_def sorpresa_def by auto

theorem P3_choque_n1_T:
  assumes "w0 \<in> W" and ka: "K W R 0 (anuncio 1 W E R) w0" and "T0 R w0"
  shows False
proof -
  have "K W R 0 (E 0) w0" using ka unfolding K_def anuncio_1 by blast
  moreover have "anuncio 1 W E R w0" using assms unfolding K_def T0_def by blast
  ultimately show False unfolding anuncio_1 by blast
qed

theorem P3_choque_n1_ES:
  assumes "w0 \<in> W" and "unico 1 E w0" and "sorpresa 1 W E R w0"
    and ka: "K W R 0 (anuncio 1 W E R) w0"
  shows False
proof -
  have "K W R 0 (E 0) w0" using ka unfolding K_def anuncio_1 by blast
  moreover have "anuncio 1 W E R w0" using assms unfolding anuncio_def by blast
  ultimately show False unfolding anuncio_1 by blast
qed

theorem P3_choque_n1_D_KK:
  assumes "w0 \<in> W" and ka: "K W R 0 (anuncio 1 W E R) w0"
    and "D0 W R w0" and kk: "KK0 W R w0"
  shows False
proof -
  from \<open>D0 W R w0\<close> obtain v where vW: "v \<in> W" and vR: "R 0 w0 v"
    unfolding D0_def by blast
  have todos: "E 0 x" if "x \<in> W" "R 0 w0 x" for x
    using ka that unfolding K_def anuncio_1 by blast
  have "\<not> K W R 0 (E 0) v"
    using ka vW vR unfolding K_def anuncio_1 by blast
  then obtain u where "u \<in> W" "R 0 v u" "\<not> E 0 u"
    unfolding K_def by blast
  with todos kk vW vR show False unfolding KK0_def by blast
qed

subsection \<open>Pieza 11: intercambio en N = 1\<close>

theorem P11_intercambio_n1:
  assumes "w0 \<in> W" and "T0 R w0" and ke: "K W R 0 (unico 1 E) w0"
  shows "K W R 0 (E 0) w0 \<and> \<not> sorpresa 1 W E R w0"
proof -
  have k: "K W R 0 (E 0) w0"
    using ke unfolding K_def unico_def by auto
  moreover have "E 0 w0"
    using k assms(1,2) unfolding K_def T0_def by blast
  ultimately show ?thesis unfolding sorpresa_def by auto
qed

subsection \<open>Control propio: sin KK el choque NO se sigue (N \<ge> 2)\<close>

text \<open>La frase corta "anuncio sabido + T + Obs + Ret es contradictorio" omite KK.
  Con KK omitido es falsa para todo N \<ge> 2, incluso con T y D globales. Modelo propio de
  tres mundos: examen el día 0, examen el día 1, y sin examen; el alumno del mundo 0 no
  considera posible el mundo 2, pero sí un mundo desde el que 2 es posible.\<close>

definition E_sinKK :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "E_sinKK d w \<longleftrightarrow> w = d \<and> w \<le> 1"

definition R_sinKK :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "R_sinKK t w v \<longleftrightarrow> v = w \<or> (w = 1 \<and> v = 2 \<and> t \<le> 1) \<or> (w = 0 \<and> v = 1 \<and> t = 0)"

theorem C1_sin_KK_no_hay_choque:
  assumes N: "2 \<le> N"
  defines "W \<equiv> {0, 1, 2::nat}"
  shows "K W R_sinKK 0 (anuncio N W E_sinKK R_sinKK) 0"
    and "anuncio N W E_sinKK R_sinKK 0"
    and "Tg N W R_sinKK" and "Dg N W R_sinKK"
    and "Obs N W E_sinKK R_sinKK" and "Ret N W R_sinKK"
    and "\<not> KK0 W R_sinKK 0"
proof -
  have u: "unico N E_sinKK 0" "unico N E_sinKK 1"
    using N unfolding unico_def E_sinKK_def by auto
  have s0: "sorpresa N W E_sinKK R_sinKK 0"
    unfolding sorpresa_def K_def E_sinKK_def R_sinKK_def W_def by auto
  have s1: "sorpresa N W E_sinKK R_sinKK 1"
    unfolding sorpresa_def K_def E_sinKK_def R_sinKK_def W_def by auto
  show a0: "anuncio N W E_sinKK R_sinKK 0"
    unfolding anuncio_def using u s0 by blast
  have a1: "anuncio N W E_sinKK R_sinKK 1"
    unfolding anuncio_def using u s1 by blast
  have "v = 0 \<or> v = 1" if "R_sinKK 0 0 v" for v
    using that unfolding R_sinKK_def by auto
  then show "K W R_sinKK 0 (anuncio N W E_sinKK R_sinKK) 0"
    unfolding K_def using a0 a1 by blast
  show "Tg N W R_sinKK" unfolding Tg_def R_sinKK_def by simp
  show "Dg N W R_sinKK" unfolding Dg_def R_sinKK_def by blast
  show "Obs N W E_sinKK R_sinKK"
    unfolding Obs_def E_sinKK_def R_sinKK_def W_def by auto
  show "Ret N W R_sinKK" unfolding Ret_def R_sinKK_def by auto
  show "\<not> KK0 W R_sinKK 0" unfolding KK0_def R_sinKK_def W_def by auto
qed

end
