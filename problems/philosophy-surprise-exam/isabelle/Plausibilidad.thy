theory Plausibilidad
  imports Semana
begin

text \<open>Réplica F7. Bloque 3: conocimiento K y creencia B en modelos de plausibilidad
  (piezas 9 y 10). RK: mundos que coinciden en los exámenes ya observados.
  RB: los más plausibles (rango mínimo) entre ellos.\<close>

definition RK :: "nat \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" where
  "RK N E t w v \<longleftrightarrow> (\<forall>j<N. j < t \<longrightarrow> (E j w \<longleftrightarrow> E j v))"

definition RB :: "nat \<Rightarrow> 'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> ('w \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool" where
  "RB N W E rk t w v \<longleftrightarrow> RK N E t w v \<and> (\<forall>u\<in>W. RK N E t w u \<longrightarrow> rk v \<le> rk u)"

lemma RK_refl: "RK N E t w w"
  unfolding RK_def by blast

lemma RK_sym: "RK N E t w v \<Longrightarrow> RK N E t v w"
  unfolding RK_def by blast

lemma RK_trans: "RK N E t w u \<Longrightarrow> RK N E t u v \<Longrightarrow> RK N E t w v"
  unfolding RK_def by blast

lemma RK_0: "RK N E 0 w v"
  unfolding RK_def by simp

lemma RK_S5: "Tg N W (RK N E)" "Dg N W (RK N E)" "Symg N W (RK N E)" "KKg N W (RK N E)"
proof -
  show "Tg N W (RK N E)" unfolding Tg_def by (simp add: RK_refl)
  show "Dg N W (RK N E)" unfolding Dg_def by (intro allI impI ballI bexI) (rule RK_refl)
  show "Symg N W (RK N E)" unfolding Symg_def by (simp add: RK_sym)
  show "KKg N W (RK N E)" unfolding KKg_def by (intro allI impI ballI) (rule RK_trans)
qed

lemma RK_Obs: "Obs N W E (RK N E)"
  unfolding Obs_def
proof (intro allI impI ballI)
  fix t w v j
  assume t: "t < N" and a: "\<forall>j<t. \<not> E j w" and r: "RK N E t w v" and j: "j < t"
  have "j < N" using j t by simp
  then have "E j w \<longleftrightarrow> E j v" using r j by (simp add: RK_def)
  then show "\<not> E j v" using a j by simp
qed

lemma RK_Ret: "Ret N W (RK N E)"
  unfolding Ret_def RK_def by simp

lemma RB_existe:
  assumes "w \<in> W"
  shows "\<exists>v\<in>W. RB N W E rk t w v"
proof -
  have "\<exists>x. (x \<in> W \<and> RK N E t w x) \<and> (\<forall>y. y \<in> W \<and> RK N E t w y \<longrightarrow> rk x \<le> rk y)"
    by (rule ex_has_least_nat[of "\<lambda>x. x \<in> W \<and> RK N E t w x" w rk]) (simp add: assms RK_refl)
  then obtain x where x: "x \<in> W" "RK N E t w x"
    and m: "\<forall>y. y \<in> W \<and> RK N E t w y \<longrightarrow> rk x \<le> rk y" by blast
  then have "RB N W E rk t w x" by (simp add: RB_def)
  then show ?thesis using x(1) by (rule bexI)
qed

lemma RB_Dg: "Dg N W (RB N W E rk)"
  unfolding Dg_def by (intro allI impI ballI) (rule RB_existe)

lemma RB_KKg: "KKg N W (RB N W E rk)"
  unfolding KKg_def
proof (intro allI impI ballI)
  fix t w u v
  assume a: "RB N W E rk t w u" and b: "RB N W E rk t u v"
  have wu: "RK N E t w u" and uv: "RK N E t u v" using a b by (simp_all add: RB_def)
  have "rk v \<le> rk y" if y: "y \<in> W" "RK N E t w y" for y
  proof -
    have "RK N E t u y" by (rule RK_trans[OF RK_sym[OF wu] y(2)])
    then show ?thesis using b y(1) by (simp add: RB_def)
  qed
  then show "RB N W E rk t w v" using RK_trans[OF wu uv] by (simp add: RB_def)
qed

lemma RB_euclideana:
  assumes a: "RB N W E rk t w u" and b: "RB N W E rk t w v"
  shows "RB N W E rk t u v"
proof -
  have wu: "RK N E t w u" and wv: "RK N E t w v" using a b by (simp_all add: RB_def)
  have "rk v \<le> rk y" if y: "y \<in> W" "RK N E t u y" for y
    using b y(1) RK_trans[OF wu y(2)] by (simp add: RB_def)
  then show ?thesis using RK_trans[OF RK_sym[OF wu] wv] by (simp add: RB_def)
qed

lemma RB_Obs: "Obs N W E (RB N W E rk)"
  using RK_Obs[of N W E] unfolding Obs_def RB_def by blast

subsection \<open>Pieza 10: si la sorpresa se mide con B, colapso en todo modelo\<close>

theorem P10_F3BS_colapso:
  assumes w0: "w0 \<in> W"
  shows "\<not> K W (RB N W E rk) 0 (anuncio N W E (RB N W E rk)) w0"
proof
  let ?R = "RB N W E rk"
  assume ka: "K W ?R 0 (anuncio N W E ?R) w0"
  define D where "D = {d. d < N \<and> (\<exists>x\<in>W. ?R 0 w0 x \<and> E d x)}"
  have fin: "finite D"
    by (rule finite_subset[of _ "{..<N}"]) (auto simp: D_def)
  have an: "anuncio N W E ?R x" if "x \<in> W" "?R 0 w0 x" for x
    using ka that unfolding K_def by blast
  obtain v where v: "v \<in> W" "?R 0 w0 v"
    using RB_existe[OF w0] by blast
  have "\<exists>d<N. E d v"
    using an[OF v] unfolding anuncio_def unico_def by blast
  then have ne: "D \<noteq> {}" using v unfolding D_def by blast
  define d where "d = Max D"
  have dD: "d \<in> D" unfolding d_def by (rule Max_in[OF fin ne])
  have mx: "e \<le> d" if "e \<in> D" for e
    unfolding d_def by (rule Max_ge[OF fin that])
  from dD obtain x where dN: "d < N" and xW: "x \<in> W" and xR: "?R 0 w0 x" and xE: "E d x"
    unfolding D_def by blast
  have ux: "unico N E x" and sx: "sorpresa N W E ?R x"
    using an[OF xW xR] unfolding anuncio_def by blast+
  from sx dN xE have "\<not> K W ?R d (E d) x" unfolding sorpresa_def by blast
  then obtain u where uW: "u \<in> W" and uR: "?R d x u" and uE: "\<not> E d u"
    unfolding K_def by blast
  have "rk u \<le> rk x"
    using uR xW RK_refl[of N E d x] by (simp add: RB_def)
  moreover have "\<forall>y\<in>W. rk x \<le> rk y"
    using xR by (simp add: RB_def RK_0)
  ultimately have "\<forall>y\<in>W. rk u \<le> rk y"
    using le_trans by blast
  then have u0: "?R 0 w0 u"
    by (simp add: RB_def RK_0)
  have "\<exists>e<N. E e u" using an[OF uW u0] unfolding anuncio_def unico_def by blast
  then obtain e where eN: "e < N" and eE: "E e u" by blast
  have "e \<in> D" using eN eE uW u0 unfolding D_def by blast
  then have "e \<le> d" by (rule mx)
  moreover have "e \<noteq> d" using eE uE by blast
  ultimately have ed: "e < d" by simp
  have "RK N E d x u" using uR unfolding RB_def by blast
  then have "E e x" using ed eN eE unfolding RK_def by blast
  then have "e = d" using ux eN dN xE unfolding unico_def by blast
  with ed show False by simp
qed

subsection \<open>Pieza 9: B recibe el anuncio, K mide la sorpresa\<close>

definition rk2 :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "rk2 N w = (if w < N then 0 else 1)"

abbreviation RKm where "RKm N \<equiv> RK N Edia"
abbreviation RBm where "RBm N \<equiv> RB N {..N} Edia (rk2 N)"

lemma RKm_iff:
  assumes t: "t \<le> N"
  shows "RKm N t w v \<longleftrightarrow> R_F2Q t w v"
proof
  assume r: "RKm N t w v"
  show "R_F2Q t w v"
  proof (cases "w < t")
    case True
    then have "Edia w w \<longleftrightarrow> Edia w v" using r t unfolding RK_def by auto
    then show ?thesis using True by (simp add: Edia_def R_F2Q_def)
  next
    case False
    have "\<not> v < t"
    proof
      assume "v < t"
      then have "Edia v w \<longleftrightarrow> Edia v v" using r t unfolding RK_def by auto
      then show False using False \<open>v < t\<close> by (simp add: Edia_def)
    qed
    then show ?thesis using False by (simp add: R_F2Q_def)
  qed
next
  assume "R_F2Q t w v"
  then show "RKm N t w v" unfolding RK_def R_F2Q_def Edia_def by auto
qed

lemma RBm_iff:
  assumes t: "t < N" and w: "w \<le> N"
  shows "RBm N t w v \<longleftrightarrow> R_F2Q t w v \<and> v < N"
proof -
  have tle: "t \<le> N" using t by simp
  define u where "u = (if w < t then w else t)"
  have u: "u \<in> {..N}" "R_F2Q t w u" "u < N"
    using t by (auto simp: u_def R_F2Q_def)
  show ?thesis
  proof
    assume "RBm N t w v"
    then have "R_F2Q t w v" "rk2 N v \<le> rk2 N u"
      using u unfolding RB_def RKm_iff[OF tle] by blast+
    then show "R_F2Q t w v \<and> v < N"
      using u(3) by (simp add: rk2_def split: if_splits)
  next
    assume "R_F2Q t w v \<and> v < N"
    then show "RBm N t w v"
      unfolding RB_def RKm_iff[OF tle] by (simp add: rk2_def)
  qed
qed

lemma sorpresa_K_mix:
  assumes "d < N"
  shows "sorpresa N {..N} Edia (RKm N) d"
  unfolding sorpresa_def
proof (intro allI impI)
  fix e assume "e < N" "Edia e d"
  then have e: "e = d" by (simp add: Edia_def)
  have dN: "d \<le> N" using assms by simp
  have "N \<in> {..N}" "\<not> Edia d N" using assms by (auto simp: Edia_def)
  moreover have "RKm N d d N"
    unfolding RKm_iff[OF dN] using dN by (simp add: R_F2Q_def)
  ultimately show "\<not> K {..N} (RKm N) e (Edia e) d"
    unfolding K_def e by blast
qed

theorem P9_F3MIX_modelo:
  assumes N: "1 \<le> N"
  shows "Tg N {..N} (RKm N)" and "Symg N {..N} (RKm N)" and "KKg N {..N} (RKm N)"
    and "Obs N {..N} Edia (RKm N)" and "Ret N {..N} (RKm N)"
    and "Dg N {..N} (RBm N)" and "KKg N {..N} (RBm N)"
    and "Obs N {..N} Edia (RBm N)" and "Ret N {..N} (RBm N)"
    and "\<forall>d<N. unico N Edia d \<and> sorpresa N {..N} Edia (RKm N) d
              \<and> K {..N} (RBm N) 0 (anuncio N {..N} Edia (RKm N)) d
              \<and> \<not> K {..N} (RKm N) 0 (anuncio N {..N} Edia (RKm N)) d
              \<and> RBm N 0 d d \<and> RKm N 0 d N \<and> \<not> RBm N 0 d N"
    and "\<not> Tg N {..N} (RBm N)"
proof -
  show "Tg N {..N} (RKm N)" "Symg N {..N} (RKm N)" "KKg N {..N} (RKm N)"
    by (rule RK_S5)+
  show "Obs N {..N} Edia (RKm N)" by (rule RK_Obs)
  show "Ret N {..N} (RKm N)" by (rule RK_Ret)
  show "Dg N {..N} (RBm N)" by (rule RB_Dg)
  show "KKg N {..N} (RBm N)" by (rule RB_KKg)
  show "Obs N {..N} Edia (RBm N)" by (rule RB_Obs)
  show "Ret N {..N} (RBm N)"
    unfolding Ret_def
  proof (intro allI ballI impI)
    fix t r w v
    assume t: "t < N" and r: "r < t" and w: "w \<in> {..N}" and tv: "RBm N t w v"
    have rN: "r < N" using r t by simp
    have wN: "w \<le> N" using w by simp
    have "R_F2Q t w v \<and> v < N" using tv RBm_iff[OF t wN] by blast
    then have "R_F2Q r w v \<and> v < N" using r by (auto simp: R_F2Q_def)
    then show "RBm N r w v" using RBm_iff[OF rN wN] by blast
  qed
  have N0: "0 < N" using N by simp
  have an: "anuncio N {..N} Edia (RKm N) v" if "v < N" for v
    using that by (simp add: anuncio_def unico_dia sorpresa_K_mix)
  have nan: "\<not> anuncio N {..N} Edia (RKm N) N"
    by (simp add: anuncio_def unico_dia)
  show "\<forall>d<N. unico N Edia d \<and> sorpresa N {..N} Edia (RKm N) d
              \<and> K {..N} (RBm N) 0 (anuncio N {..N} Edia (RKm N)) d
              \<and> \<not> K {..N} (RKm N) 0 (anuncio N {..N} Edia (RKm N)) d
              \<and> RBm N 0 d d \<and> RKm N 0 d N \<and> \<not> RBm N 0 d N"
  proof (intro allI impI conjI)
    fix d assume d: "d < N"
    have dN: "d \<le> N" using d by simp
    note b = RBm_iff[OF N0 dN]
    show "unico N Edia d" using d by (simp add: unico_dia)
    show "sorpresa N {..N} Edia (RKm N) d" using d by (rule sorpresa_K_mix)
    show "K {..N} (RBm N) 0 (anuncio N {..N} Edia (RKm N)) d"
      unfolding K_def using b an by blast
    show k: "RKm N 0 d N" by (rule RK_0)
    show "\<not> K {..N} (RKm N) 0 (anuncio N {..N} Edia (RKm N)) d"
      unfolding K_def using k nan by blast
    show "RBm N 0 d d" using b d by (simp add: R_F2Q_def)
    show "\<not> RBm N 0 d N" using b by blast
  qed
  have "\<not> RBm N 0 N N" using RBm_iff[OF N0, of N N] by simp
  then show "\<not> Tg N {..N} (RBm N)" unfolding Tg_def using N0 by blast
qed

text \<open>Coste declarado de F3-MIX: la víspera del último día el alumno ya CREE el examen.\<close>

theorem P9_F3MIX_vispera:
  assumes N: "1 \<le> N"
  shows "K {..N} (RBm N) (N - 1) (Edia (N - 1)) (N - 1)"
proof -
  have t: "N - 1 < N" and w: "N - 1 \<le> N" using N by auto
  have "v = N - 1" if "RBm N (N - 1) (N - 1) v" for v
    using that RBm_iff[OF t w, of v] by (auto simp: R_F2Q_def)
  then show ?thesis unfolding K_def Edia_def by blast
qed

end
