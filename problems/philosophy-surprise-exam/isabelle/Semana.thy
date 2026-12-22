theory Semana
  imports Nucleo
begin

text \<open>Réplica F7. Bloque 2: modelos de N días (piezas 4 y 5).
  Mundos 0, ..., N: el mundo d < N tiene examen el día d; el mundo N no tiene examen.
  Las definiciones de los dos modelos son las de Lean; las pruebas son propias.\<close>

definition Edia :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "Edia d w \<longleftrightarrow> w = d"

definition R_F2Q :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "R_F2Q t w v \<longleftrightarrow> (w < t \<and> v = w) \<or> (t \<le> w \<and> t \<le> v)"

definition R_semana :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "R_semana N t w v \<longleftrightarrow> (if t = 0 then v < N \<or> w = N else R_F2Q t w v)"

lemma unico_dia: "unico N Edia w \<longleftrightarrow> w < N"
  unfolding unico_def Edia_def by auto

subsection \<open>Pieza 5: m_F2Q\<close>

lemma sorpresa_F2Q:
  assumes "d < N"
  shows "sorpresa N {..N} Edia R_F2Q d"
  unfolding sorpresa_def
proof (intro allI impI)
  fix e assume "e < N" "Edia e d"
  then have e: "e = d" by (simp add: Edia_def)
  have "N \<in> {..N}" "R_F2Q d d N" "\<not> Edia d N"
    using assms by (auto simp: R_F2Q_def Edia_def)
  then show "\<not> K {..N} R_F2Q e (Edia e) d"
    unfolding K_def e by blast
qed

theorem P5_F2Q_modelo:
  assumes N: "1 \<le> N"
  shows "Tg N {..N} R_F2Q" and "Dg N {..N} R_F2Q" and "Symg N {..N} R_F2Q"
    and "KKg N {..N} R_F2Q" and "Obs N {..N} Edia R_F2Q" and "Ret N {..N} R_F2Q"
    and "\<forall>d<N. unico N Edia d \<and> sorpresa N {..N} Edia R_F2Q d
              \<and> \<not> K {..N} R_F2Q 0 (anuncio N {..N} Edia R_F2Q) d"
    and "R_F2Q (N - 1) (N - 1) (N - 1) \<and> R_F2Q (N - 1) (N - 1) N \<and> \<not> unico N Edia N"
proof -
  show T: "Tg N {..N} R_F2Q" unfolding Tg_def R_F2Q_def by auto
  then show "Dg N {..N} R_F2Q" unfolding Tg_def Dg_def by blast
  show "Symg N {..N} R_F2Q" unfolding Symg_def R_F2Q_def by auto
  show "KKg N {..N} R_F2Q" unfolding KKg_def R_F2Q_def by auto
  show "Obs N {..N} Edia R_F2Q" unfolding Obs_def R_F2Q_def Edia_def by auto
  show "Ret N {..N} R_F2Q" unfolding Ret_def R_F2Q_def by auto
  show "\<forall>d<N. unico N Edia d \<and> sorpresa N {..N} Edia R_F2Q d
              \<and> \<not> K {..N} R_F2Q 0 (anuncio N {..N} Edia R_F2Q) d"
  proof (intro allI impI conjI)
    fix d assume d: "d < N"
    show "unico N Edia d" using d by (simp add: unico_dia)
    show "sorpresa N {..N} Edia R_F2Q d" using d by (rule sorpresa_F2Q)
    have "R_F2Q 0 d N" by (simp add: R_F2Q_def)
    moreover have "\<not> anuncio N {..N} Edia R_F2Q N"
      by (simp add: anuncio_def unico_dia)
    ultimately show "\<not> K {..N} R_F2Q 0 (anuncio N {..N} Edia R_F2Q) d"
      unfolding K_def by blast
  qed
  show "R_F2Q (N - 1) (N - 1) (N - 1) \<and> R_F2Q (N - 1) (N - 1) N \<and> \<not> unico N Edia N"
    by (simp add: R_F2Q_def unico_dia)
qed

subsection \<open>Pieza 4: m_semana\<close>

lemma sorpresa_semana:
  assumes N: "2 \<le> N" and d: "d < N"
  shows "sorpresa N {..N} Edia (R_semana N) d"
  unfolding sorpresa_def
proof (intro allI impI)
  fix e assume "e < N" "Edia e d"
  then have e: "e = d" by (simp add: Edia_def)
  show "\<not> K {..N} (R_semana N) e (Edia e) d"
  proof (cases "d = 0")
    case True
    have "1 \<in> {..N}" "R_semana N 0 0 1" "\<not> Edia 0 1"
      using N by (auto simp: R_semana_def Edia_def)
    then show ?thesis unfolding K_def e True by blast
  next
    case False
    have "N \<in> {..N}" "R_semana N d d N" "\<not> Edia d N"
      using d False by (auto simp: R_semana_def R_F2Q_def Edia_def)
    then show ?thesis unfolding K_def e by blast
  qed
qed

text \<open>A5c de Binkley (forma modal, para toda proposición P).\<close>

definition A5c :: "nat \<Rightarrow> 'w set \<Rightarrow> (nat \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> bool" where
  "A5c N W R \<longleftrightarrow> (\<forall>t<N. \<forall>r<t. \<forall>w\<in>W. \<forall>P. K W R r P w \<longrightarrow> \<not> K W R r (\<lambda>u. \<not> K W R t P u) w)"

theorem P4_semana_modelo:
  assumes N: "2 \<le> N"
  shows "Tg N {..N} (R_semana N)" and "Dg N {..N} (R_semana N)"
    and "KKg N {..N} (R_semana N)" and "Obs N {..N} Edia (R_semana N)"
    and "\<not> Ret N {..N} (R_semana N)" and "\<not> RetAnt N {..N} (R_semana N)"
    and "A5c N {..N} (R_semana N)"
    and "\<forall>d<N. unico N Edia d \<and> sorpresa N {..N} Edia (R_semana N) d
              \<and> K {..N} (R_semana N) 0 (anuncio N {..N} Edia (R_semana N)) d"
    and "\<not> K {..N} (R_semana N) (N - 1) (anuncio N {..N} Edia (R_semana N)) (N - 1)"
proof -
  show T: "Tg N {..N} (R_semana N)"
    unfolding Tg_def R_semana_def R_F2Q_def by auto
  then show "Dg N {..N} (R_semana N)" unfolding Tg_def Dg_def by blast
  show "KKg N {..N} (R_semana N)"
    unfolding KKg_def R_semana_def R_F2Q_def by (auto split: if_splits)
  show "Obs N {..N} Edia (R_semana N)"
    unfolding Obs_def R_semana_def R_F2Q_def Edia_def by (auto split: if_splits)
  have r1: "R_semana N 1 1 N" "\<not> R_semana N 0 1 N" "\<not> R_semana N 0 0 N" "R_semana N 0 0 1"
    using N by (auto simp: R_semana_def R_F2Q_def)
  have m: "(1::nat) < N" "(0::nat) < 1" "1 \<in> {..N}" "N \<in> {..N}" "0 \<in> {..N}"
    using N by auto
  show "\<not> Ret N {..N} (R_semana N)"
    unfolding Ret_def using r1 m by blast
  show "\<not> RetAnt N {..N} (R_semana N)"
    unfolding RetAnt_def using r1 m by blast
  show "A5c N {..N} (R_semana N)"
    unfolding A5c_def
  proof (intro allI ballI impI)
    fix t r w P
    assume t: "t < N" and r: "r < t" and w: "w \<in> {..N}" and k: "K {..N} (R_semana N) r P w"
    define u where "u = (if r = 0 then 0 else w)"
    have uW: "u \<in> {..N}" using w by (simp add: u_def)
    have ru: "R_semana N r w u"
      using t r by (auto simp: u_def R_semana_def R_F2Q_def)
    have "R_semana N r w v" if "R_semana N t u v" for v
      using that t r by (auto simp: u_def R_semana_def R_F2Q_def split: if_splits)
    then have "K {..N} (R_semana N) t P u"
      using k unfolding K_def by blast
    then show "\<not> K {..N} (R_semana N) r (\<lambda>u. \<not> K {..N} (R_semana N) t P u) w"
      using uW ru unfolding K_def by blast
  qed
  have an: "anuncio N {..N} Edia (R_semana N) d" if "d < N" for d
    using that N by (simp add: anuncio_def unico_dia sorpresa_semana)
  show "\<forall>d<N. unico N Edia d \<and> sorpresa N {..N} Edia (R_semana N) d
              \<and> K {..N} (R_semana N) 0 (anuncio N {..N} Edia (R_semana N)) d"
  proof (intro allI impI conjI)
    fix d assume d: "d < N"
    show "unico N Edia d" using d by (simp add: unico_dia)
    show "sorpresa N {..N} Edia (R_semana N) d" using N d by (rule sorpresa_semana)
    have "v < N" if "R_semana N 0 d v" for v
      using that d by (auto simp: R_semana_def)
    then show "K {..N} (R_semana N) 0 (anuncio N {..N} Edia (R_semana N)) d"
      unfolding K_def using an by blast
  qed
  have "R_semana N (N - 1) (N - 1) N"
    using N by (simp add: R_semana_def R_F2Q_def)
  moreover have "\<not> anuncio N {..N} Edia (R_semana N) N"
    by (simp add: anuncio_def unico_dia)
  ultimately show "\<not> K {..N} (R_semana N) (N - 1) (anuncio N {..N} Edia (R_semana N)) (N - 1)"
    unfolding K_def using m(4) by blast
qed

end
