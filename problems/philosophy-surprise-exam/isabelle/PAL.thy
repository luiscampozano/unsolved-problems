theory PAL
  imports Main
begin

text \<open>Réplica F7. Bloque 3b: anuncio público en N días (pieza 12).
  Mundos: días 0, ..., N-1. A es el conjunto de días que siguen siendo posibles.
  "Persistente": si se anuncia A, en todo día de A la sorpresa sigue siendo verdadera.\<close>

definition no_antes :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "no_antes i w \<longleftrightarrow> (\<forall>j<i. w \<noteq> j)"

definition sabe :: "nat set \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "sabe A P \<longleftrightarrow> (\<forall>v\<in>A. P v)"

definition tras :: "nat set \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat set" where
  "tras A P = {v \<in> A. P v}"

definition sorpresa_PAL :: "nat \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> bool" where
  "sorpresa_PAL N A w \<longleftrightarrow> (\<forall>i<N. no_antes i w \<longrightarrow> \<not> sabe (tras A (no_antes i)) (\<lambda>v. v = i))"

theorem P12_PAL_no_persistente:
  assumes A: "A \<subseteq> {..<N}" and pers: "\<forall>w\<in>A. sorpresa_PAL N A w"
  shows "A = {}"
proof (rule ccontr)
  assume ne: "A \<noteq> {}"
  have fin: "finite A" using A by (rule finite_subset) simp
  define m where "m = Max A"
  have mA: "m \<in> A" unfolding m_def by (rule Max_in[OF fin ne])
  have mx: "v \<le> m" if "v \<in> A" for v unfolding m_def by (rule Max_ge[OF fin that])
  have "m < N" using mA A by blast
  moreover have "no_antes m m" unfolding no_antes_def by simp
  ultimately have "\<not> sabe (tras A (no_antes m)) (\<lambda>v. v = m)"
    using pers mA unfolding sorpresa_PAL_def by blast
  then obtain v where vA: "v \<in> A" and vn: "no_antes m v" and "v \<noteq> m"
    unfolding sabe_def tras_def by blast
  with mx[OF vA] have "v < m" by simp
  with vn show False unfolding no_antes_def by blast
qed

text \<open>Misma pieza en la forma literal de Lean (ningún día está en A).\<close>

corollary P12_PAL_forma_Lean:
  assumes "\<forall>w<N. A w \<longrightarrow> sorpresa_PAL N {v. v < N \<and> A v} w"
  shows "\<forall>w<N. \<not> A w"
proof -
  have "{v. v < N \<and> A v} = {}"
    by (rule P12_PAL_no_persistente[of _ N]) (use assms in auto)
  then show ?thesis by blast
qed

end
