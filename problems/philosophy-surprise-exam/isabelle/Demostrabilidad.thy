theory Demostrabilidad
  imports Main
begin

text \<open>Réplica F7. Bloque 4: autorreferencia y demostrabilidad (piezas 6, 7 y 8).
  Fórmulas con un operador Pr; cálculo de deducción natural clásico con reglas activables,
  como en Lean. Método propio: se demuestra que el cálculo es COMPLETO para tautologías
  (átomos y fórmulas Pr como letras) y las derivaciones se obtienen por consecuencia
  tautológica, no construyendo árboles a mano.\<close>

datatype fm = Bot | At nat | Imp fm fm | Pr fm

abbreviation neg :: "fm \<Rightarrow> fm" where "neg p \<equiv> Imp p Bot"
abbreviation conj :: "fm \<Rightarrow> fm \<Rightarrow> fm" where "conj p q \<equiv> neg (Imp p (neg q))"
abbreviation disj :: "fm \<Rightarrow> fm \<Rightarrow> fm" where "disj p q \<equiv> Imp (neg p) q"
abbreviation iff :: "fm \<Rightarrow> fm \<Rightarrow> fm" where "iff p q \<equiv> conj (Imp p q) (Imp q p)"

fun conjl :: "fm list \<Rightarrow> fm" where
  "conjl [] = neg Bot"
| "conjl (p # ps) = conj p (conjl ps)"

fun disjl :: "fm list \<Rightarrow> fm" where
  "disjl [] = Bot"
| "disjl (p # ps) = disj p (disjl ps)"

datatype regla = R1 | RK | R4 | RLob | RT

inductive prov :: "fm set \<Rightarrow> regla set \<Rightarrow> fm set \<Rightarrow> fm \<Rightarrow> bool"
  for Ax :: "fm set" and R :: "regla set" where
  hyp: "p \<in> H \<Longrightarrow> prov Ax R H p"
| ax: "p \<in> Ax \<Longrightarrow> prov Ax R H p"
| impI: "prov Ax R (insert p H) q \<Longrightarrow> prov Ax R H (Imp p q)"
| impE: "prov Ax R H (Imp p q) \<Longrightarrow> prov Ax R H p \<Longrightarrow> prov Ax R H q"
| botE: "prov Ax R H Bot \<Longrightarrow> prov Ax R H p"
| dne: "prov Ax R H (neg (neg p)) \<Longrightarrow> prov Ax R H p"
| r1: "R1 \<in> R \<Longrightarrow> prov Ax R {} p \<Longrightarrow> prov Ax R H (Pr p)"
| k: "RK \<in> R \<Longrightarrow> prov Ax R H (Imp (Pr (Imp p q)) (Imp (Pr p) (Pr q)))"
| four: "R4 \<in> R \<Longrightarrow> prov Ax R H (Imp (Pr p) (Pr (Pr p)))"
| lob: "RLob \<in> R \<Longrightarrow> prov Ax R H (Imp (Pr (Imp (Pr p) p)) (Pr p))"
| tt: "RT \<in> R \<Longrightarrow> prov Ax R H (Imp (Pr p) p)"

lemma weaken: "prov Ax R H p \<Longrightarrow> H \<subseteq> H' \<Longrightarrow> prov Ax R H' p"
proof (induction arbitrary: H' rule: prov.induct)
  case (hyp p H) then show ?case by (blast intro: prov.hyp)
next
  case (ax p H) then show ?case by (blast intro: prov.ax)
next
  case (impI p H q)
  have "insert p H \<subseteq> insert p H'" using impI.prems by blast
  then show ?case by (rule prov.impI[OF impI.IH])
next
  case (impE H p q)
  show ?case by (rule prov.impE[OF impE.IH(1)[OF impE.prems] impE.IH(2)[OF impE.prems]])
next
  case (botE H p)
  show ?case by (rule prov.botE[OF botE.IH[OF botE.prems]])
next
  case (dne H p)
  show ?case by (rule prov.dne[OF dne.IH[OF dne.prems]])
next
  case (r1 p H)
  show ?case by (rule prov.r1[OF r1.hyps(1) r1.hyps(2)])
next
  case (k H p q) then show ?case by (blast intro: prov.k)
next
  case (four H p) then show ?case by (blast intro: prov.four)
next
  case (lob H p) then show ?case by (blast intro: prov.lob)
next
  case (tt H p) then show ?case by (blast intro: prov.tt)
qed

subsection \<open>Completitud para tautologías (argumento de Kalmár)\<close>

fun tv :: "(fm \<Rightarrow> bool) \<Rightarrow> fm \<Rightarrow> bool" where
  "tv v Bot = False"
| "tv v (At n) = v (At n)"
| "tv v (Imp p q) = (tv v p \<longrightarrow> tv v q)"
| "tv v (Pr p) = v (Pr p)"

fun letras :: "fm \<Rightarrow> fm set" where
  "letras Bot = {}"
| "letras (At n) = {At n}"
| "letras (Imp p q) = letras p \<union> letras q"
| "letras (Pr p) = {Pr p}"

definition lit :: "(fm \<Rightarrow> bool) \<Rightarrow> fm \<Rightarrow> fm" where
  "lit v p = (if v p then p else neg p)"

lemma finite_letras: "finite (letras p)"
  by (induction p) auto

lemma por_casos:
  assumes a: "prov Ax R (insert p H) q" and b: "prov Ax R (insert (neg p) H) q"
  shows "prov Ax R H q"
proof -
  let ?H = "insert (neg q) H"
  have pq: "prov Ax R ?H (Imp p q)"
    by (rule weaken[OF prov.impI[OF a]]) blast
  have nq: "prov Ax R ?H (Imp (neg p) q)"
    by (rule weaken[OF prov.impI[OF b]]) blast
  have np: "prov Ax R ?H (neg p)"
  proof (rule prov.impI)
    have "prov Ax R (insert p ?H) (Imp p q)" by (rule weaken[OF pq]) blast
    moreover have "prov Ax R (insert p ?H) p" by (rule prov.hyp) blast
    ultimately have "prov Ax R (insert p ?H) q" by (rule prov.impE)
    moreover have "prov Ax R (insert p ?H) (neg q)" by (rule prov.hyp) blast
    ultimately show "prov Ax R (insert p ?H) Bot" using prov.impE by blast
  qed
  have "prov Ax R ?H q" by (rule prov.impE[OF nq np])
  moreover have "prov Ax R ?H (neg q)" by (rule prov.hyp) blast
  ultimately have "prov Ax R ?H Bot" using prov.impE by blast
  then show ?thesis by (rule prov.dne[OF prov.impI])
qed

lemma kalmar:
  "letras p \<subseteq> P \<Longrightarrow> prov Ax R (lit v ` P) (if tv v p then p else neg p)"
proof (induction p)
  case Bot
  have "prov Ax R (lit v ` P) (neg Bot)"
    by (rule prov.impI, rule prov.hyp) blast
  then show ?case by simp
next
  case (At n)
  then have "lit v (At n) \<in> lit v ` P" by auto
  then have "prov Ax R (lit v ` P) (lit v (At n))" by (rule prov.hyp)
  then show ?case by (simp add: lit_def split: if_splits)
next
  case (Pr q)
  then have "lit v (Pr q) \<in> lit v ` P" by auto
  then have "prov Ax R (lit v ` P) (lit v (Pr q))" by (rule prov.hyp)
  then show ?case by (simp add: lit_def split: if_splits)
next
  case (Imp p q)
  let ?H = "lit v ` P"
  have ip: "prov Ax R ?H (if tv v p then p else neg p)"
    and iq: "prov Ax R ?H (if tv v q then q else neg q)"
    using Imp by auto
  consider (a) "\<not> tv v p" | (b) "tv v q" | (c) "tv v p" "\<not> tv v q" by blast
  then show ?case
  proof cases
    case a
    then have "prov Ax R ?H (neg p)" using ip by simp
    then have "prov Ax R (insert p ?H) (neg p)" by (rule weaken) blast
    moreover have "prov Ax R (insert p ?H) p" by (rule prov.hyp) blast
    ultimately have "prov Ax R (insert p ?H) Bot" by (rule prov.impE)
    then have "prov Ax R ?H (Imp p q)" by (rule prov.impI[OF prov.botE])
    then show ?thesis using a by simp
  next
    case b
    then have "prov Ax R ?H q" using iq by simp
    then have "prov Ax R (insert p ?H) q" by (rule weaken) blast
    then have "prov Ax R ?H (Imp p q)" by (rule prov.impI)
    then show ?thesis using b by simp
  next
    case c
    let ?J = "insert (Imp p q) ?H"
    have "prov Ax R ?H p" using ip c by simp
    then have "prov Ax R ?J p" by (rule weaken) blast
    moreover have "prov Ax R ?J (Imp p q)" by (rule prov.hyp) blast
    ultimately have q: "prov Ax R ?J q" using prov.impE by blast
    have "prov Ax R ?H (neg q)" using iq c by simp
    then have "prov Ax R ?J (neg q)" by (rule weaken) blast
    then have "prov Ax R ?J Bot" using q by (rule prov.impE)
    then have "prov Ax R ?H (neg (Imp p q))" by (rule prov.impI)
    then show ?thesis using c by simp
  qed
qed

lemma elimina_letras:
  "finite P \<Longrightarrow> (\<And>v. prov Ax R (lit v ` P) q) \<Longrightarrow> prov Ax R {} q"
proof (induction P rule: finite_induct)
  case empty
  then show ?case by simp
next
  case (insert p P)
  have "prov Ax R (lit v ` P) q" for v
  proof (rule por_casos[of _ _ p])
    have eq: "lit (v(p := b)) ` P = lit v ` P" for b
      by (rule image_cong) (use insert.hyps in \<open>auto simp: lit_def\<close>)
    have "prov Ax R (lit (v(p := True)) ` insert p P) q" by (rule insert.prems)
    moreover have "lit (v(p := True)) p = p" by (simp add: lit_def)
    ultimately show "prov Ax R (insert p (lit v ` P)) q" by (simp only: image_insert eq)
    have "prov Ax R (lit (v(p := False)) ` insert p P) q" by (rule insert.prems)
    moreover have "lit (v(p := False)) p = neg p" by (simp add: lit_def)
    ultimately show "prov Ax R (insert (neg p) (lit v ` P)) q" by (simp only: image_insert eq)
  qed
  then show ?case by (rule insert.IH)
qed

lemma tautologia:
  assumes "\<And>v. tv v p"
  shows "prov Ax R H p"
proof -
  have "prov Ax R (lit v ` letras p) p" for v
    using kalmar[of p "letras p" Ax R v] assms by simp
  then have "prov Ax R {} p" by (rule elimina_letras[OF finite_letras])
  then show ?thesis by (rule weaken) simp
qed

lemma consecuencia:
  "finite F \<Longrightarrow> (\<forall>p\<in>F. prov Ax R H p) \<Longrightarrow> (\<And>v. (\<forall>p\<in>F. tv v p) \<Longrightarrow> tv v q) \<Longrightarrow> prov Ax R H q"
proof (induction F arbitrary: q rule: finite_induct)
  case empty
  then show ?case by (intro tautologia) simp
next
  case (insert p F)
  have "prov Ax R H (Imp p q)"
  proof (rule insert.IH)
    show "\<forall>p\<in>F. prov Ax R H p" using insert.prems(1) by blast
    show "tv v (Imp p q)" if "\<forall>p\<in>F. tv v p" for v
      using that insert.prems(2)[of v] by simp
  qed
  moreover have "prov Ax R H p" using insert.prems(1) by blast
  ultimately show ?case by (rule prov.impE)
qed

lemma tv_conjl [simp]: "tv v (conjl ps) \<longleftrightarrow> (\<forall>p\<in>set ps. tv v p)"
  by (induction ps) auto

lemma tv_disjl [simp]: "tv v (disjl ps) \<longleftrightarrow> (\<exists>p\<in>set ps. tv v p)"
  by (induction ps) auto

subsection \<open>Fórmulas de los días\<close>

definition na :: "nat \<Rightarrow> fm" where
  "na d = conjl (map (\<lambda>j. neg (At j)) [0..<d])"

definition uno :: "nat \<Rightarrow> fm" where
  "uno N = conj (disjl (map At [0..<N]))
     (conjl (map (\<lambda>d. Imp (At d) (conjl (map (\<lambda>j. neg (At j)) (filter (\<lambda>j. j \<noteq> d) [0..<N])))) [0..<N]))"

lemma ballN: "(\<forall>x\<in>{0..<N}. P x) \<longleftrightarrow> (\<forall>x<N. P x)" for N :: nat
  by (simp add: Ball_def)

lemma bexN: "(\<exists>x\<in>{0..<N}. P x) \<longleftrightarrow> (\<exists>x<N. P x)" for N :: nat
  by (simp add: Bex_def)

lemma tv_iff: "tv v (iff p q) \<longleftrightarrow> (tv v p \<longleftrightarrow> tv v q)"
  by (cases "tv v p"; cases "tv v q"; simp)

lemma tv_na [simp]: "tv v (na d) \<longleftrightarrow> (\<forall>j<d. \<not> v (At j))"
  unfolding na_def by (simp add: ballN)

lemma tv_uno:
  "tv v (uno N) \<longleftrightarrow> (\<exists>d<N. v (At d)) \<and> (\<forall>d<N. v (At d) \<longrightarrow> (\<forall>j<N. j \<noteq> d \<longrightarrow> \<not> v (At j)))"
  unfolding uno_def by (simp add: ballN bexN; blast)

subsection \<open>Pieza 6 (H1b): solo R1 y la diagonal\<close>

definition anuncioFB :: "nat \<Rightarrow> fm \<Rightarrow> fm" where
  "anuncioFB N S = conj (uno N)
     (conjl (map (\<lambda>d. Imp (At d) (neg (Pr (Imp (conj S (na d)) (At d))))) [0..<N]))"

definition diagFB :: "nat \<Rightarrow> fm \<Rightarrow> fm" where
  "diagFB N S = iff S (anuncioFB N S)"

lemma tv_anuncioFB:
  "tv v (anuncioFB N S) \<longleftrightarrow> tv v (uno N) \<and>
     (\<forall>d<N. v (At d) \<longrightarrow> \<not> v (Pr (Imp (conj S (na d)) (At d))))"
  unfolding anuncioFB_def by (simp add: ballN del: tv_na; blast)

lemma tv_diagFB:
  "tv v (diagFB N S) \<longleftrightarrow> (tv v S \<longleftrightarrow> tv v (uno N) \<and>
     (\<forall>d<N. v (At d) \<longrightarrow> \<not> v (Pr (Imp (conj S (na d)) (At d)))))"
  unfolding diagFB_def by (simp only: tv_iff tv_anuncioFB)

lemma H1b_descarta:
  assumes "d < N"
  shows "prov {diagFB N S} {R1} {} (Imp S (neg (At d)))"
  using assms
proof (induction "N - d" arbitrary: d rule: less_induct)
  case less
  let ?P = "prov {diagFB N S} {R1} {}"
  let ?F = "insert (diagFB N S) ((\<lambda>e. Imp S (neg (At e))) ` {d<..<N})"
  have fin: "finite ?F" by simp
  have ax: "?P (diagFB N S)" by (rule prov.ax) simp
  have "?P (Imp S (neg (At e)))" if "d < e" "e < N" for e
    using less.hyps[of e] that by simp
  with ax have F: "\<forall>p\<in>?F. ?P p" by auto
  let ?q = "Imp (conj S (na d)) (At d)"
  have "?P ?q"
  proof (rule consecuencia[OF fin F])
    fix v assume F: "\<forall>p\<in>?F. tv v p"
    then have dg: "tv v (diagFB N S)" by blast
    have post: "\<not> v (At e)" if "tv v S" "d < e" "e < N" for e
    proof -
      have "tv v (Imp S (neg (At e)))" using F that(2,3) by auto
      with that(1) show ?thesis by simp
    qed
    show "tv v ?q"
    proof -
      { assume S: "tv v S" and ant: "\<forall>j<d. \<not> v (At j)"
        from dg S obtain e where e: "e < N" "v (At e)"
          unfolding tv_diagFB tv_uno by blast
        have "\<not> e < d" using ant e(2) by blast
        moreover have "\<not> d < e" using post[OF S] e by blast
        ultimately have "e = d" by simp
        with e(2) have "v (At d)" by simp }
      then show ?thesis by simp
    qed
  qed
  then have pr: "?P (Pr ?q)" by (rule prov.r1[rotated]) simp
  have fin2: "finite {diagFB N S, Pr ?q}" by simp
  have F2: "\<forall>p\<in>{diagFB N S, Pr ?q}. ?P p" using ax pr by blast
  show ?case
  proof (rule consecuencia[OF fin2 F2])
    fix v assume a: "\<forall>p\<in>{diagFB N S, Pr ?q}. tv v p"
    then have "tv v (diagFB N S)" and "v (Pr ?q)" by simp_all
    then have "tv v S \<longrightarrow> \<not> v (At d)"
      using less.prems unfolding tv_diagFB by blast
    then show "tv v (Imp S (neg (At d)))" by simp
  qed
qed

theorem P6_H1b:
  assumes "1 \<le> N"
  shows "prov {diagFB N S} {R1} {} (neg S)"
proof -
  let ?P = "prov {diagFB N S} {R1} {}"
  let ?F = "insert (diagFB N S) ((\<lambda>e. Imp S (neg (At e))) ` {..<N})"
  have fin: "finite ?F" by simp
  have ax: "?P (diagFB N S)" by (rule prov.ax) simp
  have F: "\<forall>p\<in>?F. ?P p" using ax H1b_descarta by auto
  show ?thesis
  proof (rule consecuencia[OF fin F])
    fix v assume F: "\<forall>p\<in>?F. tv v p"
    then have dg: "tv v (diagFB N S)" by blast
    have no: "\<not> v (At e)" if "tv v S" "e < N" for e
    proof -
      have "tv v (Imp S (neg (At e)))" using F that(2) by auto
      with that(1) show ?thesis by simp
    qed
    have "\<not> tv v S" using dg no unfolding tv_diagFB tv_uno by blast
    then show "tv v (neg S)" by simp
  qed
qed

subsection \<open>Pieza 7: D5 + T + R1\<close>

definition diagD5 :: fm where
  "diagD5 = iff (At 0) (Pr (neg (At 0)))"

lemma tv_D5: "tv v diagD5 \<longleftrightarrow> (v (At 0) \<longleftrightarrow> v (Pr (neg (At 0))))"
  unfolding diagD5_def tv_iff by (simp only: tv.simps)

theorem P7_D5_T_R1: "prov {diagD5} {R1, RT} {} Bot"
proof -
  let ?P = "prov {diagD5} {R1, RT} {}"
  let ?n = "neg (At 0)"
  have ax: "?P diagD5" by (rule prov.ax) simp
  have t: "?P (Imp (Pr ?n) ?n)" by (rule prov.tt) simp
  have n: "?P ?n"
  proof (rule consecuencia[of "{diagD5, Imp (Pr ?n) ?n}"])
    show "finite {diagD5, Imp (Pr ?n) ?n}" by simp
    show "\<forall>p\<in>{diagD5, Imp (Pr ?n) ?n}. ?P p" using ax t by blast
    fix v assume a: "\<forall>p\<in>{diagD5, Imp (Pr ?n) ?n}. tv v p"
    then have "tv v diagD5" and "tv v (Imp (Pr ?n) ?n)" by blast+
    then show "tv v ?n" unfolding tv_D5 tv.simps by blast
  qed
  have pn: "?P (Pr ?n)" by (rule prov.r1[OF _ n]) simp
  show ?thesis
  proof (rule consecuencia[of "{diagD5, ?n, Pr ?n}"])
    show "finite {diagD5, ?n, Pr ?n}" by simp
    show "\<forall>p\<in>{diagD5, ?n, Pr ?n}. ?P p" using ax n pn by blast
    fix v assume a: "\<forall>p\<in>{diagD5, ?n, Pr ?n}. tv v p"
    then have "tv v diagD5" and "tv v ?n" and "tv v (Pr ?n)" by blast+
    then show "tv v Bot" unfolding tv_D5 tv.simps by blast
  qed
qed

subsection \<open>Semántica de Kripke en el marco de dos mundos False → True\<close>

text \<open>Marco finito, transitivo e irreflexivo: valida GL (R1, K, 4 y Löb).\<close>

fun ev :: "(nat \<Rightarrow> bool \<Rightarrow> bool) \<Rightarrow> fm \<Rightarrow> bool \<Rightarrow> bool" where
  "ev V Bot w = False"
| "ev V (At n) w = V n w"
| "ev V (Imp p q) w = (ev V p w \<longrightarrow> ev V q w)"
| "ev V (Pr p) w = (\<forall>u. \<not> w \<and> u \<longrightarrow> ev V p u)"

lemma ev_Pr [simp]: "ev V (Pr p) w \<longleftrightarrow> (\<not> w \<longrightarrow> ev V p True)"
  by auto

declare ev.simps(4) [simp del]

lemma ev_conjl [simp]: "ev V (conjl ps) w \<longleftrightarrow> (\<forall>p\<in>set ps. ev V p w)"
  by (induction ps) auto

lemma ev_disjl [simp]: "ev V (disjl ps) w \<longleftrightarrow> (\<exists>p\<in>set ps. ev V p w)"
  by (induction ps) auto

lemma ev_iff: "ev V (iff p q) w \<longleftrightarrow> (ev V p w \<longleftrightarrow> ev V q w)"
  by (cases "ev V p w"; cases "ev V q w"; simp)

lemma ev_na [simp]: "ev V (na d) w \<longleftrightarrow> (\<forall>j<d. \<not> V j w)"
  unfolding na_def by (simp add: ballN)

lemma ev_uno:
  "ev V (uno N) w \<longleftrightarrow> (\<exists>d<N. V d w) \<and> (\<forall>d<N. V d w \<longrightarrow> (\<forall>j<N. j \<noteq> d \<longrightarrow> \<not> V j w))"
  unfolding uno_def by (simp add: ballN bexN; blast)

abbreviation GL :: "regla set" where "GL \<equiv> {R1, RK, R4, RLob}"

lemma correccion_GL:
  assumes "prov Ax R H p" and "R \<subseteq> GL" and "\<forall>a\<in>Ax. \<forall>w. ev V a w"
  shows "(\<forall>h\<in>H. ev V h w) \<longrightarrow> ev V p w"
  using assms(1)
proof (induction arbitrary: w rule: prov.induct)
  case (tt H p)
  then show ?case using assms(2) by auto
qed (use assms(3) in auto)

lemma no_demostrable:
  assumes "\<forall>a\<in>Ax. \<forall>w. ev V a w" and "R \<subseteq> GL" and "\<not> ev V p False"
  shows "\<not> prov Ax R {} p"
proof
  assume "prov Ax R {} p"
  from correccion_GL[OF this assms(2,1), of False] assms(3) show False by simp
qed

subsection \<open>Controles propios: los cálculos usados no son triviales\<close>

theorem C6_H1b_no_trivial: "\<exists>S. \<not> prov {diagFB N S} {R1} {} Bot"
proof
  let ?V = "\<lambda>(n::nat) (w::bool). False"
  have "\<forall>a\<in>{diagFB N (At N)}. \<forall>w. ev ?V a w"
    unfolding diagFB_def ev_iff anuncioFB_def by (simp add: ev_uno)
  then show "\<not> prov {diagFB N (At N)} {R1} {} Bot"
    by (rule no_demostrable) auto
qed

theorem C7_D5_sin_T_consistente: "\<not> prov {diagD5} GL {} Bot"
proof -
  let ?V = "\<lambda>(n::nat) (w::bool). w"
  have "\<forall>a\<in>{diagD5}. \<forall>w. ev ?V a w"
    unfolding diagD5_def ev_iff by simp
  then show ?thesis by (rule no_demostrable) auto
qed

subsection \<open>Pieza 8 (F6-KR): vale Con(T,S) y aun así m = N\<close>

definition PrS :: "fm \<Rightarrow> fm \<Rightarrow> fm" where
  "PrS S p = Pr (Imp S p)"

definition ConS :: "fm \<Rightarrow> fm" where
  "ConS S = neg (PrS S Bot)"

definition anuncioKR :: "nat \<Rightarrow> fm \<Rightarrow> fm" where
  "anuncioKR N S = conj (uno N) (conjl (map (\<lambda>i.
     Imp (conj (PrS S (Imp (na i) (At i)))
               (conjl (map (\<lambda>j. neg (PrS S (Imp (na i) (At j)))) (filter (\<lambda>j. j \<noteq> i) [0..<N]))))
         (neg (At i))) [0..<N]))"

definition diagKR :: "nat \<Rightarrow> fm \<Rightarrow> fm" where
  "diagKR N S = iff S (anuncioKR N S)"

lemma ev_anuncioKR:
  "ev V (anuncioKR N S) w \<longleftrightarrow> ev V (uno N) w \<and>
     (\<forall>i<N. ev V (PrS S (Imp (na i) (At i))) w
        \<and> (\<forall>j<N. j \<noteq> i \<longrightarrow> \<not> ev V (PrS S (Imp (na i) (At j))) w) \<longrightarrow> \<not> V i w)"
  unfolding anuncioKR_def by (simp add: ballN; blast?)

text \<open>En el mundo real (False) el examen cae el último día, N-1; en el otro (True), el día 0.
  La letra N es el propio anuncio S, verdadero en ambos.\<close>

definition V_KR :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool" where
  "V_KR N n w \<longleftrightarrow> n = N \<or> (\<not> w \<and> n = N - 1) \<or> (w \<and> n = 0)"

lemma V_KR_dia:
  assumes "2 \<le> N" "d < N"
  shows "V_KR N d w \<longleftrightarrow> (if w then d = 0 else d = N - 1)"
  using assms unfolding V_KR_def by auto

theorem P8_F6KR_contramodelo:
  assumes N: "2 \<le> N"
  shows "\<forall>w. ev (V_KR N) (diagKR N (At N)) w"
    and "ev (V_KR N) (At N) False"
    and "ev (V_KR N) (ConS (At N)) False"
    and "ev (V_KR N) (At (N - 1)) False"
    and "\<not> prov {diagKR N (At N)} GL {} (Imp (At N) (Imp (ConS (At N)) (neg (At (N - 1)))))"
proof -
  let ?V = "V_KR N"
  have S: "ev ?V (At N) w" for w by (simp add: V_KR_def)
  note dia = V_KR_dia[OF N]
  have uno: "ev ?V (uno N) w" for w
  proof -
    have "\<exists>d<N. ?V d w"
    proof (cases w)
      case True
      then have "?V 0 w" by (simp add: V_KR_def)
      then show ?thesis using N by (intro exI[of _ 0]) simp
    next
      case False
      then have "?V (N - 1) w" by (simp add: V_KR_def)
      then show ?thesis using N by (intro exI[of _ "N - 1"]) simp
    qed
    moreover have "\<forall>d<N. ?V d w \<longrightarrow> (\<forall>j<N. j \<noteq> d \<longrightarrow> \<not> ?V j w)"
      by (auto simp: dia split: if_splits)
    ultimately show ?thesis unfolding ev_uno by blast
  qed
  text \<open>Para el día i que de verdad ocurre siempre hay otro día j "demostrable" en vacío.\<close>
  have otro: "\<exists>j<N. j \<noteq> i \<and> ev ?V (PrS (At N) (Imp (na i) (At j))) w"
    if i: "i < N" and v: "?V i w" for i w
  proof (cases w)
    case True
    then have "i = 0" using v dia[OF i] by simp
    moreover have "ev ?V (PrS (At N) (Imp (na i) (At 1))) w"
      using True by (simp add: PrS_def)
    ultimately show ?thesis using N by (intro exI[of _ 1]) simp
  next
    case False
    then have i1: "i = N - 1" using v dia[OF i] by simp
    have "?V 0 True" by (simp add: V_KR_def)
    moreover have "0 < i" using i1 N by simp
    ultimately have "\<not> ev ?V (na i) True" by auto
    then have "ev ?V (PrS (At N) (Imp (na i) (At 0))) w"
      by (simp add: PrS_def del: ev_na)
    then show ?thesis using N i1 by (intro exI[of _ 0]) simp
  qed
  have "ev ?V (anuncioKR N (At N)) w" for w
    unfolding ev_anuncioKR using uno otro by blast
  then show dg: "\<forall>w. ev ?V (diagKR N (At N)) w"
    using S unfolding diagKR_def ev_iff by blast
  show s: "ev ?V (At N) False" by (rule S)
  show c: "ev ?V (ConS (At N)) False"
    using S[of True] by (simp add: ConS_def PrS_def)
  show m: "ev ?V (At (N - 1)) False" by (simp add: V_KR_def)
  have ax: "\<forall>a\<in>{diagKR N (At N)}. \<forall>w. ev ?V a w" using dg by blast
  show "\<not> prov {diagKR N (At N)} GL {} (Imp (At N) (Imp (ConS (At N)) (neg (At (N - 1)))))"
  proof (rule no_demostrable[OF ax])
    show "GL \<subseteq> GL" by (rule subset_refl)
    show "\<not> ev ?V (Imp (At N) (Imp (ConS (At N)) (neg (At (N - 1))))) False"
      using s c m by (simp only: ev.simps simp_thms)
  qed
qed

end
