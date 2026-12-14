(*<*)
theory Optimizations
  imports Decidability
begin
(*>*)

text \<open>
\startpage
\appendix
\<close>

section \<open>Executable refinements\<close>

text \<open>
The decision theorem above is independent of the following shortcuts.
A separate code equation proves that using them preserves the answer.

\<close>

subsection \<open>A conserved quantity\<close>

text \<open>
For an atom $p$ define $w_p(q)=[p=q]$ and
$w_p(X\slsh dY)=w_p(X)-w_p(Y)$. A raised source $Y$ has weight
$w_p(X)-(w_p(X)-w_p(Y))=w_p(Y)$. Each binary rule adds the weights of
its premises, including when the two directions disagree. Induction
therefore yields
\[
    \Gamma\vdash_m S\quad\Longrightarrow\quad
    \sum_{C\ \mathrm{in}\ \Gamma} w_p(C)=w_p(S).
\]
The sum counts occurrences. A mismatch rejects the assignment. Agreement
alone cannot distinguish directions.

\<close>

subsection \<open>Why two words are special\<close>

text \<open>
For $|\Gamma|\le 2$, $V_1$ suffices even with crossing. A one-word proof
has only a lexical axiom and raisings. For a two-word application, a
raised primary functor can be eliminated by exchanging the active side,
strictly reducing the argument size. At a lexical functor the result and
argument are subcategories.

In a two-word composition, suppose the immediate result $X\slsh e Z$
belongs to $V_0$. If the secondary $Y\slsh e Z$ is lexical, then $Y\in V_0$.
Otherwise its last raising forces $Z=Y\slsh{\bar e} U$, again recovering
$Y$. Thus both child labels belong to $V_1$. Any final raisings can be
peeled first, since their sources are subcategories of the goal.
Consequently the implementation searches $V_1$ first in $\BX$ and needs
the depth search only after failure on at least three leaves.
\<close>

(*<*)
lemma single_leaf:
  assumes "g \<turnstile>\<^bsub>m\<^esub> c" "length g \<le> 1"
  shows "\<exists>a. g = [a] \<and> a \<preceq>\<^bsub>T\<^esub> c"
  using erase_raising_blocks[OF assms(1)] assms(2)
proof cases
  case leaf
  then show ?thesis by blast
next
  case (fork l a r b p)
  have "0 < length l" "0 < length r" using fork nonempty_span by blast+
  then show ?thesis using fork assms(2) by (simp only: length_append; arith)
qed

lemma short_children:
  assumes "l \<turnstile>\<^bsub>m\<^esub> a" "r \<turnstile>\<^bsub>m\<^esub> b" "length (concatenate d l r) \<le> 2"
  shows "(\<exists>x. l = [x] \<and> x \<preceq>\<^bsub>T\<^esub> a) \<and> (\<exists>y. r = [y] \<and> y \<preceq>\<^bsub>T\<^esub> b)"
proof -
  have "0 < length l" "0 < length r"
    using nonempty_span[OF erase_raising_blocks[OF assms(1)]] nonempty_span[OF erase_raising_blocks[OF assms(2)]] by auto
  then show ?thesis using assms(3)
    by (intro conjI single_leaf[OF assms(1)] single_leaf[OF assms(2)]) (simp only: concatenate_length; arith)+
qed

lemma two_leaf_application:
  assumes "subformula_closed V" "V \<subseteq> W" "a \<in> V" "b \<in> V"
    "a \<preceq>\<^bsub>T\<^esub> (Slash d x y)" "b \<preceq>\<^bsub>T\<^esub> y"
  shows "(concatenate d [a] [b]) \<turnstile>\<^bsub>m,W\<^esub> x"
  using assms(3-6)
proof (induction "size y" arbitrary: a b d y rule: less_induct)
  case less
  from less.prems(3) show ?case
  proof cases
    case refl
    then have f: "Slash d x y \<in> V" using less.prems by simp
    have "[a] \<turnstile>\<^bsub>m,W\<^esub> (Slash d x y)" using f less.prems assms(2) by (auto intro: bounded_derivation.leaf)
    moreover have "[b] \<turnstile>\<^bsub>m,W\<^esub> y" using slash_components[OF assms(1) f] less.prems assms(2) by (auto intro: bounded_derivation.leaf)
    ultimately show ?thesis using bounded_application slash_components[OF assms(1) f] assms(2) by blast
  next
    case (more z)
    then have r: "b \<preceq>\<^bsub>T\<^esub> (Slash (opposite d) x z)" using less.prems(4) by simp
    have lt: "size z < size y" using more by simp
    show ?thesis using less.hyps[OF lt less.prems(2,1) r] more by (simp add: concatenate_swap)
  qed
qed

lemma raising_result:
  "a \<preceq>\<^bsub>T\<^esub> (Slash d x y) \<Longrightarrow> a \<in> V \<Longrightarrow> y \<in> V \<Longrightarrow> subformula_closed V \<Longrightarrow> x \<in> V"
  by (cases rule: raises.cases) (auto dest: slash_components)

lemma two_leaf_bound:
  assumes "g \<turnstile>\<^bsub>m\<^esub> c" "length g \<le> 2" "set g \<subseteq> V" "c \<in> V" "subformula_closed (V)"
  shows "g \<turnstile>\<^bsub>m,(slash_closure V)\<^esub> c"
  using assms(1-4)
proof (induction rule: derives.induct)
  case ax
  then show ?case by (auto intro: bounded_derivation.leaf raises.refl closure_contains)
next
  case (up g y d x)
  have "y \<in> V" using up.prems(3) assms(5) by (meson slash_components)
  then show ?case using up by (auto intro: bounded_raising closure_contains)
next
  case (app l d x y r)
  obtain a b where ab: "l = [a]" "r = [b]" "a \<preceq>\<^bsub>T\<^esub> (Slash d x y)" "b \<preceq>\<^bsub>T\<^esub> y"
    using short_children[OF app.hyps app.prems(1)] by blast
  have "a \<in> V" "b \<in> V" using ab app.prems(2) by auto
  then show ?case unfolding ab(1,2)
    by (rule two_leaf_application[OF assms(5) _ _ _ ab(3,4), rotated]) (auto intro: closure_contains)
next
  case (comp d e l x y r z)
  obtain a b where ab: "l = [a]" "r = [b]" "a \<preceq>\<^bsub>T\<^esub> (Slash d x y)" "b \<preceq>\<^bsub>T\<^esub> (Slash e y z)"
    using short_children[OF comp.hyps(2,3) comp.prems(1)] by blast
  have xz: "x \<in> V \<and> z \<in> V" by (rule slash_components[OF assms(5) comp.prems(3)])
  have "b \<in> V" using ab comp.prems(2) by auto
  then have y: "y \<in> V" using raising_result[OF ab(4) _ _ assms(5)] xz by blast
  show ?case unfolding ab(1,2)
    by (rule bounded_composition[OF comp.hyps(1), where y=y])
       (use ab xz y comp.prems(3) in \<open>auto intro: bounded_derivation.leaf closure_slash closure_contains\<close>)
qed

lemma short_input_iff: "length g \<le> 2 \<Longrightarrow> subformula_search TBX g c \<longleftrightarrow> g \<turnstile>\<^bsub>TBX\<^esub> c"
  unfolding subformula_search_iff local_vocabulary_def
  using two_leaf_bound[of TBX g c "vocabulary g c"] vocabulary_inputs[of c g] vocabulary_closed[of g c]
  by (auto intro: forget_bound)

fun weight :: "'a \<Rightarrow> 'a category \<Rightarrow> int" where
  "weight p (Atom a) = (if p = a then 1 else 0)"
| "weight p (Slash d x y) = weight p x - weight p y"

lemma weight_conservation:
  "g \<turnstile>\<^bsub>m\<^esub> c \<Longrightarrow> sum_list (map (weight p) g) = weight p c"
  by (induction rule: derives.induct) (auto simp: concatenate_def)

definition balanced where
  "balanced g c \<longleftrightarrow> (\<forall>p\<in>set (enumerate_atoms g c). sum_list (map (weight p) g) = weight p c)"

lemma optimized_decision [code]:
  "decide m \<Gamma> S \<longleftrightarrow> balanced \<Gamma> S \<and>
    (subformula_search m \<Gamma> S \<or> (m = TBX \<and> length \<Gamma> > 2 \<and> depth_bounded_search m \<Gamma> S))"
proof
  assume "decide m \<Gamma> S"
  then have d: "\<Gamma> \<turnstile>\<^bsub>m\<^esub> S" by (rule decide_iff[THEN iffD1])
  have b: "balanced \<Gamma> S" unfolding balanced_def using weight_conservation[OF d] by blast
  have "m \<noteq> TBX \<Longrightarrow> subformula_search m \<Gamma> S" using local_vocabulary_iff d subformula_search_iff by blast
  moreover have "m = TBX \<Longrightarrow> length \<Gamma> \<le> 2 \<Longrightarrow> subformula_search m \<Gamma> S" using short_input_iff d by blast
  ultimately show "balanced \<Gamma> S \<and>
    (subformula_search m \<Gamma> S \<or> (m = TBX \<and> length \<Gamma> > 2 \<and> depth_bounded_search m \<Gamma> S))"
    using d b unfolding depth_bounded_search_iff by force
next
  assume "balanced \<Gamma> S \<and>
    (subformula_search m \<Gamma> S \<or> (m = TBX \<and> length \<Gamma> > 2 \<and> depth_bounded_search m \<Gamma> S))"
  then show "decide m \<Gamma> S" unfolding decide_iff subformula_search_iff depth_bounded_search_iff
    using forget_bound by blast
qed

end
(*>*)
