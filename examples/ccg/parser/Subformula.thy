(*<*)
theory Subformula
  imports Normalization
begin

(*>*)

subsection \<open>Recovering the middle component\<close>

text \<open>
For a normal proof with conclusion in $V_0$, we claim that all exposed
labels lie in $V_0$ for $\T$ and in $V_1$ for $\B$. Prove this simultaneously
with a stronger assertion for $\B$. If the result is $X\slsh dY$ and
$Y\in V_0$, then $X\in V_0$ and the proof can be bounded by $V_1$.

For a lexical or application result, use subcategory closure. For a raised
result the argument is $X\slsh{\bar d}U$, so membership of that argument
recovers both $X$ and the source $U$. For a composition ending in
$X\slsh dZ$, start from $Z\in V_0$. The secondary premise recovers $Y$ and
the primary premise then recovers $X$. Every intermediate slash has
both children in $V_0$. This induction works with either association.
\<close>

(*<*)
abbreviation conclusion_property where
  "conclusion_property m V W \<Gamma> C \<equiv> (C \<in> V \<longrightarrow> \<Gamma> \<turnstile>\<^bsub>m,W\<^esub> C)"

abbreviation spine_property where
  "spine_property m V W \<Gamma> C \<equiv>
    (\<forall>d x y. C = Slash d x y \<longrightarrow> m = TB \<longrightarrow> y \<in> V \<longrightarrow> x \<in> V \<and> \<Gamma> \<turnstile>\<^bsub>m,W\<^esub> C)"

lemma normal_derivation_bound:
  assumes n: "normal_derivation m V \<Gamma> C i" and sub: "subformula_closed V" and inc: "V \<subseteq> W"
    and ext: "\<And>d x y. m = TB \<Longrightarrow> x \<in> V \<Longrightarrow> y \<in> V \<Longrightarrow> Slash d x y \<in> W"
  shows "conclusion_property m V W \<Gamma> C \<and> spine_property m V W \<Gamma> C"
proof -
  interpret base: closed_vocabulary V by (rule as_vocabulary[OF sub])
  note children = base.components
  from n show ?thesis
  proof (induction rule: normal_derivation.induct)
    case (lex x)
    have "[x] \<turnstile>\<^bsub>m,W\<^esub> x" using lex inc by (auto intro: bounded_derivation.leaf raises.refl)
    then show ?case using lex children by blast
  next
    case (application l d x y i r j)
    have "(concatenate d l r) \<turnstile>\<^bsub>m,W\<^esub> x"
      using application children[OF application.hyps(3)] inc by (meson bounded_application subsetD)
    then show ?case using application.hyps(4) children by blast
  next
    case (lift \<Gamma> y i d x)
    have tr: "Slash (opposite d) x y \<in> V \<Longrightarrow> raise_to d x y \<in> W \<Longrightarrow> \<Gamma> \<turnstile>\<^bsub>m,W\<^esub> (raise_to d x y)"
      using lift.IH children by (meson bounded_raising)
    show ?case using inc tr children[where d=d and X=x and Y="Slash (opposite d) x y"]
      children[where d="opposite d" and X=x and Y=y]
      ext[where d=d and x=x and y="Slash (opposite d) x y"] by (auto; blast)
  next
    case (harmonic l d x y i r z j)
    have main: "z \<in> V \<Longrightarrow> x \<in> V \<and> (concatenate d l r) \<turnstile>\<^bsub>m,W\<^esub> (Slash d x z)"
    proof -
      assume "z \<in> V"
      then have r: "y \<in> V \<and> r \<turnstile>\<^bsub>m,W\<^esub> (Slash d y z)" using harmonic by blast
      then have l: "x \<in> V \<and> l \<turnstile>\<^bsub>m,W\<^esub> (Slash d x y)" using harmonic by blast
      show ?thesis using bounded_composition[of m d d W l x y r z] harmonic.hyps(1) ext l r \<open>z \<in> V\<close>
        by (auto simp: composition_allowed_def)
    qed
    then show ?case using children[where d=d and X=x and Y=z] by auto
  qed
qed

lemmas conclusion_bound = normal_derivation_bound[THEN conjunct1, rule_format]
lemmas harmonic_spine_bound = normal_derivation_bound[THEN conjunct2, rule_format]

definition local_vocabulary where "local_vocabulary m v = (if m = T then v else slash_closure v)"

theorem local_vocabulary_iff:
  assumes "m \<noteq> TBX"
  shows "\<Gamma> \<turnstile>\<^bsub>m,(local_vocabulary m (vocabulary \<Gamma> C))\<^esub> C \<longleftrightarrow> \<Gamma> \<turnstile>\<^bsub>m\<^esub> C"
proof (rule iffI[rotated])
  assume "\<Gamma> \<turnstile>\<^bsub>m\<^esub> C"
  let ?V = "vocabulary \<Gamma> C"
  let ?W = "local_vocabulary m (vocabulary \<Gamma> C)"
  obtain i where n: "normal_derivation m ?V \<Gamma> C i"
    using normalize[OF \<open>\<Gamma> \<turnstile>\<^bsub>m\<^esub> C\<close> assms vocabulary_closed[of \<Gamma> C]] vocabulary_inputs[of C \<Gamma>] by auto
  have inc: "?V \<subseteq> ?W" by (auto simp: local_vocabulary_def intro: closure_contains)
  have ext: "\<And>d x y. m = TB \<Longrightarrow> x \<in> ?V \<Longrightarrow> y \<in> ?V \<Longrightarrow> Slash d x y \<in> ?W"
    by (auto simp: local_vocabulary_def intro: closure_slash)
  show "\<Gamma> \<turnstile>\<^bsub>m,?W\<^esub> C"
    using normal_derivation_bound[OF n vocabulary_closed inc ext] vocabulary_inputs[of C \<Gamma>] by auto
next
  show "\<Gamma> \<turnstile>\<^bsub>m,(local_vocabulary m (vocabulary \<Gamma> C))\<^esub> C \<Longrightarrow> \<Gamma> \<turnstile>\<^bsub>m\<^esub> C" by (rule forget_bound)
qed

theorem subformula_property:
  "\<Gamma> \<turnstile>\<^bsub>T\<^esub> S \<longleftrightarrow> \<Gamma> \<turnstile>\<^bsub>T,V\<^sub>0 \<Gamma> S\<^esub> S"
  using local_vocabulary_iff[of T \<Gamma> S] by (simp add: local_vocabulary_def)

theorem harmonic_vocabulary:
  "\<Gamma> \<turnstile>\<^bsub>TB\<^esub> S \<longleftrightarrow> \<Gamma> \<turnstile>\<^bsub>TB,V\<^sub>1 \<Gamma> S\<^esub> S"
  using local_vocabulary_iff[of TB \<Gamma> S] by (simp add: local_vocabulary_def)
(*>*)

text \<open>
\begin{theorem}[Subformula property]
$\Gamma\vdash_{\T}S\ \Longleftrightarrow\ \Gamma\vdash_{\T,V_0}S$.
\end{theorem}
\begin{theorem}[One-step closure]
$\Gamma\vdash_{\B}S\ \Longleftrightarrow\ \Gamma\vdash_{\B,V_1}S$.
\end{theorem}
Both follow by taking $S\in V_0$ above. The converse forgets the bound.
\<close>

(*<*)
end
(*>*)
