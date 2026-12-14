(*<*)
theory Normalization
  imports Derivations
begin
(*>*)

text \<open>
\startpage
\<close>

section \<open>Normalization without crossing\<close>

text \<open>
A functor produced by raising may be applied immediately. With
$\mathcal D:Y$ and $\mathcal E:X\bs Y$, the detour
\[
 \rulepair{\dfrac{\mathcal D:Y}{X/(X\bs Y)}}{\mathcal E:X\bs Y}{X}
 \quad\rightsquigarrow\quad
 \rulepair{\mathcal D:Y}{\mathcal E:X\bs Y}{X}
\]
exchanges the active side and preserves the lexical order. Harmonic
composition admits a second contraction.
\[
 \rulepair{\rulepair{X/Y}{Y/Z}{X/Z}}{Z}{X}
 \quad\rightsquigarrow\quad
 \rulepair{X/Y}{\rulepair{Y/Z}{Z}{Y}}{X}.
\]
The backward cases reverse the order throughout.

\begin{lemma}[Admissibility of application]
For $m\in\{\T,\B\}$ every derivation can be rearranged so that each
application uses a primary functor in $V_0$.
\end{lemma}
\begin{proof}
Call a derivation satisfying this restriction normal. To combine two
normal premises, induct on their total number of raisings and compositions.
If the primary label lies in $V_0$, apply directly. Otherwise the primary
cannot end in a lexical axiom or an application, since both have conclusions
in $V_0$. A final raising permits the first contraction and reduces the
measure by one. A final composition permits the second. First combine
the secondary functor with the last argument, then combine the result
with the primary functor. The first call introduces no extra raising or
composition, so the measure for the second call is also strictly smaller.
Induction on the original derivation now normalizes all applications.
\end{proof}
\<close>

(*<*)
inductive normal_derivation :: "calculus \<Rightarrow> 'a category set \<Rightarrow> 'a category list \<Rightarrow> 'a category \<Rightarrow> nat \<Rightarrow> bool" for m V where
  lex: "X \<in> V \<Longrightarrow> normal_derivation m V [X] X 0"
| lift: "normal_derivation m V \<Gamma> Y i \<Longrightarrow> normal_derivation m V \<Gamma> (raise_to d X Y) (Suc i)"
| application: "normal_derivation m V \<Gamma> (Slash d X Y) i \<Longrightarrow> normal_derivation m V \<Delta> Y j \<Longrightarrow> Slash d X Y \<in> V \<Longrightarrow> X \<in> V \<Longrightarrow>
    normal_derivation m V (concatenate d \<Gamma> \<Delta>) X (i+j)"
| harmonic: "m = TB \<Longrightarrow> normal_derivation m V \<Gamma> (Slash d X Y) i \<Longrightarrow> normal_derivation m V \<Delta> (Slash d Y Z) j \<Longrightarrow>
    normal_derivation m V (concatenate d \<Gamma> \<Delta>) (Slash d X Z) (Suc (i+j))"

lemma admissible_application:
  assumes closed: "subformula_closed V"
      and primary: "normal_derivation m V \<Gamma> (Slash d X Y) i"
      and argument: "normal_derivation m V \<Delta> Y j"
  shows "\<exists>k\<le>i+j. normal_derivation m V (concatenate d \<Gamma> \<Delta>) X k"
  using primary argument
proof (induction "i+j" arbitrary: i j \<Gamma> \<Delta> d X Y rule: less_induct)
  case less
  note primary = less.prems(1) and argument = less.prems(2)
  show ?case
  proof (cases "Slash d X Y \<in> V")
    case True
    have "X \<in> V" by (rule closed_vocabulary.result_closed[OF as_vocabulary[OF closed] True])
    then show ?thesis using normal_derivation.application[OF less.prems True] by blast
  next
    case False
    from primary show ?thesis
    proof cases
      case lex
      then show ?thesis using False by simp
    next
      case application
      then show ?thesis using False by simp
    next
      case (lift u h)
      have f: "normal_derivation m V \<Delta> (Slash (opposite d) X u) j" using argument lift by simp
      have lt: "j+h < i+j" using lift by arith
      obtain t where "t \<le> j+h" "normal_derivation m V (concatenate (opposite d) \<Delta> \<Gamma>) X t"
        using less.hyps[OF lt f] lift by blast
      then show ?thesis using lt by (intro exI[of _ t] conjI; force simp: concatenate_swap)
    next
      case (harmonic a u h b k)
      have right: "normal_derivation m V b (Slash d u Y) k" using harmonic by simp
      obtain s where s: "s \<le> k+j" "normal_derivation m V (concatenate d b \<Delta>) u s"
        using less.hyps[OF _ right argument] harmonic by auto
      have left: "normal_derivation m V a (Slash d X u) h" using harmonic by simp
      have lt: "h+s < i+j" using s(1) harmonic by arith
      obtain t where "t \<le> h+s" "normal_derivation m V (concatenate d a (concatenate d b \<Delta>)) X t"
        using less.hyps[OF lt left s(2)] by blast
      then show ?thesis using lt harmonic by (intro exI[of _ t] conjI; force simp: concatenate_assoc)
    qed
  qed
qed

lemma normalize:
  assumes "\<Gamma> \<turnstile>\<^bsub>m\<^esub> C" "m \<noteq> TBX" "subformula_closed V" "set \<Gamma> \<subseteq> V"
  shows "\<exists>n. normal_derivation m V \<Gamma> C n"
  using assms
proof (induction rule: derives.induct)
  case ax
  then show ?case by (auto intro: normal_derivation.lex)
next
  case up
  then show ?case by (meson normal_derivation.lift)
next
  case app
  then show ?case by (simp; meson admissible_application)
next
  case comp
  then show ?case by (auto simp: composition_allowed_def intro: normal_derivation.harmonic)
qed

end
(*>*)
