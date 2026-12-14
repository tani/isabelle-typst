(*<*)
theory Small_Model
  imports Compression
begin
(*>*)

text \<open>
\startpage
\<close>

section \<open>A small model for crossed composition\<close>

text \<open>
We now select the marks needed by a successful derivation. For a slash
let $r(X\slsh dY)=Y$, and for an atom put $r(p)=p$. At each skeleton node
distinguish its immediate output $P$ from its exposed category $C$.
The edge above that node witnesses $P\reach C$.

\begin{lemma}[Marking a skeleton]
A skeleton on $n$ leaves admits at most $9n-7$ marks sufficient to replay
its rules under $H$, with leaves and conclusion mapped by $H$.
\end{lemma}
\begin{proof}
A leaf contributes its lexical category and exposed label. A binary node
whose children expose $U$ and $V$ contributes the seven entries
\[
                 U,\ r(U),\ V,\ r(V),\ P,\ r(P),\ C .
\]
By \eqref{eq:rigidity}, each slash inspected by the rule keeps its
outer constructor. Identical middle categories still agree after applying
$H$. To see this explicitly, crossed composition maps to
\[
  \rulepair{H(X)/H(Y)}{H(Y)\bs H(Z)}{H(X)\bs H(Z)} .
\]
The same argument covers both directions of application and all other
compositions. Both endpoints of the final raising block are marked, so
the previous lemma supplies its image. Induction on the skeleton replays
the complete derivation. There are $n$ leaves and $n-1$ binary nodes,
giving $2n+7(n-1)$ entries before repetitions are removed.
\end{proof}
\<close>

(*<*)
fun right_of where
  "right_of (Atom a) = Atom a"
| "right_of (Slash d x y) = y"

context marking
begin

lemma map_rule:
  assumes "u \<in> set (directed_results m d a b)"
    "a \<in> N" "right_of a \<in> N" "b \<in> N" "right_of b \<in> N" "u \<in> N" "right_of u \<in> N"
  shows "H u \<in> set (directed_results m d (H a) (H b))"
  using assms by (cases a; cases b)
    (auto simp: compression_preserves_slash split: if_splits)

lemma map_outputs:
  "u \<in> set (binary_results m a b) \<Longrightarrow> set [a,right_of a,b,right_of b,u,right_of u] \<subseteq> N \<Longrightarrow>
    H u \<in> set (binary_results m (H a) (H b))"
  unfolding binary_results_def by (auto intro: map_rule)
end

definition replay where
 "replay m g c xs \<longleftrightarrow>
    (\<forall>N A p W. marking N A p \<longrightarrow> set xs \<subseteq> N \<longrightarrow> range (marking.H N A p) \<subseteq> W \<longrightarrow>
      (map (marking.H N A p) g) \<turnstile>\<^bsub>m,W\<^esub> (marking.H N A p c))"

lemma replay_derivation:
  assumes certificate: "replay m g c xs" and marked: "marking N A p"
      and included: "set xs \<subseteq> N" and bounded: "range (marking.H N A p) \<subseteq> W"
  shows "(map (marking.H N A p) g) \<turnstile>\<^bsub>m,W\<^esub> (marking.H N A p c)"
  using certificate[unfolded replay_def, rule_format, OF marked included bounded] .

lemma marking_bound:
  assumes "g \<turnstile>\<^bsub>m,V\<^esub> c"
  shows "\<exists>xs. length xs + 7 \<le> 9 * length g \<and> replay m g c xs"
  using assms
proof (induction rule: bounded_derivation.induct)
  case (leaf c a)
  show ?case
    by (rule exI[of _ "[a,c]"])
       (auto simp: replay_def intro!: bounded_derivation.leaf intro: marking.compression_preserves_raising leaf.hyps(2))
next
  case (fork l a r b u c)
  obtain xs where x: "length xs + 7 \<le> 9 * length l" "replay m l a xs" using fork.IH(1) by blast
  obtain ys where y: "length ys + 7 \<le> 9 * length r" "replay m r b ys" using fork.IH(2) by blast
  let ?zs = "[a,right_of a,b,right_of b,u,right_of u,c] @ xs @ ys"
  have len: "length ?zs + 7 \<le> 9 * length (l@r)" using x(1) y(1) by simp
  have "replay m (l@r) c ?zs"
    unfolding replay_def
  proof (intro allI impI)
    fix N A p W
    assume mark: "marking N A p" and sub: "set ?zs \<subseteq> N" and inc: "range (marking.H N A p) \<subseteq> W"
    interpret h: marking N A p by fact
    have L: "(map h.H l) \<turnstile>\<^bsub>m,W\<^esub> (h.H a)" by (rule replay_derivation[OF x(2) mark _ inc]) (use sub in auto)
    have R: "(map h.H r) \<turnstile>\<^bsub>m,W\<^esub> (h.H b)" by (rule replay_derivation[OF y(2) mark _ inc]) (use sub in auto)
    have out: "h.H u \<in> set (binary_results m (h.H a) (h.H b))"
      by (rule h.map_outputs[OF fork.hyps(3)]) (use sub in auto)
    have up: "(h.H u) \<preceq>\<^bsub>T\<^esub> (h.H c)" by (rule h.compression_preserves_raising[OF fork.hyps(4)]) (use sub in auto)
    show "(map h.H (l@r)) \<turnstile>\<^bsub>m,W\<^esub> (h.H c)"
      using bounded_derivation.fork[OF L R out up] inc by auto
  qed
  then show ?case using len by blast
qed

fun tip where
  "tip (Atom a) = a"
| "tip (Slash d x y) = tip y"
(*>*)

subsection \<open>An input-dependent domain\<close>

text \<open>
Add all of $V_0$ to these marks, choose $A$ to be the atoms in $V_0$,
and take $p_0$ from the rightmost tip of $S$. Then $|N|\le M=9n+|V_0|$.
Depth is zero on atoms and one plus the maximum child depth on slashes.
Let $\catset_k(A)$ be the categories of slash depth at most $k$ over $A$.
Thus $\catset_0(A)=A$ and $\catset_{k+1}(A)$ is the one-step slash closure
of $\catset_k(A)$. All these sets are finite.
\<close>

(*<*)
definition alphabet where "alphabet \<Gamma> S = tip ` V\<^sub>0 \<Gamma> S"
definition mark_bound where "mark_bound \<Gamma> S = 9 * length \<Gamma> + card (V\<^sub>0 \<Gamma> S)"
definition depth_vocabulary where "depth_vocabulary \<Gamma> S = categories_of_depth (alphabet \<Gamma> S) (2 * mark_bound \<Gamma> S)"

lemma fallback_atom: "tip S \<in> alphabet \<Gamma> S"
  unfolding alphabet_def using vocabulary_inputs[of S \<Gamma>] by auto

lemma finite_model_domain: "finite (depth_vocabulary \<Gamma> S)"
  unfolding depth_vocabulary_def alphabet_def by (intro finite_depth finite_imageI finite_vocabulary)

lemma input_unchanged:
  assumes marked: "marking N (alphabet \<Gamma> S) p" and included: "V\<^sub>0 \<Gamma> S \<subseteq> N"
      and input: "X \<in> set (S # \<Gamma>)"
  shows "marking.H N (alphabet \<Gamma> S) p X = X"
proof (rule marking.compression_fixes_subcategories[OF marked])
  have sub: "subcategories X \<subseteq> V\<^sub>0 \<Gamma> S" by (rule vocabulary_contains[OF input])
  then show "subcategories X \<subseteq> N" using included by blast
  fix a assume "Atom a \<in> subcategories X"
  then have "Atom a \<in> V\<^sub>0 \<Gamma> S" using sub by blast
  then show "a \<in> alphabet \<Gamma> S" unfolding alphabet_def
    by (auto intro!: image_eqI[of _ _ "Atom a"])
qed

lemma goal_in_domain: "S \<in> depth_vocabulary \<Gamma> S"
proof -
  interpret h: marking "V\<^sub>0 \<Gamma> S" "alphabet \<Gamma> S" "tip S"
    by unfold_locales (auto intro: fallback_atom)
  have eq: "h.H S = S"
    by (rule input_unchanged[OF h.marking_axioms]) auto
  have n: "card (V\<^sub>0 \<Gamma> S) \<le> mark_bound \<Gamma> S" by (simp add: mark_bound_def)
  show ?thesis using h.compression_bound_by_marks[OF n, of S] by (simp only: depth_vocabulary_def eq)
qed

theorem depth_vocabulary_iff:
  "\<Gamma> \<turnstile>\<^bsub>m,depth_vocabulary \<Gamma> S\<^esub> S \<longleftrightarrow> \<Gamma> \<turnstile>\<^bsub>m\<^esub> S"
proof (rule iffI[rotated])
  assume derivation: "\<Gamma> \<turnstile>\<^bsub>m\<^esub> S"
  obtain xs where len: "length xs + 7 \<le> 9 * length \<Gamma>" and rep: "replay m \<Gamma> S xs"
    using marking_bound[OF erase_raising_blocks[OF derivation]] by blast
  let ?N = "set xs \<union> V\<^sub>0 \<Gamma> S"
  interpret h: marking ?N "alphabet \<Gamma> S" "tip S"
    by unfold_locales (auto intro: fallback_atom)
  have count: "card ?N \<le> mark_bound \<Gamma> S"
  proof -
    have "card ?N \<le> card (set xs) + card (V\<^sub>0 \<Gamma> S)" by (rule card_Un_le)
    also have "card (set xs) + card (V\<^sub>0 \<Gamma> S) \<le> mark_bound \<Gamma> S" using len card_length[of xs] unfolding mark_bound_def by arith
    finally show ?thesis .
  qed
  have inside: "range h.H \<subseteq> depth_vocabulary \<Gamma> S"
    unfolding depth_vocabulary_def using h.compression_bound_by_marks[OF count] by blast
  have unchanged: "\<And>X. X \<in> set (S # \<Gamma>) \<Longrightarrow> h.H X = X"
    by (rule input_unchanged[OF h.marking_axioms]) auto
  have leaves: "map h.H \<Gamma> = \<Gamma>" by (rule map_idI, rule unchanged) auto
  have goal: "h.H S = S" by (rule unchanged) simp
  have "map h.H \<Gamma> \<turnstile>\<^bsub>m,depth_vocabulary \<Gamma> S\<^esub> h.H S"
    by (rule replay_derivation[OF rep h.marking_axioms _ inside]) auto
  then show "\<Gamma> \<turnstile>\<^bsub>m,depth_vocabulary \<Gamma> S\<^esub> S" by (simp only: leaves goal)
next
  show "\<Gamma> \<turnstile>\<^bsub>m,depth_vocabulary \<Gamma> S\<^esub> S \<Longrightarrow> \<Gamma> \<turnstile>\<^bsub>m\<^esub> S" by (rule forget_bound)
qed

theorem small_model_property:
  "\<Gamma> \<turnstile>\<^bsub>TBX\<^esub> S \<longleftrightarrow> \<Gamma> \<turnstile>\<^bsub>TBX,categories_of_depth (alphabet \<Gamma> S) (2 * mark_bound \<Gamma> S)\<^esub> S"
  unfolding depth_vocabulary_def[symmetric] by (rule depth_vocabulary_iff[symmetric])
(*>*)

text \<open>
\begin{theorem}[Small model]
For unrestricted raising, harmonic and crossed composition,
\[
 \Gamma\vdash_{\BX}S \quad\Longleftrightarrow\quad
 \Gamma\vdash_{\BX,\,\catset_{2M}(A)} S .
\]
\end{theorem}
\begin{proof}
Mark a successful derivation as above. All lexical categories and $S$
are fixed by $H$. Replay yields the original judgement with exposed labels
of depth at most $2|N|\le 2M$. Forgetting the restriction gives the converse.
For $n=0$ neither judgement has a derivation.
\end{proof}
The bound is computed without knowing a skeleton. Its coefficient two
comes from local compression. The estimate on the number of marks is
deliberately coarse.
\<close>

(*<*)
end
(*>*)
