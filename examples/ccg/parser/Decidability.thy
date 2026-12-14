(*<*)
theory Decidability
  imports Finite_Search Subformula Small_Model
begin
(*>*)

text \<open>
\startpage
\<close>

section \<open>Decidability\<close>

text \<open>
Let $L$ be a function assigning a finite list of categories to each
word. A string $w=w_1\cdots w_n$ is grammatical at $S$ in mode $m$ if
\[
 \exists C_1\in L(w_1),\ldots,C_n\in L(w_n).\quad
 C_1,\ldots,C_n\vdash_m S .
\]
The lists may overlap or be empty. The empty string has one empty
lexical assignment, which cannot derive a category.

\begin{corollary}[Fixed lexical assignment]
For each $m\in\{\T,\B,\BX\}$, the relation $\Gamma\vdash_m S$ is decidable.
\end{corollary}
\begin{proof}
Choose the finite domain supplied by Theorem 1, 2 or 3, respectively.
It contains $S$. Use the finite search lemma with fuel $|\Gamma|$.
For the depth domain, recursively enumerate atoms and both slash
constructors over smaller depths, passing each candidate to a predicate.
This computes existential quantification over $\catset_{2M}(A)$ without
first materializing that set. Soundness and completeness identify the
result with the unrestricted judgement.
\end{proof}

\begin{corollary}[Finite lexical ambiguity]
Grammaticality is decidable in all three calculi for every computable
finite-valued lexicon.
\end{corollary}
\begin{proof}
Enumerate the Cartesian product of the lexical lists and accept as soon
as a fixed assignment succeeds. By induction on the input, the enumerated
lists are exactly those with one licensed category at each position.
The preceding corollary decides each test, and the product is finite.
\end{proof}
\<close>

(*<*)
definition local_candidates where
  "local_candidates m \<Gamma> S =
    (let v = enumerate_vocabulary \<Gamma> S in
      if m = T then v else remdups (enumerate_closure v))"

lemma local_candidates_iff:
  "set (local_candidates m \<Gamma> S) = local_vocabulary m (V\<^sub>0 \<Gamma> S)"
  by (simp add: Let_def local_candidates_def local_vocabulary_def)

definition subformula_search where
  "subformula_search m \<Gamma> S = search m (length \<Gamma>) (over (local_candidates m \<Gamma> S)) \<Gamma> S"

lemma subformula_search_iff: "subformula_search m \<Gamma> S \<longleftrightarrow> \<Gamma> \<turnstile>\<^bsub>m,local_vocabulary m (V\<^sub>0 \<Gamma> S)\<^esub> S"
proof -
  have domain: "enumeration (over (local_candidates m \<Gamma> S)) (local_vocabulary m (V\<^sub>0 \<Gamma> S))"
    by unfold_locales (simp add: over_def local_candidates_iff)
  have "S \<in> V\<^sub>0 \<Gamma> S" using vocabulary_inputs[of S \<Gamma>] by auto
  then have "S \<in> local_vocabulary m (V\<^sub>0 \<Gamma> S)" unfolding local_vocabulary_def by (auto intro: closure_contains)
  then show ?thesis unfolding subformula_search_def by (rule enumeration.correct[OF domain])
qed

definition enumerate_atoms where
  "enumerate_atoms \<Gamma> S = remdups (map tip (enumerate_vocabulary \<Gamma> S))"

lemma enumerate_atoms_iff [simp]:
  "set (enumerate_atoms \<Gamma> S) = alphabet \<Gamma> S"
  by (simp add: enumerate_atoms_def alphabet_def)

lemma mark_bound_code [code]:
  "mark_bound \<Gamma> S = 9 * length \<Gamma> + length (enumerate_vocabulary \<Gamma> S)"
proof -
  have unique: "distinct (enumerate_vocabulary \<Gamma> S)"
    by (simp add: enumerate_vocabulary_def)
  show ?thesis using distinct_card[OF unique] by (simp add: mark_bound_def)
qed

definition depth_bounded_search where
  "depth_bounded_search m \<Gamma> S =
    search m (length \<Gamma>) (enumerate_depth (enumerate_atoms \<Gamma> S) (2 * mark_bound \<Gamma> S)) \<Gamma> S"

lemma depth_bounded_search_iff: "depth_bounded_search m \<Gamma> S \<longleftrightarrow> \<Gamma> \<turnstile>\<^bsub>m\<^esub> S"
proof -
  let ?E = "enumerate_depth (enumerate_atoms \<Gamma> S) (2 * mark_bound \<Gamma> S)"
  have domain: "enumeration ?E (depth_vocabulary \<Gamma> S)"
    by unfold_locales (simp add: enumerate_depth_iff depth_vocabulary_def)
  show ?thesis unfolding depth_bounded_search_def
    by (simp only: enumeration.correct[OF domain goal_in_domain] depth_vocabulary_iff)
qed

definition decide where
  "decide m \<Gamma> S = (if m = TBX then depth_bounded_search m \<Gamma> S else subformula_search m \<Gamma> S)"

theorem decide_iff: "decide m \<Gamma> S \<longleftrightarrow> \<Gamma> \<turnstile>\<^bsub>m\<^esub> S"
  by (simp add: decide_def depth_bounded_search_iff subformula_search_iff local_vocabulary_iff)

fun assignments :: "('w \<Rightarrow> 'a category list) \<Rightarrow> 'w list \<Rightarrow> 'a category list list" where
  "assignments L [] = [[]]"
| "assignments L (w#ws) =
    concat (map (\<lambda>c. map ((#) c) (assignments L ws)) (L w))"

lemma assignments_iff:
  "g \<in> set (assignments L ws) \<longleftrightarrow> list_all2 (\<lambda>w c. c \<in> set (L w)) ws g"
  by (induction ws arbitrary: g) (auto simp: list_all2_Cons1)

definition grammatical where
  "grammatical m L c ws \<longleftrightarrow>
    (\<exists>\<Gamma>. list_all2 (\<lambda>w X. X \<in> set (L w)) ws \<Gamma> \<and> \<Gamma> \<turnstile>\<^bsub>m\<^esub> c)"

definition parse where
  "parse m L c ws \<longleftrightarrow> (\<exists>g\<in>set (assignments L ws). decide m g c)"

theorem parse_iff: "parse m L c ws \<longleftrightarrow> grammatical m L c ws"
  by (simp add: parse_def grammatical_def Bex_def assignments_iff decide_iff)

theorem Cgt: "parse T L c ws \<longleftrightarrow> grammatical T L c ws"
  by (rule parse_iff)

theorem Cgtb: "parse TB L c ws \<longleftrightarrow> grammatical TB L c ws"
  by (rule parse_iff)

theorem Cgtbbx: "parse TBX L c ws \<longleftrightarrow> grammatical TBX L c ws"
  by (rule parse_iff)

thm_oracles Cgt Cgtb Cgtbbx decide_iff

declare [[show_question_marks = false]]
(*>*)

subsection \<open>What the formal statements assert\<close>

text \<open>
The mathematical specification uses a pointwise relation between words
and categories. The parser constructs the assignments and runs
the bounded test. Isabelle prints their equivalences as follows.
\begin{center}
\begin{tabular}{l}
@{thm decide_iff}\\[3pt]
@{thm Cgt}\\[3pt]
@{thm Cgtb}\\[3pt]
@{thm Cgtbbx}
\end{tabular}
\end{center}
Termination comes from finite enumeration and recursion on depth, span
fuel and the structure of a proposed category. It does not follow merely
from expressing a proposition as a Boolean in HOL.

\topic{Cost}
If $D_k$ counts generated entries, including duplicates, then
$D_0=|A|$ and $D_{k+1}=D_k+2D_k^2$. The depth search can thus be doubly
exponential in its depth parameter. This estimate concerns the enumerator alone.
A lower bound for recognition would require a separate argument.
\<close>

(*<*)
end
(*>*)
