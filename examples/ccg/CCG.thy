theory CCG
  imports Typst Tree_Parser
begin

typst \<open>
= Derivability and witnesses

Let $Gamma$ be an ordered sequence of lexical categories and $S$ a goal.
In the judgement $Gamma tack.r_m S$, the mode $m$ selects one of three
calculi. A @{idx witness} records every leaf, every type raising step and every
binary combination, even when the search compresses a chain of raisings.

@{theorem tree_existence}

The equivalence relates two descriptions of the same judgement. Reading it
from right to left yields a tree; reading it from left to right forgets the
tree and recovers the derivation.
\<close>

typst \<open>
= From recognition to parsing

The function @{term parse_tree} takes a mode of type @{typ calculus},
a lexicon $L$, a goal $S$ and a word sequence #emph[ws]. Its result carries
more information than the Boolean recognizer.

@{theorem parse_tree_sound}

Soundness concerns the particular tree returned by the parser. It must
respect the lexical alternatives in the original word order and conclude
with the requested category.

@{theorem parse_tree_iff}

Forgetting the witness gives the original decision procedure. Combining
this fact with the correctness of the recognizer gives the following result.

@{theorem tree_parser_correct}

The same statement specializes to application and raising (T), harmonic
composition (TB), and the extension with crossed composition (TBX).
\<close>

context includes category_syntax
begin

(*<*)
lemma crossed_witness: "\<exists>t. proves TBX [X / Y, Y \<setminus> Z] (X \<setminus> Z) t"
proof -
  have "[X / Y] @ [Y \<setminus> Z] \<turnstile>\<^bsub>TBX\<^esub> X \<setminus> Z"
    by (rule forward_crossed_composition; rule derives.ax)
  then show ?thesis by (simp add: tree_existence)
qed
(*>*)

typst \<open>
= A crossed composition

Take $X slash Y$ and $Y backslash Z$. The first category selects $Y$ on
the right. The second produces $Y$ once it receives $Z$ on the left.
Forward crossed composition therefore leaves a leftward argument.

@{theorem crossed_witness}

This instance follows by composing two lexical axioms and applying @{ref tree_existence}.
No enumeration of possible raising sequences is needed.
\<close>

end
end
