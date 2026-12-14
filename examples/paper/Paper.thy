(* Copyright (C) 2026 Masaya Taniguchi *)
(* SPDX-License-Identifier: GPL-3.0-or-later *)

theory Paper
  imports Typst
begin

section \<open>Reversal as an involution\<close>

typst \<open>
An @{idx involution} is a function $f$ satisfying $f(f(x)) = x$.
Reversing a list is a small example with a useful consequence.
We will use @{ref twice} to establish @{ref cancel}.
For background on inductive proofs in Isabelle/HOL, see @{cite concrete}.
\<close>

text \<open>The function @{term rev} acts on lists of type @{typ "'a list"}.
We prove the claim by induction on the input.\<close>

lemma twice: "rev (rev xs) = xs"
  by (induction xs) simp_all

typst \<open>@{theorem twice}\<close>

section \<open>Injectivity\<close>

typst \<open>To prove @{idx injectivity}, apply reversal to both sides of the
equality. The two applications on either side cancel by @{ref twice}.\<close>

(*<*)
lemma cancel: "rev xs = rev ys \<Longrightarrow> xs = ys"
proof -
  assume "rev xs = rev ys"
  then have "rev (rev xs) = rev (rev ys)" by simp
  then show ?thesis by (simp only: twice)
qed
(*>*)

typst \<open>@{theorem cancel}\<close>

subsection \<open>A local hypothesis\<close>

context
  fixes zs :: "'a list"
  assumes palindrome: "rev zs = zs"
begin

typst \<open>
A @{idx palindrome} is a fixed point of reversal. Within this context,
@{term zs} satisfies @{thm palindrome}. The identity
@{term "rev (rev zs)"} = @{term zs} holds even without this hypothesis.

For an example of a fixed point, try the following command in Isabelle.

```isabelle
value "rev [1, 2, 1 :: nat]"
```
\<close>

end
end
