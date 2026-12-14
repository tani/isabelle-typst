(*<*)
theory Tree_Parser
  imports Optimizations
begin

section \<open>Derivations as witnesses\<close>

text \<open>A lexical node carries its category. A unary node records the
  direction and target of exactly one raising. A binary node stores the
  immediate output and its two children in surface order.\<close>

datatype 'a proof_tree =
    Lex "'a category"
  | Raise direction "'a category" "'a proof_tree"
  | Combine "'a category" "'a proof_tree" "'a proof_tree"

fun conclusion where
  "conclusion (Lex A) = A"
| "conclusion (Raise d X t) = raise_to d X (conclusion t)"
| "conclusion (Combine C l r) = C"

fun frontier where
  "frontier (Lex A) = [A]"
| "frontier (Raise d X t) = frontier t"
| "frontier (Combine C l r) = frontier l @ frontier r"

fun well_formed where
  "well_formed m (Lex A) = True"
| "well_formed m (Raise d X t) = well_formed m t"
| "well_formed m (Combine C l r) =
    (well_formed m l \<and> well_formed m r \<and>
     C \<in> set (binary_results m (conclusion l) (conclusion r)))"

definition proves where
  "proves m \<Gamma> S t \<longleftrightarrow> well_formed m t \<and> frontier t = \<Gamma> \<and> conclusion t = S"

lemma tree_elimination:
  assumes "proves m \<Gamma> S t"
  shows "\<Gamma> \<turnstile>\<^bsub>m\<^esub> S"
proof -
  have "well_formed m t \<Longrightarrow> frontier t \<turnstile>\<^bsub>m\<^esub> conclusion t"
    by (induction t) (auto simp: binary_results_def concatenate_def
        intro: derives.ax derives.up dest: directed_results_sound)
  then show ?thesis using assms unfolding proves_def by simp
qed

subsection \<open>Restoring unary chains\<close>

fun expand_chain where
  "expand_chain A (Slash d X (Slash e U Y)) t =
    (if A = Slash d X (Slash e U Y) then t else Raise d X (expand_chain A Y t))"
| "expand_chain A C t = t"

lemma expand_chain_correct:
  assumes "raises A C" "proves m \<Gamma> A t"
  shows "proves m \<Gamma> C (expand_chain A C t)"
  using assms
proof (induction rule: raises.induct)
  case refl
  have "expand_chain A A t = t"
  proof (cases A)
    case (Slash d X Y)
    then show ?thesis by (cases Y) auto
  qed simp
  then show ?case using refl by simp
next
  case (more Y d X)
  then show ?case by (auto simp: proves_def)
qed

definition finish_tree where
  "finish_tree A C t =
    (if raises A C then Some (expand_chain A C t) else None)"

subsection \<open>Stopping at the first witness\<close>

definition succeeds where "succeeds x \<longleftrightarrow> x \<noteq> None"

fun first_hit :: "'a list \<Rightarrow> ('a \<Rightarrow> 'b option) \<Rightarrow> 'b option" where
  "first_hit [] f = None"
| "first_hit (a # xs) f = (case f a of None \<Rightarrow> first_hit xs f | Some t \<Rightarrow> Some t)"

lemma first_hit_iff:
  "succeeds (first_hit xs f) \<longleftrightarrow> (\<exists>a\<in>set xs. succeeds (f a))"
  by (induction xs) (auto simp: succeeds_def split: option.splits)

lemma first_hit_witness:
  "first_hit xs f = Some t \<Longrightarrow> \<exists>a\<in>set xs. f a = Some t"
  by (induction xs) (auto split: option.splits)

definition fallback where
  "fallback x g = (case x of None \<Rightarrow> g () | Some t \<Rightarrow> Some t)"

lemma fallback_iff:
  "succeeds (fallback x g) \<longleftrightarrow> succeeds x \<or> succeeds (g ())"
  by (cases x) (simp_all add: fallback_def succeeds_def)

lemma fallback_cases:
  "fallback x g = Some t \<Longrightarrow> x = Some t \<or> g () = Some t"
  by (cases x) (simp_all add: fallback_def)

text \<open>The large depth domain is visited incrementally. Delaying the
  alternative also matters for strict code generators such as Scala.\<close>

fun first_depth :: "'a list \<Rightarrow> nat \<Rightarrow> ('a category \<Rightarrow> 'b option) \<Rightarrow> 'b option" where
  "first_depth A 0 f = first_hit A (\<lambda>a. f (Atom a))"
| "first_depth A (Suc k) f =
    fallback (first_depth A k f) (\<lambda>_. first_depth A k (\<lambda>X.
      first_depth A k (\<lambda>Y. fallback (f (Slash Forward X Y)) (\<lambda>_. f (Slash Backward X Y)))))"

lemma first_depth_iff:
  "succeeds (first_depth A k f) \<longleftrightarrow> enumerate_depth A k (\<lambda>X. succeeds (f X))"
  by (induction k arbitrary: f) (simp_all add: first_hit_iff fallback_iff)

lemma first_depth_witness:
  "first_depth A k f = Some t \<Longrightarrow> \<exists>X. f X = Some t"
proof (induction k arbitrary: f)
  case 0
  then show ?case by (auto dest: first_hit_witness)
next
  case (Suc k)
  from Suc.prems show ?case
    unfolding first_depth.simps
    by (blast dest: fallback_cases Suc.IH)
qed

subsection \<open>Searching a binary skeleton\<close>

type_synonym 'a selector = "('a category \<Rightarrow> 'a proof_tree option) \<Rightarrow> 'a proof_tree option"

fun build_tree ::
  "calculus \<Rightarrow> nat \<Rightarrow> 'a selector \<Rightarrow> 'a category list \<Rightarrow> 'a category \<Rightarrow> 'a proof_tree option" where
  "build_tree m 0 pick \<Gamma> S = None"
| "build_tree m (Suc k) pick \<Gamma> S =
    (if length \<Gamma> = 1 then first_hit \<Gamma> (\<lambda>A. finish_tree A S (Lex A))
     else first_hit [1..<length \<Gamma>] (\<lambda>i.
       pick (\<lambda>A. Option.bind (build_tree m k pick (take i \<Gamma>) A) (\<lambda>l.
         pick (\<lambda>B. first_hit (binary_results m A B) (\<lambda>C.
           if raises C S then map_option (\<lambda>r. expand_chain C S (Combine C l r))
             (build_tree m k pick (drop i \<Gamma>) B)
           else None))))))"

lemma success_bind:
  "succeeds (Option.bind x f) \<longleftrightarrow> succeeds x \<and> succeeds (f (the x))"
  by (cases x) (simp_all add: succeeds_def)

lemma build_tree_iff:
  assumes pick: "\<And>f. succeeds (pick f) \<longleftrightarrow> E (\<lambda>A. succeeds (f A))"
  shows "succeeds (build_tree m k pick \<Gamma> S) \<longleftrightarrow> search m k E \<Gamma> S"
proof (induction k arbitrary: \<Gamma> S)
  case 0
  then show ?case by (simp add: succeeds_def)
next
  case (Suc k)
  have leaf: "\<And>A. succeeds (finish_tree A S (Lex A)) \<longleftrightarrow> raises A S"
    by (simp add: succeeds_def finish_tree_def)
  have step: "\<And>C l x. succeeds (if raises C S then
      map_option (\<lambda>r. expand_chain C S (Combine C l r)) x else None) \<longleftrightarrow>
      raises C S \<and> succeeds x"
    by (simp add: succeeds_def split: if_splits)
  have exists_step: "\<And>xs P Q. (\<exists>x\<in>set xs. P x \<and> Q) \<longleftrightarrow> (\<exists>x\<in>set xs. P x) \<and> Q" by blast
  show ?case
  proof (cases "length \<Gamma> = 1")
    case True
    then show ?thesis by (simp add: first_hit_iff leaf)
  next
    case False
    show ?thesis by (simp only: build_tree.simps search.simps if_not_P[OF False]
          first_hit_iff pick success_bind step Suc.IH exists_step)
  qed
qed

lemma build_tree_sound:
  assumes pick: "\<And>f u. pick f = Some u \<Longrightarrow> \<exists>A. f A = Some u"
      and result: "build_tree m k pick \<Gamma> S = Some t"
  shows "proves m \<Gamma> S t"
  using result
proof (induction k arbitrary: \<Gamma> S t)
  case 0
  then show ?case by simp
next
  case (Suc k)
  show ?case
  proof (cases "length \<Gamma> = 1")
    case True
    then obtain A where eq: "\<Gamma> = [A]" by (cases \<Gamma>) auto
    have "finish_tree A S (Lex A) = Some t" using Suc.prems eq
      by (simp split: option.splits)
    then have r: "raises A S" and tr: "t = expand_chain A S (Lex A)"
      unfolding finish_tree_def by (auto split: if_splits)
    show ?thesis unfolding tr by (rule expand_chain_correct[OF r]) (simp add: proves_def eq)
  next
    case False
    from Suc.prems False obtain i A l B C r where
      left: "build_tree m k pick (take i \<Gamma>) A = Some l" and
      right: "build_tree m k pick (drop i \<Gamma>) B = Some r" and
      binary: "C \<in> set (binary_results m A B)" and chain: "raises C S" and
      tree: "t = expand_chain C S (Combine C l r)"
      by (auto dest!: first_hit_witness pick split: option.splits if_splits
          simp: Option.bind_eq_Some_conv map_option_eq_Some)
    have "proves m \<Gamma> C (Combine C l r)"
      using Suc.IH[OF left] Suc.IH[OF right] binary unfolding proves_def by simp
    with chain show ?thesis unfolding tree by (rule expand_chain_correct)
  qed
qed

subsection \<open>Local and complete search\<close>

definition local_tree where
  "local_tree m \<Gamma> S = build_tree m (length \<Gamma>) (first_hit (local_candidates m \<Gamma> S)) \<Gamma> S"

definition deep_tree where
  "deep_tree m \<Gamma> S =
    build_tree m (length \<Gamma>) (first_depth (enumerate_atoms \<Gamma> S) (2 * mark_bound \<Gamma> S)) \<Gamma> S"

lemma local_tree_iff: "succeeds (local_tree m \<Gamma> S) \<longleftrightarrow> subformula_search m \<Gamma> S"
  unfolding local_tree_def subformula_search_def
  by (rule build_tree_iff) (simp add: over_def first_hit_iff)

lemma deep_tree_iff: "succeeds (deep_tree m \<Gamma> S) \<longleftrightarrow> depth_bounded_search m \<Gamma> S"
  unfolding deep_tree_def depth_bounded_search_def
  by (rule build_tree_iff) (rule first_depth_iff)

definition derive_tree where
  "derive_tree m \<Gamma> S =
    (if balanced \<Gamma> S then fallback (local_tree m \<Gamma> S)
       (\<lambda>_. if m = TBX \<and> length \<Gamma> > 2 then deep_tree m \<Gamma> S else None)
     else None)"

theorem derive_tree_iff: "succeeds (derive_tree m \<Gamma> S) \<longleftrightarrow> decide m \<Gamma> S"
  unfolding derive_tree_def optimized_decision
  by (simp add: fallback_iff local_tree_iff deep_tree_iff if_distrib[of succeeds]
      succeeds_def[of None] split: if_splits) blast

theorem derive_tree_sound:
  assumes "derive_tree m \<Gamma> S = Some t"
  shows "proves m \<Gamma> S t"
proof -
  have "local_tree m \<Gamma> S = Some t \<or> deep_tree m \<Gamma> S = Some t"
    using assms unfolding derive_tree_def by (auto dest: fallback_cases split: if_splits)
  then show ?thesis
  proof
    assume hit: "local_tree m \<Gamma> S = Some t"
    show ?thesis by (rule build_tree_sound[OF _ hit[unfolded local_tree_def]])
      (meson first_hit_witness)
  next
    assume hit: "deep_tree m \<Gamma> S = Some t"
    show ?thesis by (rule build_tree_sound[OF _ hit[unfolded deep_tree_def]])
      (rule first_depth_witness)
  qed
qed

theorem tree_existence: "(\<exists>t. proves m \<Gamma> S t) \<longleftrightarrow> \<Gamma> \<turnstile>\<^bsub>m\<^esub> S"
  using derive_tree_sound[of m \<Gamma> S] derive_tree_iff[of m \<Gamma> S]
    tree_elimination[of m \<Gamma> S] by (auto simp: succeeds_def decide_iff split: option.splits)


definition parse_tree where
  "parse_tree m L S ws = first_hit (assignments L ws) (\<lambda>\<Gamma>. derive_tree m \<Gamma> S)"

definition licensed_tree where
  "licensed_tree m L S ws t \<longleftrightarrow>
    list_all2 (\<lambda>w X. X \<in> set (L w)) ws (frontier t) \<and> proves m (frontier t) S t"

theorem parse_tree_sound:
  assumes result: "parse_tree m L S ws = Some t"
  shows "licensed_tree m L S ws t"
proof -
  from first_hit_witness[OF result[unfolded parse_tree_def]]
  obtain \<Gamma> where licensed: "\<Gamma> \<in> set (assignments L ws)" and
      tree: "derive_tree m \<Gamma> S = Some t" by blast
  have cert: "proves m \<Gamma> S t" by (rule derive_tree_sound[OF tree])
  have "frontier t = \<Gamma>" using cert unfolding proves_def by simp
  then show ?thesis using licensed cert by (simp add: licensed_tree_def assignments_iff)
qed

theorem parse_tree_iff:
  "succeeds (parse_tree m L S ws) \<longleftrightarrow> parse m L S ws"
  by (simp add: parse_tree_def first_hit_iff derive_tree_iff parse_def)

theorem licensed_tree_existence:
  "(\<exists>t. licensed_tree m L S ws t) \<longleftrightarrow> grammatical m L S ws"
  unfolding grammatical_def licensed_tree_def
  by (metis tree_existence proves_def)

corollary tree_parser_correct:
  "(\<exists>t. parse_tree m L S ws = Some t) \<longleftrightarrow> grammatical m L S ws"
  using parse_tree_iff[of m L S ws] unfolding succeeds_def parse_iff by auto

thm_oracles derive_tree_sound tree_existence parse_tree_sound licensed_tree_existence tree_parser_correct

definition parse_entries ::
  "calculus \<Rightarrow> String.literal category \<Rightarrow> String.literal category list list \<Rightarrow> String.literal proof_tree option"
  where "parse_entries m S rows = parse_tree m id S rows"

definition check_entries where
  "check_entries m S rows t = licensed_tree m id S rows t"

corollary entries_checked:
  "parse_entries m S rows = Some t \<Longrightarrow> check_entries m S rows t"
  unfolding parse_entries_def check_entries_def by (rule parse_tree_sound)

export_code open parse_entries check_entries conclusion in Scala module_name CCG file_prefix CCG
end
(*>*)
