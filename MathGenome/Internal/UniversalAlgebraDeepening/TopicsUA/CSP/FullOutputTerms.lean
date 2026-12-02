import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedSubuniverseValues
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Absorption

/-! A term with every output attainable after prescribing any one input. -/

namespace TopicsUA.CSP

open UniversalAlgebra TopicsUA.Tame

universe s u v

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {m n : Nat}

/-- A positive-arity term has full output if fixing any single input still permits
every output. -/
def HasFullOutput (M : Algebra S A) (t : Term S (Fin n)) : Prop :=
  0 < n ∧ ∀ (i : Fin n) (a b : A), ∃ x : Fin n → A, x i = a ∧ t.eval M x = b

private def fixedInputOutputs (M : Algebra S A) (t : Term S (Fin n))
    (i : Fin n) (a : A) : Set A :=
  {b | ∃ x : Fin n → A, x i = a ∧ t.eval M x = b}

private theorem mem_fixedInputOutputs_diagonal (hM : IsIdempotentAlgebra M)
    (t : Term S (Fin n)) (i : Fin n) (a : A) : a ∈ fixedInputOutputs M t i a :=
  ⟨fun _ => a, rfl, hM.eval_diagonal t a⟩

/-- Only the block containing the prescribed input needs a nonconstant assignment. -/
private theorem eval_mem_fixedInputOutputs_block (hM : IsIdempotentAlgebra M)
    (p : Term S (Fin m)) (q : Term S (Fin n)) (j : Fin m) (i : Fin n) (a : A)
    (y : Fin m → A) (hy : y j ∈ fixedInputOutputs M q i a) :
    p.eval M y ∈ fixedInputOutputs M (blockComposeTerm p q) (finProdFinEquiv (j, i)) a := by
  obtain ⟨x, hxi, hx⟩ := hy
  let rows : Fin m → Fin n → A := Function.update (fun k _ => y k) j x
  refine ⟨fun k => rows (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, ?_, ?_⟩
  · simpa [rows] using hxi
  · rw [eval_blockComposeTerm, blockCompose]
    simp only [Equiv.symm_apply_apply]
    congr 1
    funext k
    by_cases hkj : k = j
    · subst k
      simpa [rows] using hx
    · simpa [rows, Function.update_of_ne hkj] using hM.eval_diagonal q (y k)

private def realizesGeneratedElement (M : Algebra S A) (t : Term S (Fin n))
    (U : Set A) (b : A) : Prop :=
  U.Nonempty → b ∈ generatedSubuniverse M U →
    ∃ y : Fin n → A, (∀ k, y k ∈ U) ∧ t.eval M y = b

private theorem realizesGeneratedElement_of_minor {p : Term S (Fin m)} {q : Term S (Fin n)}
    (h : IsMinor (fun x => p.eval M x) (fun y => q.eval M y))
    {U : Set A} {b : A} (hp : realizesGeneratedElement M p U b) :
    realizesGeneratedElement M q U b := by
  obtain ⟨σ, hσ⟩ := h
  intro hU hb
  obtain ⟨x, hxU, hx⟩ := hp hU hb
  exact ⟨x ∘ σ, fun i => hxU (σ i), (hσ x).symm.trans hx⟩

/-- A finite family of witnesses can be combined by taking successive block compositions. -/
private theorem exists_generating_term [Finite A] (hM : IsIdempotentAlgebra M) :
    ∃ (n : Nat) (t : Term S (Fin n)), 0 < n ∧
      ∀ (U : Set A) (b : A), realizesGeneratedElement M t U b := by
  classical
  let : Fintype (Set A × A) := Fintype.ofFinite _
  have single (U : Set A) (b : A) :
      ∃ (n : Nat) (t : Term S (Fin n)), 0 < n ∧ realizesGeneratedElement M t U b := by
    by_cases h : U.Nonempty ∧ b ∈ generatedSubuniverse M U
    · obtain ⟨a, ha⟩ := h.1
      obtain ⟨n, t, x, hxU, hx⟩ := mem_generatedSubuniverse_iff_finite_term.mp h.2
      refine ⟨n + 1, t.rename Fin.castSucc, Nat.succ_pos _, fun _ _ => ?_⟩
      refine ⟨Fin.lastCases a x, fun i => ?_, ?_⟩
      · exact Fin.lastCases (by simpa using ha) (fun j => by simpa using hxU j) i
      · rw [Term.eval_rename]
        simpa [Function.comp_def] using hx
    · exact ⟨1, .var 0, Nat.zero_lt_one, fun hU hb => (h ⟨hU, hb⟩).elim⟩
  have combine (F : Finset (Set A × A)) :
      ∃ (n : Nat) (t : Term S (Fin n)), 0 < n ∧
        ∀ z ∈ F, realizesGeneratedElement M t z.1 z.2 := by
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨1, .var 0, Nat.zero_lt_one, fun z hz => (Finset.notMem_empty z hz).elim⟩
    | @insert z F _ ih =>
      obtain ⟨m, p, hm, hp⟩ := ih
      obtain ⟨n, q, hn, hq⟩ := single z.1 z.2
      let t := blockComposeTerm p q
      have hpMinor : IsMinor (fun x => p.eval M x) (fun x => t.eval M x) := by
        simpa only [t, eval_blockComposeTerm] using
          isMinor_blockCompose_left (fun x => p.eval M x) (g := fun x => q.eval M x)
            ⟨hn, hM.eval_diagonal q⟩
      have hqMinor : IsMinor (fun x => q.eval M x) (fun x => t.eval M x) := by
        simpa only [t, eval_blockComposeTerm] using
          isMinor_blockCompose_right (fun x => q.eval M x) (f := fun x => p.eval M x)
            ⟨hm, hM.eval_diagonal p⟩
      refine ⟨m * n, t, Nat.mul_pos hm hn, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact realizesGeneratedElement_of_minor hqMinor hq
      · exact realizesGeneratedElement_of_minor hpMinor (hp w hw)
  obtain ⟨n, t, hn, ht⟩ := combine Finset.univ
  exact ⟨n, t, hn, fun U b => ht (U, b) (Finset.mem_univ _)⟩

/-- If all tuples with one particular slot in a proper subalgebra stayed inside it,
the two presentations of a binary Taylor minor would give a binary absorber. -/
private theorem taylor_output_escapes
    (hfree : ∀ U : Set A, Absorbs M U → U = Set.univ)
    {t : Term S (Fin n)} (ht : IsTaylorTerm M t) (j : Fin n)
    {U : Set A} (hU : IsSubuniverse M U) (hne : U.Nonempty) (hproper : U ≠ Set.univ) :
    ∃ y : Fin n → A, y j ∈ U ∧ t.eval M y ∉ U := by
  classical
  by_contra h
  have stays (y : Fin n → A) (hy : y j ∈ U) : t.eval M y ∈ U := by
    by_contra hout
    exact h ⟨y, hy, hout⟩
  obtain ⟨left, right, hdiff, hid⟩ := ht.2 j
  let label : Bool → Fin 2 := fun bit => if bit = left j then 0 else 1
  let r := t.rename (label ∘ left)
  apply hproper (hfree U ⟨hU, hne, 2, r, by decide, ?_⟩)
  intro i x hx
  have hr : r.eval M x = t.eval M (x ∘ label ∘ left) :=
    Term.eval_rename M (label ∘ left) x t
  have heq : t.eval M (x ∘ label ∘ left) = t.eval M (x ∘ label ∘ right) := by
    simpa only [Term.eval_rename, Function.comp_def] using hid (x ∘ label)
  rw [hr]
  by_cases hi : i = 0
  · rw [heq]
    apply stays
    have hx1 := hx 1 (by simp [hi])
    simpa [label, Function.comp_apply, hdiff.symm] using hx1
  · apply stays
    have hx0 := hx 0 (Ne.symm hi)
    simpa [label, Function.comp_apply] using hx0

/-- The Taylor term expands any proper subalgebra already attainable at the fixed slot. -/
private theorem ncard_le_fixedInputOutputs_block [Finite A]
    (hM : IsIdempotentAlgebra M) (hfree : ∀ U : Set A, Absorbs M U → U = Set.univ)
    {t : Term S (Fin m)} (ht : IsTaylorTerm M t) (p : Term S (Fin n))
    (j : Fin m) (i : Fin n) (a : A) {U : Set A} (hU : IsSubuniverse M U)
    (hne : U.Nonempty) (hsub : U ⊆ fixedInputOutputs M p i a)
    {k : Nat} (hk : k ≤ U.ncard) (hcard : k + 1 ≤ Nat.card A) :
    k + 1 ≤ (fixedInputOutputs M (blockComposeTerm t p) (finProdFinEquiv (j, i)) a).ncard := by
  let W := fixedInputOutputs M (blockComposeTerm t p) (finProdFinEquiv (j, i)) a
  have hUW : U ⊆ W := by
    intro b hb
    simpa only [hM.eval_diagonal t b] using
      eval_mem_fixedInputOutputs_block hM t p j i a (fun _ => b) (hsub hb)
  by_cases hfull : U = Set.univ
  · apply hcard.trans
    simpa only [hfull, Set.ncard_univ] using Set.ncard_le_ncard hUW
  · obtain ⟨y, hy, hout⟩ := taylor_output_escapes hfree ht j hU hne hfull
    have hyW : t.eval M y ∈ W :=
      eval_mem_fixedInputOutputs_block hM t p j i a y (hsub hy)
    have hlt := Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hUW).mpr ⟨_, hyW, hout⟩)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hk hlt)

/-- Applying the generating term in blocks puts the generated subuniverse in the new output set. -/
private theorem generated_subset_fixedInputOutputs_block
    (hM : IsIdempotentAlgebra M) (q : Term S (Fin m)) (p : Term S (Fin n))
    (hq : ∀ (U : Set A) (b : A), realizesGeneratedElement M q U b)
    (j : Fin m) (i : Fin n) (a : A) :
    generatedSubuniverse M (fixedInputOutputs M p i a) ⊆
      fixedInputOutputs M (blockComposeTerm q p) (finProdFinEquiv (j, i)) a := by
  intro b hb
  obtain ⟨y, hy, hyb⟩ := hq _ b ⟨a, mem_fixedInputOutputs_diagonal hM p i a⟩ hb
  rw [← hyb]
  exact eval_mem_fixedInputOutputs_block hM q p j i a y (hy j)

/-- A finite nonempty idempotent Taylor algebra without a proper absorber has a
term with full output after fixing any one input. -/
theorem exists_fullOutputTerm [Finite A] [Nonempty A] (M : Algebra S A)
    (hM : IsIdempotentAlgebra M) (htaylor : ∃ (n : Nat) (t : Term S (Fin n)), IsTaylorTerm M t)
    (hfree : ∀ U : Set A, Absorbs M U → U = Set.univ) :
    ∃ (n : Nat) (t : Term S (Fin n)), HasFullOutput M t := by
  obtain ⟨m, t, ht⟩ := htaylor
  obtain ⟨l, q, hl, hq⟩ := exists_generating_term hM
  have stage (k : Nat) (hk : k ≤ Nat.card A) :
      ∃ (n : Nat) (p : Term S (Fin n)), 0 < n ∧
        ∀ (i : Fin n) (a : A), ∃ U : Set A, IsSubuniverse M U ∧ U.Nonempty ∧
          U ⊆ fixedInputOutputs M p i a ∧ k ≤ U.ncard := by
    induction k with
    | zero =>
      let p : Term S (Fin 1) := .var 0
      refine ⟨1, p, Nat.zero_lt_one, fun i a => ⟨{a}, ?_, ⟨a, rfl⟩, ?_, Nat.zero_le _⟩⟩
      · intro σ x hx
        have heq : x = fun _ => a := funext fun k => Set.mem_singleton_iff.mp (hx k)
        rw [heq, (hM σ).2 a]
        exact Set.mem_singleton a
      · exact Set.singleton_subset_iff.mpr (mem_fixedInputOutputs_diagonal hM p i a)
    | succ k ih =>
      obtain ⟨n, p, hn, hp⟩ := ih (Nat.le_trans (Nat.le_succ k) hk)
      let w := blockComposeTerm t p
      refine ⟨l * (m * n), blockComposeTerm q w, Nat.mul_pos hl (Nat.mul_pos ht.1.1 hn), ?_⟩
      intro f a
      obtain ⟨⟨j, e⟩, rfl⟩ := finProdFinEquiv.surjective f
      let W := fixedInputOutputs M w e a
      let V := generatedSubuniverse M W
      have hWV : W ⊆ V := subset_generatedSubuniverse M W
      refine ⟨V, generatedSubuniverse_isSubuniverse M W,
        ⟨a, hWV (mem_fixedInputOutputs_diagonal hM w e a)⟩,
        generated_subset_fixedInputOutputs_block hM q w hq j e a, ?_⟩
      have hW : k + 1 ≤ W.ncard := by
        obtain ⟨⟨j', i⟩, rfl⟩ := finProdFinEquiv.surjective e
        obtain ⟨U, hU, hne, hsub, hsize⟩ := hp i a
        exact ncard_le_fixedInputOutputs_block hM hfree ht p j' i a hU hne hsub hsize hk
      exact hW.trans (Set.ncard_le_ncard hWV)
  obtain ⟨n, p, hn, hp⟩ := stage (Nat.card A) le_rfl
  refine ⟨n, p, hn, fun i a b => ?_⟩
  obtain ⟨U, _, _, hsub, hsize⟩ := hp i a
  have hfull : U = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ U) (by simpa only [Set.ncard_univ] using hsize)
  exact hsub (hfull ▸ Set.mem_univ b)

/-- Two such algebras with a common Taylor term admit the same full-output term. -/
theorem exists_commonFullOutputTerm [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (M : Algebra S A) (N : Algebra S B) (hM : IsIdempotentAlgebra M)
    (hN : IsIdempotentAlgebra N) (htaylor : HasCommonTaylorTerm M N)
    (hfreeM : ∀ U : Set A, Absorbs M U → U = Set.univ)
    (hfreeN : ∀ V : Set B, Absorbs N V → V = Set.univ) :
    ∃ (n : Nat) (t : Term S (Fin n)), HasFullOutput M t ∧ HasFullOutput N t := by
  obtain ⟨l, t, htM, htN, ht⟩ := htaylor
  have htaylorM : IsTaylorTerm M t := by
    refine ⟨htM, fun i => ?_⟩
    obtain ⟨left, right, hdiff, hleft, _⟩ := ht i
    exact ⟨left, right, hdiff, hleft⟩
  have htaylorN : IsTaylorTerm N t := by
    refine ⟨htN, fun i => ?_⟩
    obtain ⟨left, right, hdiff, _, hright⟩ := ht i
    exact ⟨left, right, hdiff, hright⟩
  obtain ⟨m, p, hp⟩ := exists_fullOutputTerm M hM ⟨l, t, htaylorM⟩ hfreeM
  obtain ⟨n, q, hq⟩ := exists_fullOutputTerm N hN ⟨l, t, htaylorN⟩ hfreeN
  have hpos := Nat.mul_pos hp.1 hq.1
  refine ⟨m * n, blockComposeTerm p q, ⟨hpos, ?_⟩, ⟨hpos, ?_⟩⟩
  · intro k a b
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨y, hyj, hyb⟩ := hp.2 j a b
    have hy : y j ∈ fixedInputOutputs M q i a := by
      rw [hyj]
      exact mem_fixedInputOutputs_diagonal hM q i a
    exact hyb ▸ eval_mem_fixedInputOutputs_block hM p q j i a y hy
  · intro k a b
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hb : b ∈ fixedInputOutputs N q i a := hq.2 i a b
    have hout := eval_mem_fixedInputOutputs_block hN p q j i a (fun _ => b) hb
    rw [hN.eval_diagonal p b] at hout
    exact hout

end TopicsUA.CSP
