import Mathlib.Data.Set.Card
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Centers

namespace TopicsUA.CSP

open UniversalAlgebra

universe u v

variable {A : Type u} {B : Type v} {n : Nat}

private def row (R : Set (A × B)) (a : A) : Set B :=
  {b | (a, b) ∈ R}

/-- With at most one nonfull input row, a nonfull output row strictly
contains the row at the exceptional coordinate. -/
private theorem row_ssubset_of_not_full
    {w : (Fin n → A) → A} {v : (Fin n → B) → B} {R : Set (A × B)}
    (hw : IsWNU w) (hv : IsWNU v)
    (hba : HasNoProperBinaryAbsorber (oneOperationAlgebra v))
    (hR : IsCompatibleRelation (oneOperationAlgebra w) (oneOperationAlgebra v) R)
    (i : Fin n) (a : Fin n → A) (ha : ∀ j ≠ i, a j ∈ fullRows R)
    (hne : (row R (a i)).Nonempty) (hnot : w a ∉ fullRows R) :
    row R (a i) ⊂ row R (w a) := by
  have compatible (x : Fin n → A) (y : Fin n → B) (h : ∀ j, (x j, y j) ∈ R) :
      (w x, v y) ∈ R :=
    hR () (fun j => (x j, y j)) h
  have compatibleAt (b : Fin n → B) (hb : b i ∈ row R (a i)) :
      v b ∈ row R (w a) := by
    apply compatible a b
    intro j
    by_cases hj : j = i
    · subst j
      exact hb
    · exact ha j hj (b j)
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun b hb => ?_, ?_⟩
  · have h := compatibleAt (fun _ => b) hb
    rwa [hv.2.1.2] at h
  · intro heq
    have hslot (b : Fin n → B) (hb : b i ∈ row R (a i)) :
        v b ∈ row R (a i) :=
      heq ▸ compatibleAt b hb
    have hclosed : IsSubuniverse (oneOperationAlgebra v) (row R (a i)) := by
      intro σ b hb
      change (a i, v b) ∈ R
      have h := compatible (fun _ => a i) b hb
      rwa [hw.2.1.2] at h
    let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hv.1
    obtain ⟨j, hj⟩ := exists_ne i
    -- Repeat the first argument outside slot i and use the WNU slot identity
    -- to put an argument from the row at that slot in either input order.
    let children : Fin n → Term (oneOperationSignature n) (Fin 2) :=
      oneException i (.var 0) (.var 1)
    let t : Term (oneOperationSignature n) (Fin 2) := .app () children
    have ht (b : Fin 2 → B) :
        t.eval (oneOperationAlgebra v) b = v (oneException i (b 0) (b 1)) := by
      change v (fun k => (children k).eval (oneOperationAlgebra v) b) = _
      apply congrArg v
      funext k
      by_cases hk : k = i <;> simp [children, oneException, hk, Term.eval_var]
    have habs : IsBinaryAbsorber (oneOperationAlgebra v) (row R (a i)) := by
      apply (isBinaryAbsorber_iff _ _).mpr
      refine ⟨hclosed, hne, t, ?_⟩
      intro x hx y
      constructor
      · rw [ht]
        change v (oneException i x y) ∈ row R (a i)
        rw [hv.2.2 x y i j]
        exact hslot _ (by simpa [oneException, Ne.symm hj] using hx)
      · rw [ht]
        change v (oneException i y x) ∈ row R (a i)
        exact hslot _ (by simpa [oneException] using hx)
    have hfull : row R (w a) = Set.univ := heq.symm.trans (hba _ habs)
    apply hnot
    intro b
    have hb : b ∈ row R (w a) := by rw [hfull]; exact Set.mem_univ _
    exact hb

/-- Every nonempty center of a finite one-operation special WNU algebra absorbs
with a term of positive arity. -/
theorem IsOneOperationCenter.absorbs [Finite A] {w : (Fin n → A) → A} {C : Set A}
    (hC : IsOneOperationCenter w C) (hne : C.Nonempty) :
    Absorbs (oneOperationAlgebra w) C := by
  have hclosed := hC.isSubuniverse
  obtain ⟨hw, B, hfin, _, v, R, hv, hba, hR, hsub, rfl⟩ :=
    (isOneOperationCenter_iff w C).mp hC
  let : Finite B := hfin
  have hrows : ∀ a, (row R a).Nonempty := ((isSubdirect_iff R).mp hsub).1
  -- At depth d an output row that is still proper has more than d elements.
  have grow (d : Nat) :
      ∃ (k : Nat) (t : Term (oneOperationSignature n) (Fin k)), 0 < k ∧
        ∀ (i : Fin k) (a : Fin k → A), (∀ j ≠ i, a j ∈ fullRows R) →
          t.eval (oneOperationAlgebra w) a ∉ fullRows R →
          d < (row R (t.eval (oneOperationAlgebra w) a)).ncard := by
    induction d with
    | zero =>
      exact ⟨1, .var 0, Nat.zero_lt_one, fun _ a _ _ => (hrows (a 0)).ncard_pos⟩
    | succ d ih =>
      obtain ⟨k, t, hk, ht⟩ := ih
      let basic : Term (oneOperationSignature n) (Fin n) := .app () .var
      refine ⟨n * k, blockComposeTerm basic t, Nat.mul_pos hw.1.2.1.1 hk, ?_⟩
      intro i a ha hnot
      obtain ⟨⟨p, q⟩, rfl⟩ := finProdFinEquiv.surjective i
      let block (j : Fin n) (l : Fin k) := a (finProdFinEquiv (j, l))
      let b (j : Fin n) := t.eval (oneOperationAlgebra w) (block j)
      have heval : (blockComposeTerm basic t).eval (oneOperationAlgebra w) a = w b := by
        rw [eval_blockComposeTerm]
        rfl
      rw [heval] at hnot ⊢
      have hneBlock (j : Fin n) (l : Fin k) (h : (j, l) ≠ (p, q)) :
          block j l ∈ fullRows R :=
        ha _ (fun he => h (finProdFinEquiv.injective he))
      have hothers : ∀ j ≠ p, b j ∈ fullRows R := by
        intro j hj
        exact hclosed.eval_mem t (block j) (fun l => hneBlock j l (fun h => hj (congrArg Prod.fst h)))
      have hstrict := row_ssubset_of_not_full hw.1 hv.1 hba hR p b hothers (hrows _) hnot
      have hb : b p ∉ fullRows R := fun hp => hnot (fun y => hstrict.subset (hp y))
      have hsmall : d < (row R (b p)).ncard :=
        ht q (block p) (fun l hl => hneBlock p l (fun h => hl (congrArg Prod.snd h))) hb
      exact (Nat.succ_le_of_lt hsmall).trans_lt (Set.ncard_lt_ncard hstrict)
  obtain ⟨k, t, hk, ht⟩ := grow (Nat.card B)
  refine ⟨hclosed, hne, k, t, hk, fun i a ha => ?_⟩
  by_contra hnot
  exact (Set.ncard_le_card _).not_gt (ht i a ha hnot)

end TopicsUA.CSP
