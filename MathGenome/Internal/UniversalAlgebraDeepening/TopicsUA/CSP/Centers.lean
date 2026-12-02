import Mathlib.Data.Fintype.EquivFin
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Absorption
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.OperationIdentities
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.LocalPolynomials

/-! Polynomial completeness, centers, and PC quotients. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v

variable {S : Signature.{s}} {A : Type u} {B : Type v} {n : Nat}

/-- Every operation of positive arity is a term operation with parameters. -/
def IsPolynomiallyComplete (M : Algebra S A) : Prop :=
  ∀ (k : Nat), 0 < k → ∀ f : (Fin k → A) → A, Tame.IsPolynomial M f

/-- A nonempty subalgebra admitting a binary absorbing term. -/
def IsBinaryAbsorber (M : Algebra S A) (U : Set A) : Prop :=
  IsSubuniverse M U ∧ U.Nonempty ∧ ∃ t : Term S (Fin 2), AbsorbsWith M U t

theorem isBinaryAbsorber_iff (M : Algebra S A) (U : Set A) :
    IsBinaryAbsorber M U ↔ IsSubuniverse M U ∧ U.Nonempty ∧
      ∃ t : Term S (Fin 2), ∀ a ∈ U, ∀ b : A,
        t.eval M ![a, b] ∈ U ∧ t.eval M ![b, a] ∈ U := by
  constructor
  · rintro ⟨hU, hne, t, -, ht⟩
    refine ⟨hU, hne, t, fun a ha b => ⟨ht 1 ![a, b] ?_, ht 0 ![b, a] ?_⟩⟩
    · rw [Fin.forall_fin_two]
      exact ⟨fun _ => ha, fun h => (h rfl).elim⟩
    · rw [Fin.forall_fin_two]
      exact ⟨fun h => (h rfl).elim, fun _ => ha⟩
  · rintro ⟨hU, hne, t, ht⟩
    refine ⟨hU, hne, t, by decide, ?_⟩
    intro i a
    have heq : ![a 0, a 1] = a :=
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ha
      rw [← heq]
      exact (ht (a 1) (ha 1 (by decide)) (a 0)).2
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      intro ha
      rw [← heq]
      exact (ht (a 0) (ha 0 (by decide)) (a 1)).1

/-- Every binary absorber of the algebra is the whole carrier. -/
def HasNoProperBinaryAbsorber (M : Algebra S A) : Prop :=
  ∀ U : Set A, IsBinaryAbsorber M U → U = Set.univ

/-- The elements on the left related to every element on the right. -/
def fullRows (R : Set (A × B)) : Set A :=
  {a | ∀ b : B, (a, b) ∈ R}

theorem fullRows_isSubuniverse {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)}
    (hN : IsIdempotentAlgebra N) (hR : IsCompatibleRelation M N R) :
    IsSubuniverse M (fullRows R) := by
  intro σ a ha b
  have h := hR σ (fun i => (a i, b)) (fun i => ha i b)
  change (M.op σ a, N.op σ (fun _ => b)) ∈ R at h
  rwa [(hN σ).2 b] at h

/-- Full rows of a compatible subdirect relation from a finite idempotent algebra to a
finite, nonempty algebra. The symbol `w` designates the special WNU operation in both. -/
def IsCenter [Finite A] (M : Algebra S A) (w : S.Symbol) (C : Set A) : Prop :=
  (∀ (σ : S.Symbol) (a : A), M.op σ (fun _ => a) = a) ∧ IsSpecialWNU (M.op w) ∧
    ∃ B : Type u, Finite B ∧ Nonempty B ∧
      ∃ (N : Algebra S B) (R : Set (A × B)),
        IsSpecialWNU (N.op w) ∧ HasNoProperBinaryAbsorber N ∧
          IsCompatibleRelation M N R ∧ IsSubdirect R ∧ C = fullRows R

/-- A witnessing algebra can have a carrier in any universe. -/
theorem isCenter_of_witness [Finite A] [Finite B] [Nonempty B]
    {M : Algebra S A} {N : Algebra S B} {w : S.Symbol} {R : Set (A × B)}
    (hM : ∀ (σ : S.Symbol) (a : A), M.op σ (fun _ => a) = a)
    (hMW : IsSpecialWNU (M.op w))
    (hNW : IsSpecialWNU (N.op w)) (hN : HasNoProperBinaryAbsorber N)
    (hR : IsCompatibleRelation M N R) (hsub : IsSubdirect R) :
    IsCenter M w (fullRows R) := by
  obtain ⟨k, ⟨enumerate⟩⟩ := Finite.exists_equiv_fin B
  let D := ULift.{u} (Fin k)
  let e : B ≃ D := enumerate.trans Equiv.ulift.symm
  let P : Algebra S D := ⟨fun σ a => e (N.op σ (e.symm ∘ a))⟩
  let f : Hom N P :=
    ⟨e, fun σ a => by
      change e (N.op σ a) = e (N.op σ (fun i => e.symm (e (a i))))
      simp only [Equiv.symm_apply_apply]⟩
  have hop (a : Fin (S.arity w) → D) :
      P.op w a = e (N.op w (e.symm ∘ a)) := rfl
  have hexception (i : Fin (S.arity w)) (x y : D) :
      e.symm ∘ oneException i x y = oneException i (e.symm x) (e.symm y) := by
    funext j
    by_cases hj : j = i <;> simp [Function.comp_apply, oneException, hj]
  have hPW : IsSpecialWNU (P.op w) := by
    obtain ⟨⟨hn, ⟨hp, hdiag⟩, hslots⟩, hspecial⟩ := hNW
    refine ⟨⟨hn, ⟨hp, ?_⟩, ?_⟩, ?_⟩
    · intro x
      change e (N.op w (fun _ => e.symm x)) = x
      rw [hdiag, e.apply_symm_apply]
    · intro x y i j
      simpa only [hop, hexception] using congrArg e (hslots (e.symm x) (e.symm y) i j)
    · intro i x y
      simp only [hop, hexception, e.symm_apply_apply, hspecial]
  have hP : HasNoProperBinaryAbsorber P := by
    intro U hU
    obtain ⟨hU, hUne, t, hpos, ht⟩ := hU
    have hpre : IsBinaryAbsorber N (f ⁻¹' U) := by
      refine ⟨?_, ?_, t, hpos, ?_⟩
      · intro σ a ha
        change f (N.op σ a) ∈ U
        rw [f.map_op]
        exact hU σ _ ha
      · obtain ⟨d, hd⟩ := hUne
        refine ⟨e.symm d, ?_⟩
        change e (e.symm d) ∈ U
        rwa [e.apply_symm_apply]
      · intro i a ha
        change f (t.eval N a) ∈ U
        rw [f.map_eval]
        exact ht i _ ha
    apply Set.eq_univ_of_forall
    intro d
    have hd : e.symm d ∈ f ⁻¹' U := by rw [hN _ hpre]; exact Set.mem_univ _
    change e (e.symm d) ∈ U at hd
    rwa [e.apply_symm_apply] at hd
  let L : Set (A × D) := {p | (p.1, e.symm p.2) ∈ R}
  have hL : IsCompatibleRelation M P L := by
    intro σ a ha
    change (M.op σ (fun i => (a i).1),
      e.symm (e (N.op σ (fun i => e.symm (a i).2)))) ∈ R
    rw [e.symm_apply_apply]
    exact hR σ (fun i => ((a i).1, e.symm (a i).2)) ha
  have hLsub : IsSubdirect L := by
    obtain ⟨hleft, hright⟩ := (isSubdirect_iff R).mp hsub
    refine (isSubdirect_iff L).mpr ⟨?_, fun d => hright (e.symm d)⟩
    intro a
    obtain ⟨b, hb⟩ := hleft a
    refine ⟨e b, ?_⟩
    change (a, e.symm (e b)) ∈ R
    rwa [e.symm_apply_apply]
  refine ⟨hM, hMW, D, inferInstance, ‹Nonempty B›.map e, P, L, hPW, hP, hL, hLsub, ?_⟩
  ext a
  constructor
  · intro ha d
    exact ha (e.symm d)
  · intro ha b
    have hb := ha (e b)
    change (a, e.symm (e b)) ∈ R at hb
    rwa [e.symm_apply_apply] at hb

/-- The center predicate specialized to the signature whose only operation is `w`. -/
abbrev IsOneOperationCenter [Finite A] (w : (Fin n → A) → A) (C : Set A) : Prop :=
  IsCenter (oneOperationAlgebra w) () C

theorem isOneOperationCenter_iff [Finite A] (w : (Fin n → A) → A) (C : Set A) :
    IsOneOperationCenter w C ↔ IsSpecialWNU w ∧
      ∃ B : Type u, Finite B ∧ Nonempty B ∧
        ∃ (v : (Fin n → B) → B) (R : Set (A × B)),
          IsSpecialWNU v ∧ HasNoProperBinaryAbsorber (oneOperationAlgebra v) ∧
            IsCompatibleRelation (oneOperationAlgebra w) (oneOperationAlgebra v) R ∧
            IsSubdirect R ∧ C = fullRows R := by
  constructor
  · rintro ⟨_, hw, B, hfin, hne, N, R, hv, hba, hR, hsd, hC⟩
    exact ⟨hw, B, hfin, hne, N.op (), R, hv, hba, hR, hsd, hC⟩
  · rintro ⟨hw, B, hfin, hne, v, R, hv, hba, hR, hsd, hC⟩
    exact ⟨fun _ => hw.1.2.1.2, hw, B, hfin, hne, oneOperationAlgebra v, R, hv, hba, hR,
      hsd, hC⟩

theorem IsOneOperationCenter.isSubuniverse [Finite A]
    {w : (Fin n → A) → A} {C : Set A} (hC : IsOneOperationCenter w C) :
    IsSubuniverse (oneOperationAlgebra w) C := by
  obtain ⟨_, B, _, _, v, R, hv, _, hR, _, rfl⟩ := (isOneOperationCenter_iff w C).mp hC
  exact fullRows_isSubuniverse (fun _ => hv.1.2.1) hR

/-- Every nonempty center of the algebra is the whole carrier. -/
def HasNoProperCenter [Finite A] (M : Algebra S A) (w : S.Symbol) : Prop :=
  ∀ C : Set A, IsCenter M w C → C.Nonempty → C = Set.univ

/-- The algebra on the congruence classes is nontrivial, polynomially complete,
and has neither a nonempty proper binary absorber nor a nonempty proper center. -/
def IsPCQuotient [Finite A] {M : Algebra S A} (w : S.Symbol) (θ : Congruence M) : Prop :=
  let Q := θ.quotientAlgebra
  Nontrivial (Quotient θ.toSetoid) ∧ IsPolynomiallyComplete Q ∧
    HasNoProperBinaryAbsorber Q ∧ HasNoProperCenter Q w

end TopicsUA.CSP
