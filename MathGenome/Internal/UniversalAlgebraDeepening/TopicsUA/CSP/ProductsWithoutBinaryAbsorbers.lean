import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Centers

/-! Finite products without proper binary absorbers. -/

namespace TopicsUA.CSP

open UniversalAlgebra

universe s u v

/-- Each coordinate can vary freely in a binary absorber when the factor has
no proper binary absorber and the basic operations satisfy the diagonal law. -/
theorem noProperBinaryAbsorberPi_of_idempotent
    {S : Signature.{s}} {I : Type v} [Finite I] {A : I → Type u}
    (M : ∀ i, Algebra S (A i))
    (hM : ∀ i (σ : S.Symbol) (a : A i), (M i).op σ (fun _ => a) = a)
    (hno : ∀ i, HasNoProperBinaryAbsorber (M i)) :
    HasNoProperBinaryAbsorber (Algebra.pi M) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  intro D hD
  obtain ⟨hclosed, ⟨a₀, ha₀⟩, t, htpos, ht⟩ := hD
  -- A line through a member of D inherits the same binary absorbing term.
  have hupdate (a : ∀ i, A i) (ha : a ∈ D) (i : I) (b : A i) :
      Function.update a i b ∈ D := by
    let f : Hom (M i) (Algebra.pi M) :=
      ⟨Function.update a i, by
        intro σ x
        funext j
        by_cases hj : j = i
        · subst j
          simp only [Algebra.pi, Function.update_self]
        · simp only [Algebra.pi, Function.update_of_ne hj]
          exact (hM j σ (a j)).symm⟩
    have hpre : IsBinaryAbsorber (M i) (f ⁻¹' D) := by
      refine ⟨f.isSubuniverse_preimage hclosed, ⟨a i, ?_⟩, t, htpos, ?_⟩
      · change Function.update a i (a i) ∈ D
        simpa only [Function.update_eq_self] using ha
      · intro k x hx
        change f (t.eval (M i) x) ∈ D
        rw [f.map_eval]
        exact ht k (f ∘ x) hx
    have hb : b ∈ f ⁻¹' D := by
      rw [hno i _ hpre]
      exact Set.mem_univ b
    exact hb
  -- Change the coordinates of a₀ to those of an arbitrary target one at a time.
  apply Set.eq_univ_of_forall
  intro b
  have hmem (J : Finset I) : (fun i => if i ∈ J then b i else a₀ i) ∈ D := by
    induction J using Finset.induction_on with
    | empty => simpa using ha₀
    | insert i J _ ih =>
      have h := hupdate _ ih i (b i)
      have heq : (fun j => if j ∈ insert i J then b j else a₀ j) =
          Function.update (fun j => if j ∈ J then b j else a₀ j) i (b i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · simp [Finset.mem_insert, hj]
      rwa [heq]
  simpa using hmem Finset.univ

/-- CS18. A finite product of algebras with a common designated special WNU
operation has no proper binary absorber if its factors have none. -/
theorem noProperBinaryAbsorberPi
    {S : Signature.{s}} {I : Type v} [Finite I] {A : I → Type u}
    [∀ i, Nonempty (A i)] (M : ∀ i, Algebra S (A i)) (w : S.Symbol)
    (hM : ∀ i (σ : S.Symbol) (a : A i), (M i).op σ (fun _ => a) = a)
    (_hw : ∀ i, IsSpecialWNU ((M i).op w))
    (hno : ∀ i, HasNoProperBinaryAbsorber (M i)) :
    HasNoProperBinaryAbsorber (Algebra.pi M) :=
  noProperBinaryAbsorberPi_of_idempotent M hM hno

end TopicsUA.CSP
