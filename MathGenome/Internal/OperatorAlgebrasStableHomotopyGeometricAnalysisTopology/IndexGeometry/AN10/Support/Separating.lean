import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Separating
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Bicommutant

namespace IndexGeometry.AN10.C05
open IndexGeometry.AN10.Star
open ExpandedFA.OperatorTopology.DoubleCommutantProof
universe u

abbrev Separating : Spec.vectorPredicateType.{u} := Spec.Separating
abbrev CyclicVector : Spec.vectorPredicateType.{u} := Spec.CyclicVector

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cyclic_iff_separating_centralizer (M : StarSubalgebra ℂ (Operator H)) (ξ : H) :
    CyclicVector H M ξ ↔ Separating H (Set.centralizer (M : Set (Operator H))) ξ := by
  change Dense ((fun T : Operator H => T ξ) '' (M : Set (Operator H))) ↔ _
  constructor
  · intro hd T hT ht
    ext x
    apply closure_minimal _ (isClosed_eq T.continuous (continuous_const (y := (0 : H)))) (hd x)
    rintro _ ⟨A, hA, rfl⟩
    change (T * A) ξ = 0
    rw [← Set.mem_centralizer_iff.mp hT A hA, ContinuousLinearMap.mul_apply, ht, map_zero]
  · intro hs
    let ev : M →ₗ[ℂ] H :=
      { toFun := fun a => a.val ξ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let K := ev.range.topologicalClosure
    have inv : ∀ A ∈ M, ∀ x ∈ K, A x ∈ K := by
      intro A hA
      have h : ev.range.topologicalClosure ≤ K.comap A.toLinearMap := by
        apply Submodule.topologicalClosure_minimal
        · rintro _ ⟨b, rfl⟩
          change A (b.val ξ) ∈ K
          apply Submodule.le_topologicalClosure
          exact ⟨(⟨A, hA⟩ : M) * b, rfl⟩
        · exact (Submodule.isClosed_topologicalClosure _).preimage A.continuous
      exact fun _ hx => h hx
    have hc : 1 - K.starProjection ∈ Set.centralizer (M : Set (Operator H)) := by
      rw [Set.mem_centralizer_iff]
      intro A hA
      rw [mul_sub, sub_mul, mul_one, one_mul,
        starProjection_commutes_of_invariant K A (inv A hA) (inv _ (star_mem hA))]
    have hξ : ξ ∈ K := Submodule.le_topologicalClosure _ (show ξ ∈ ev.range from ⟨1, rfl⟩)
    have hp : 1 - K.starProjection = 0 := by
      apply hs _ hc
      change ξ - K.starProjection ξ = 0
      rw [Submodule.starProjection_eq_self_iff.mpr hξ, sub_self]
    intro x
    have hx : x ∈ K := by
      apply Submodule.starProjection_eq_self_iff.mp
      rw [← sub_eq_zero.mp hp]
      rfl
    refine closure_mono ?_ (show x ∈ closure (ev.range : Set H) from hx)
    rintro _ ⟨b, rfl⟩
    exact ⟨b.val, b.property, rfl⟩

theorem separating_iff_cyclic_commutant (M : StarSubalgebra ℂ (Operator H))
    (hM : isVonNeumann H M) (ξ : H) :
    Separating H M ξ ↔ CyclicVector H (Set.centralizer (M : Set (Operator H))) ξ := by
  obtain ⟨N, he, _⟩ := commutant_vonNeumann H (M : Set (Operator H)) (fun _ h => star_mem h)
  have h := cyclic_iff_separating_centralizer H N ξ
  rw [he, ← (isVonNeumann_iff_bicommutant H M).mp hM] at h
  exact h.symm

theorem cyclic_iff_separating_commutant (M : StarSubalgebra ℂ (Operator H))
    (_hM : isVonNeumann H M) (ξ : H) :
    CyclicVector H M ξ ↔ Separating H (Set.centralizer (M : Set (Operator H))) ξ :=
  cyclic_iff_separating_centralizer H M ξ

end IndexGeometry.AN10.C05
