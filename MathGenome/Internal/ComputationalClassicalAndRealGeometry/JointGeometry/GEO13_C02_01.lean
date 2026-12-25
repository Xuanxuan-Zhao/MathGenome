import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ResidueOrders
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PrimeSupport

/-! Prime cones and ordering separation (GEO13-C02-01). -/

namespace JointGeometry.GEO13

universe u

variable {A : Type u} [CommRing A]

theorem primeCones_residueOrder_bijOn :
    Set.BijOn (residuePullback (A := A)) Set.univ {P | IsPrimeCone P} :=
  residuePullback_bijOn

theorem exists_primeCone_of_properPreordering {T : Set A} (hT : IsProperPreordering T) :
    ∃ P : Set A, IsPrimeCone P ∧ T ⊆ P := by
  obtain ⟨P, hTP, hP⟩ := exists_maximal_properPreordering hT
  exact ⟨P, maximal_properPreordering_isPrimeCone hP, hTP⟩

theorem properPreordering_iff_exists_orderedField_evaluation {T : Set A}
    (hT : IsPreordering T) :
    IsProperPreordering T ↔
      ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
        (f : A →+* K), ∀ a ∈ T, 0 ≤ f a := by
  constructor
  · intro hproper
    obtain ⟨P, hP, hTP⟩ := exists_primeCone_of_properPreordering hproper
    obtain ⟨o, _, ho⟩ := primeCones_residueOrder_bijOn.surjOn hP
    let _ := o.isPrime
    let _ := o.order
    let _ := o.ordered
    refine ⟨FractionRing (A ⧸ o.ideal), inferInstance, o.order, o.ordered,
      residueEvaluation o.ideal, ?_⟩
    intro a ha
    change a ∈ residuePullback o
    rw [ho]
    exact hTP ha
  · rintro ⟨K, _, _, _, f, hf⟩
    refine ⟨hT, fun hneg => ?_⟩
    exact (not_le_of_gt (zero_lt_one : (0 : K) < 1)) (by simpa using hf (-1) hneg)

end JointGeometry.GEO13
