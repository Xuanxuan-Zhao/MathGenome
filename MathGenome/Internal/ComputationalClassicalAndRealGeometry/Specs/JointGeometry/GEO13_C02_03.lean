import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones

/-! Ordered-field feasibility and its certificates (GEO13-C02-03). -/

namespace Specs.JointGeometry.GEO13

universe u

/-- A preordering, an ideal and a submonoid admit a compatible evaluation
exactly when there is no certificate of infeasibility. -/
def exists_orderedField_evaluation_iff_no_certificate : Prop :=
  ∀ {A : Type u} [CommRing A] (T : Set A) (I : Ideal A) (S : Submonoid A),
    IsPreordering T →
    ((∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
        (f : A →+* K),
        (∀ t ∈ T, 0 ≤ f t) ∧ (∀ i ∈ I, f i = 0) ∧ (∀ s ∈ S, f s ≠ 0)) ↔
      ¬ ∃ s ∈ S, ∃ t ∈ T, ∃ i ∈ I, s ^ 2 + t + i = 0)

/-- Compatible evaluations correspond in existence to prime cones containing the
preordering, with support containing the ideal and disjoint from the submonoid. -/
def exists_orderedField_evaluation_iff_exists_primeCone : Prop :=
  ∀ {A : Type u} [CommRing A] (T : Set A) (I : Ideal A) (S : Submonoid A),
    ((∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K)
        (f : A →+* K),
        (∀ t ∈ T, 0 ≤ f t) ∧ (∀ i ∈ I, f i = 0) ∧ (∀ s ∈ S, f s ≠ 0)) ↔
      ∃ P : Set A, IsPrimeCone P ∧ T ⊆ P ∧ (I : Set A) ⊆ coneSupport P ∧
        Disjoint (S : Set A) (coneSupport P))

end Specs.JointGeometry.GEO13
