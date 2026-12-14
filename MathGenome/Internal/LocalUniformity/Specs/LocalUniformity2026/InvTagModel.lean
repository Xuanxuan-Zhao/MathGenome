import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTagModelAlgebra

open scoped BigOperators

namespace LocalUniformity.InvTagModelSpec

open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvExtensionSpec InvSizeSpec
open InvRankDataSpec.Filtration

noncomputable section

universe u v

/-- The degree-t rank drop for each coordinate of the model in (S.1).
The model and the rational direction spaces are fixed before varying the real
coefficients and the adapted trajectory. -/
def rankReductionStatement : Prop :=
  ∀ t c : ℕ, ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (X : FilteredNilmanifold N t)
      (B : AdaptedIntegralBasis X d) (l : ℕ)
      (η : lastBracketSpace X.toFilteredLieGroup l →ₗ[ℝ] ℝ)
      (s : CoefficientLifts B A c),
      0 < t → 0 < l → RankAtMost X.toFilteredLieGroup l → ControlledModel B A c →
      ∀ (W L P : ∀ i, Submodule ℝ (CoefficientSpace X.toFilteredLieGroup i)),
        (∀ i, L i ≤ W i) → (∀ i, P i ≤ W i) →
        (∀ i : Fin (t + 1), 0 < i.val →
          ControlledLiftedSpace s i (W i) ∧ ControlledLiftedSpace s i (L i) ∧
            ControlledLiftedSpace s i (P i)) →
        PetalCondition X.toFilteredLieGroup η W L P →
        ∀ (ηplus : N.Algebra →ₗ[ℝ] ℝ)
          (D : Filtration N (totalDegreeSet 2 t)) (b : ComponentBases D) (q : ℕ)
          (G : GridModel b q (squareZeroSupport : Set _))
          (ξ : lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ)
          (r : ℕ) (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin r)),
          (∀ Z : lastBracketSpace X.toFilteredLieGroup l, ηplus (Z : N.Algebra) = η Z) →
          UsesOriginalLayers X.toFilteredLieGroup D →
          IsControlledBasis b B A c → 0 < q → (q : ℝ) ≤ Q A c →
          ControlledModel G.basis A c → ControlledComponentCoordinates G A c →
          (∀ Z : lieLayerSpace G.space.toFilteredLieGroup t,
            ξ Z = ηplus (GradedSpec.evaluate D (G.coordinates.symm (Z : G.group.Algebra)))) →
          ControlledVectorObservable G.basis A c Θ → IsUnitVectorObservable Θ →
          HasVectorVerticalFrequency ξ Θ →
          ∀ (m : ℕ), ControlledCount A c m →
            ∀ (constant : ∀ i : Fin (t + 1), CoefficientSpace X.toFilteredLieGroup i)
              (amplitude : ∀ i : Fin (t + 1), Fin m → CoefficientSpace X.toFilteredLieGroup i)
              (β : Fin m → ℝ) (h : ℤ)
              (p : ∀ i : Fin (t + 1), CoefficientSpace X.toFilteredLieGroup i),
              (∀ i : Fin (t + 1), constant i ∈ W i) → (∀ (i : Fin (t + 1)) j, amplitude i j ∈ L i) →
              (∀ i : Fin (t + 1), p i ∈ P i) →
              ∀ (u : X.AdaptedPolynomial) (v : G.space.AdaptedPolynomial)
                (F : X.Quotient → ℂ),
                u.eval X 0 = 1 → v.eval G.space 0 = 1 →
                (∀ i : Fin (t + 1), 0 < i.val →
                  projectedCoefficient u i =
                    constant i + (∑ j, Int.fract (β j * (h : ℝ)) • amplitude i j) + p i) →
                (∀ (n : ℝ) (a : Tag (totalDegreeSet 2 t)), index a ∈ squareZeroSupport →
                  ((G.coordinates.symm (∑ i : Fin (t + 1), n ^ i.val • v.coefficient i) :
                    Model D) a : N.Algebra) =
                    n ^ (tagDegree a).val •
                      (if index a 1 = 0 then (s.lift (tagDegree a) (constant (tagDegree a)) : N.Algebra)
                       else ∑ j, Int.fract (β j * (h : ℝ)) •
                         (s.lift (tagDegree a) (amplitude (tagDegree a) j) : N.Algebra))) →
                ControlledObservable B A c F → InvPolySpec.HasVerticalFrequency X η F →
                ∀ a : Fin r, ∃ R : InvRankDataSpec.Nilsequence.{u,v} t,
                  R.IsControlled A C ∧ RankAtMost R.manifold.toFilteredLieGroup (l - 1) ∧
                    ∀ n : ℝ,
                      R.observable (QuotientGroup.mk (R.trajectory.eval R.manifold n)) =
                        F (QuotientGroup.mk (u.eval X n)) *
                          conjugate (Θ (QuotientGroup.mk (v.eval G.space n)) a)

end

end LocalUniformity.InvTagModelSpec
