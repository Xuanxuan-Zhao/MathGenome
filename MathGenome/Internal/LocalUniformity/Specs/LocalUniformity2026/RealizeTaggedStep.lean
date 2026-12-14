import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTagModel
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTagFour
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTwoVariable

open scoped BigOperators

namespace LocalUniformity.RealizeTaggedStepSpec

open GradedSpec InvTagsSpec InvTagModelSpec InvMultidegreeDataSpec InvExtensionSpec
open InvRankDataSpec InvRankDataSpec.Filtration InvSizeSpec

noncomputable section

universe u v

/-- The prepared coefficients admit one tagged unit vector. Its coordinates
have fixed two-variable realizations, and the same evaluations give both the
rank-reduced residuals and the lower-degree four-factor tests. -/
def realizationStatement : Prop :=
  ∀ t C : ℕ, ∃ D : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (M : FilteredNilmanifold N t)
      (B : AdaptedIntegralBasis M d) (l : ℕ)
      (η : lastBracketSpace M.toFilteredLieGroup l →ₗ[ℝ] ℝ)
      (s : CoefficientLifts B A C),
      0 < t → 0 < l → RankAtMost M.toFilteredLieGroup l →
      ControlledModel B A C → InvPolySpec.IntegralFrequency M η →
      (∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (lastBracketSpace M.toFilteredLieGroup l)),
        InvUnitSpec.ControlledCentralBasis B A C a ∧ ∀ j, |η (a j)| ≤ Q A C) →
      ∀ (W L P : ∀ i, Submodule ℝ (CoefficientSpace M.toFilteredLieGroup i)),
        (∀ i, L i ≤ W i) → (∀ i, P i ≤ W i) →
        (∀ i : Fin (t + 1), 0 < i.val →
          ControlledLiftedSpace s i (W i) ∧ ControlledLiftedSpace s i (L i) ∧
            ControlledLiftedSpace s i (P i)) →
        PetalCondition M.toFilteredLieGroup η W L P →
        ∀ (m : ℕ), ControlledCount A C m →
          ∀ (constant : ∀ i : Fin (t + 1), CoefficientSpace M.toFilteredLieGroup i)
            (amplitude : ∀ i : Fin (t + 1), Fin m → CoefficientSpace M.toFilteredLieGroup i)
            (β lo hi : Fin m → ℝ) (H : Finset ℕ)
            (petal : ℕ → ∀ i : Fin (t + 1), CoefficientSpace M.toFilteredLieGroup i)
            (u : ℕ → M.AdaptedPolynomial) (F : ℕ → M.Quotient → ℂ),
            (∀ i : Fin (t + 1), constant i ∈ W i) →
            (∀ (i : Fin (t + 1)) j, amplitude i j ∈ L i) →
            (∀ h ∈ H, ∀ i : Fin (t + 1), petal h i ∈ P i) →
            (∀ h ∈ H, (u h).eval M 0 = 1) →
            (∀ h ∈ H, ∀ i : Fin (t + 1), 0 < i.val →
              InvRankDataSpec.Filtration.projectedCoefficient (u h) i =
                constant i + (∑ j, Int.fract (β j * (h : ℝ)) • amplitude i j) + petal h i) →
            (∀ h ∈ H, ControlledObservable B A C (F h) ∧
              InvPolySpec.HasVerticalFrequency M η (F h)) →
            (∀ j, hi j - lo j ≤ 1 / 20) →
            (∀ h ∈ H, ∀ j, Int.fract (β j * (h : ℝ)) ∈ Set.Icc (lo j) (hi j)) →
            (∀ h : Fin 4 → ℕ, (∀ j, h j ∈ H) → h 0 + h 1 = h 2 + h 3 →
              ∀ j, Int.fract (β j * (h 0 : ℝ)) + Int.fract (β j * (h 1 : ℝ)) =
                Int.fract (β j * (h 2 : ℝ)) + Int.fract (β j * (h 3 : ℝ))) →
            ∃ (J : InvMultidegreeDataSpec.Filtration N (totalDegreeSet 2 t))
              (b : ComponentBases J) (q : ℕ) (G : GridModel b q (squareZeroSupport : Set _))
              (ξ : lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ)
              (r : ℕ) (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin r))
              (p : ℕ → G.space.AdaptedPolynomial),
              ControlledModel G.basis A D ∧ ControlledComponentCoordinates G A D ∧
              InvPolySpec.IntegralFrequency G.space ξ ∧
              ControlledVectorObservable G.basis A D Θ ∧ IsUnitVectorObservable Θ ∧
              HasVectorVerticalFrequency ξ Θ ∧
              (∀ h ∈ H, (p h).eval G.space 0 = 1 ∧
                InvTagFourSpec.IsModelTrajectory s G constant amplitude β h (p h)) ∧
              let value (h : ℕ) (n : ℝ) (a : Fin r) :=
                Θ (QuotientGroup.mk ((p h).eval G.space n)) a
              (∀ a : Fin r, ∃ ψ : ShiftTest.{0,0} t,
                ψ.ambientDegree = t + 1 ∧ ψ.IsControlled A D ∧
                  ∀ h ∈ H, ∀ n : ℤ, ψ.eval h n = value h (n : ℝ) a) ∧
              (∀ h ∈ H, ∀ a : Fin r, ∃ R : Nilsequence.{u,v} t,
                R.IsControlled A D ∧ RankAtMost R.manifold.toFilteredLieGroup (l - 1) ∧
                  ∀ n : ℝ, R.observable (QuotientGroup.mk (R.trajectory.eval R.manifold n)) =
                    F h (QuotientGroup.mk ((u h).eval M n)) * conjugate (value h n a)) ∧
              (∀ h : Fin 4 → ℕ, (∀ j, h j ∈ H) → h 0 + h 1 = h 2 + h 3 →
                ∀ (a : Fin 4 → Fin r) (x : ℤ),
                  IsControlledNilsequence.{0,0} A D (t - 1) (fun n =>
                    value (h 0) n (a 0) * value (h 1) ((n + x : ℤ) : ℝ) (a 1) *
                      conjugate (value (h 2) n (a 2) * value (h 3) ((n + x : ℤ) : ℝ) (a 3))))

end

end LocalUniformity.RealizeTaggedStepSpec
