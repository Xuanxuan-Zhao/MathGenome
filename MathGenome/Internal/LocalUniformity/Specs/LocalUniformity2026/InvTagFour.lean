import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTags

open scoped BigOperators

namespace LocalUniformity.InvTagFourSpec

open GradedSpec InvTagsSpec InvExtensionSpec InvMultidegreeDataSpec InvSizeSpec

noncomputable section

universe u v

/-- The four factors in the rectangle use shifts zero, x, zero, x. -/
def rectangleOffset (x : ℝ) (j : Fin 4) : ℝ :=
  if j = 1 ∨ j = 3 then x else 0

/-- The logarithmic trajectory of the tagged model, written in its actual
group coordinates. The two supported components at each weight use the same
untagged term and the indicated linear combination of fractional parts. -/
def IsModelTrajectory {N : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {M : FilteredNilmanifold N t} {B : AdaptedIntegralBasis M d} {A : ℝ} {c : ℕ}
    (s : CoefficientLifts B A c)
    {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _))
    {m : ℕ} (constant : ∀ i : Fin (t + 1), InvRankDataSpec.Filtration.CoefficientSpace M.toFilteredLieGroup i)
    (amplitude : ∀ i : Fin (t + 1), Fin m → InvRankDataSpec.Filtration.CoefficientSpace M.toFilteredLieGroup i)
    (β : Fin m → ℝ) (h : ℤ) (p : G.space.AdaptedPolynomial) : Prop :=
  ∀ (n : ℝ) (a : Tag (totalDegreeSet 2 t)), index a ∈ squareZeroSupport →
    ((G.coordinates.symm (∑ i : Fin (t + 1), n ^ i.val • p.coefficient i) : Model L) a :
      N.Algebra) =
      n ^ (tagDegree a).val •
        (if index a 1 = 0 then (s.lift (tagDegree a) (constant (tagDegree a)) : N.Algebra)
         else ∑ j, Int.fract (β j * (h : ℝ)) •
           (s.lift (tagDegree a) (amplitude (tagDegree a) j) : N.Algebra))

/-- The signed four-coordinate product has a controlled model of degree at
most t - 1. The exponent is independent of the coefficients, the four shifts,
the choice of coordinates, and the translation of the two bases. -/
def fourFactorStatement : Prop :=
  ∀ t c : ℕ, ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} {M : FilteredNilmanifold N t}
      (B : AdaptedIntegralBasis M d) (s : CoefficientLifts B A c)
      {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
      (G : GridModel b q (squareZeroSupport : Set _))
      (ηplus : N.Algebra →ₗ[ℝ] ℝ)
      (ξ : InvRankDataSpec.Filtration.lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ)
      {k : ℕ} (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin k)),
      0 < t → UsesOriginalLayers M.toFilteredLieGroup L →
      IsControlledBasis b B A c → 0 < q → (q : ℝ) ≤ Q A c →
      ControlledModel G.basis A c → ControlledComponentCoordinates G A c →
      (∀ Z : InvRankDataSpec.Filtration.lieLayerSpace G.space.toFilteredLieGroup t,
        ξ Z = ηplus (GradedSpec.evaluate L (G.coordinates.symm (Z : G.group.Algebra)))) →
      InvPolySpec.IntegralFrequency G.space ξ →
      ControlledVectorObservable G.basis A c Θ → IsUnitVectorObservable Θ →
      HasVectorVerticalFrequency ξ Θ →
      ∀ (m : ℕ), ControlledCount A c m →
        ∀ (constant : ∀ i : Fin (t + 1), InvRankDataSpec.Filtration.CoefficientSpace M.toFilteredLieGroup i)
          (amplitude : ∀ i : Fin (t + 1), Fin m → InvRankDataSpec.Filtration.CoefficientSpace M.toFilteredLieGroup i)
          (β : Fin m → ℝ) (h : Fin 4 → ℤ) (p : Fin 4 → G.space.AdaptedPolynomial),
          h 0 + h 1 = h 2 + h 3 →
          (∀ j, Int.fract (β j * (h 0 : ℝ)) + Int.fract (β j * (h 1 : ℝ)) =
                Int.fract (β j * (h 2 : ℝ)) + Int.fract (β j * (h 3 : ℝ))) →
          (∀ j, IsModelTrajectory s G constant amplitude β (h j) (p j)) →
          ∀ (a : Fin 4 → Fin k) (x : ℝ),
            ∃ (P : NilpotentLieGroup.{0,0}) (Y : FilteredNilmanifold P (t - 1))
              (e : ℕ) (E : AdaptedIntegralBasis Y e)
              (r : Y.AdaptedPolynomial) (F : Y.Quotient → ℂ),
              ControlledModel E A C ∧ ControlledObservable E A C F ∧
              ∀ n : ℝ,
                let value := fun j : Fin 4 =>
                  Θ (QuotientGroup.mk ((p j).eval G.space (n + rectangleOffset x j))) (a j)
                F (QuotientGroup.mk (r.eval Y n)) =
                  value 0 * value 1 * conjugate (value 2 * value 3)

end

end LocalUniformity.InvTagFourSpec
