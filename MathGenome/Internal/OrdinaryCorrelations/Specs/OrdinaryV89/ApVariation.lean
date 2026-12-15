import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPicard

open Set Metric
open scoped ContDiff

namespace OrdinaryV89.ApVariation

/-- Smooth local solutions in coordinates, and the variational equation for each
parameter direction. Applying the total derivative of the vector field to the
pair of directions is the sum of its two partial derivatives. -/
def statement : Prop :=
  ∀ {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P],
  ∀ (f : E × P → E) (x₀ : P → E) (u₀ : P) (K : Set E),
    (∃ V : Set (E × P), IsOpen V ∧ (x₀ u₀, u₀) ∈ V ∧ ContDiffOn ℝ ∞ f V) →
    (∃ W : Set P, IsOpen W ∧ u₀ ∈ W ∧ ContDiffOn ℝ ∞ x₀ W) →
    x₀ u₀ ∈ interior K →
    ∃ r ρ T : ℝ, 0 < r ∧ 0 < ρ ∧ 0 < T ∧
      let B := closedBall (x₀ u₀) r
      let U := ball u₀ ρ
      let I := Icc (-T) T
      B ⊆ K ∧
      ∃ x : P → ℝ → E,
        ContDiffOn ℝ ∞ (fun p : P × ℝ ↦ x p.1 p.2) (U ×ˢ I) ∧
        (∀ u ∈ U, MapsTo (x u) I B ∧
          ∀ t ∈ I, x u t = x₀ u + ∫ v in (0 : ℝ)..t, f (x u v, u)) ∧
        ∀ u ∈ U, ∀ d : P,
          let w : ℝ → E := fun t ↦ fderiv ℝ (fun a ↦ x a t) u d
          let rhs : ℝ → E → E := fun t y ↦ fderiv ℝ f (x u t, u) (y, d)
          ContinuousOn w I ∧
          (∀ t ∈ I, HasFDerivAt (fun a ↦ x a t) (fderiv ℝ (fun a ↦ x a t) u) u) ∧
          (∀ t ∈ I, w t = fderiv ℝ x₀ u d + ∫ v in (0 : ℝ)..t, rhs v (w v)) ∧
          (∀ y : ℝ → E, ContinuousOn y I →
            (∀ t ∈ I, y t = fderiv ℝ x₀ u d + ∫ v in (0 : ℝ)..t, rhs v (y v)) →
            EqOn y w I)

end OrdinaryV89.ApVariation
