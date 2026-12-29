import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTHamiltonJacobi

open scoped NNReal RealInnerProductSpace ContDiff

namespace A056.OTSmoothHJSpec

/-- Uniform smooth approximation on interior time intervals. The vector g
represents the spatial gradient through the joint differential. -/
def approximation : Prop :=
  ∀ {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}, BddBelow (Set.range f) →
    BddAbove (Set.range f) → LipschitzWith L f →
    ∀ {s t : ℝ}, s < t → ∀ a b : ℝ, s < a → a ≤ b → b < t →
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ F : ℝ × E n → ℝ,
      ContDiff ℝ ∞ F ∧
      (∀ p, |F p| ≤ C ∧ ‖fderiv ℝ F p‖ ≤ C) ∧
      ∀ r ∈ Set.Icc a b, ∀ x : E n,
        |F (r,x) - hopfLax (r-s) f x| ≤ ε ∧
        ∃ g : E n, (∀ v : E n, fderiv ℝ F (r,x) (0,v) = ⟪g, v⟫) ∧
          fderiv ℝ F (r,x) (1,0) + ‖g‖ ^ 2 / 2 ≤ 0

end A056.OTSmoothHJSpec
