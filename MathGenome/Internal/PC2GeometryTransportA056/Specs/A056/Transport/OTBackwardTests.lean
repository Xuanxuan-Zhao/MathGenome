import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTVelocityFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set Function
open scoped NNReal ContDiff

namespace A056.OTBackwardTests

/-- The derivative along (1,v) expresses the transport equation, including
one-sided derivatives at the ends of the strip. -/
def backwardTestsSpec : Prop :=
  ∀ {d : ℕ} {a b : ℝ} (v : ℝ → E d → E d) (K : ℝ≥0)
    (S : ℝ → ℝ → E d → E d) (C : ℝ≥0),
    ContDiffOn ℝ ∞ (uncurry v) (Icc a b ×ˢ univ) →
    (∀ r ∈ Icc a b, LipschitzWith K (v r)) →
    (∀ s ∈ Icc a b, ∀ x, S s s x = x) →
    (∀ s ∈ Icc a b, ∀ x r, r ∈ Icc a b →
      HasDerivWithinAt (fun u => S s u x) (v r (S s r x)) (Icc a b) r) →
    (∀ s ∈ Icc a b, ∀ r ∈ Icc a b, ∀ u ∈ Icc a b, ∀ x,
      S r u (S s r x) = S s u x) →
    (∀ s ∈ Icc a b, ∀ r ∈ Icc a b, LipschitzWith C (S s r)) →
    (∀ s ∈ Icc a b, ∀ r ∈ Icc a b, ∀ x, ‖S s r x‖ ≤ C * (1 + ‖x‖)) →
    ∀ t ∈ Icc a b, ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let ψ := fun p : ℝ × E d => φ (S p.1 t p.2)
      ContDiffOn ℝ 1 ψ (Icc a b ×ˢ univ) ∧
      (∃ L : Set (E d), IsCompact L ∧ ∀ s ∈ Icc a b, ∀ x ∉ L, ψ (s,x) = 0) ∧
      (∀ x, ψ (t,x) = φ x) ∧
      ∀ s ∈ Icc a b, ∀ x, ∃ D : ℝ × E d →L[ℝ] ℝ,
        HasFDerivWithinAt ψ D (Icc a b ×ˢ univ) (s,x) ∧ D (1, v s x) = 0

end A056.OTBackwardTests
