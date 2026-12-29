import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace A056.CompactFieldFlowSpec
open Set Filter Topology

/-- A compactly supported field on U is represented by its zero extension.
Time reversal supplies both inverse identities and C¹ regularity of the inverse. -/
def exists_flow : Prop :=
  ∀ {N : ℕ} {U : Set (E N)}, IsOpen U → ∀ X : E N → E N,
    ContDiffOn ℝ 1 X U → HasCompactSupport X → tsupport X ⊆ U →
    ∃ (a : ℝ) (F : ℝ → E N → E N), 0 < a ∧ F 0 = id ∧
      (∀ t, |t| < a →
        ContDiff ℝ 1 (F t) ∧ MapsTo (F t) U U ∧
        Function.LeftInverse (F (-t)) (F t) ∧
        (∀ x, x ∉ tsupport X → F t x = x) ∧
        (∀ x, HasDerivAt (fun s => F s x) (X (F t x)) t) ∧
        (∀ s, |s| < a → |s + t| < a → ∀ x, F (s + t) x = F s (F t x))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ tsupport X,
        ‖fderiv ℝ (F t) x - ContinuousLinearMap.id ℝ (E N) -
          t • fderiv ℝ X x‖ ≤ ε * |t|)
end A056.CompactFieldFlowSpec
