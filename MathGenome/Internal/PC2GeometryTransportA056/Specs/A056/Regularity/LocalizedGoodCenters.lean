import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RelativeMaximal
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_RADIAL

open MeasureTheory Metric Set
open scoped ENNReal

namespace A056.Varifold.LocalizedGoodCentersSpec

def localizedGoodCenters : Prop :=
  ∀ N : ℕ, ∃ C : ℕ, ∀ {m : ℕ} {U : Set (E N)} (V : Varifold U m), 1 ≤ m →
    ∀ ν : Measure U, V.HasFirstVariationNorm ν →
    ∀ O O' : Set (E N), IsOpen O → IsCompact (closure O) → closure O ⊆ O' →
      IsOpen O' → IsCompact (closure O') → closure O' ⊆ U →
    ∀ R A b : ℝ, 0 < R → R ≤ 1 → (∀ x ∈ closure O, ball x R ⊆ O') →
      0 < A → 0 < b →
    ∃ D : Set (E N), MeasurableSet D ∧ D ⊆ O ∧
      V.ambientWeight D ≤ C * ν (Subtype.val ⁻¹' O') / ENNReal.ofReal A ∧
      ∀ x ∈ O \ D, ENNReal.ofReal b ≤ V.lowerTheta x →
        ∀ s ∈ Ioo 0 R, ENNReal.ofReal b * ENNReal.ofReal (Real.exp (-(A*s))) *
          ω m * ENNReal.ofReal s ^ m ≤ V.ballMass x s

end A056.Varifold.LocalizedGoodCentersSpec
