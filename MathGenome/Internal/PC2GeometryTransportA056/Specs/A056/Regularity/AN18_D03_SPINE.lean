import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.ConeProduct

open MeasureTheory Set
open scoped ENNReal
namespace A056.Varifold.SpineSpec

def statement : Prop :=
  ∀ {N m : ℕ} (C : Varifold (univ : Set (E N)) m), 1 ≤ m →
  C.val ≠ 0 → C.Stationary → C.IsIntegral → C.IsCone →
  (∀ y, C.HasTheta y (C.theta y) ∧ C.theta y < ∞ ∧ C.theta y ≤ C.theta 0 ∧
    (C.theta y = C.theta 0 ↔ C.TranslationInvariant y)) ∧
  ∃ L : Submodule ℝ (E N), (L : Set (E N)) = C.spine ∧
    Module.finrank ℝ L ≤ m ∧
    (∀ p ∈ C.val.support, L ≤ planeSubspace p.2 ∧ ConeProductSpec.joined L p.2) ∧
    (∃ W, ConeProductSpec.Factor L C W ∧
      (Module.finrank ℝ L = m → ∀ p ∈ W.support, p.1 = 0)) ∧
    (Module.finrank ℝ L = m ↔ ∃ (P : G N m) (k : ℕ), 0 < k ∧
      C.val = (k : ℝ≥0∞) • unitPlaneVarifold univ 0 P)

end A056.Varifold.SpineSpec
