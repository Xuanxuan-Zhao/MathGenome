import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TangentConeData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldData

open MeasureTheory Set
open scoped ENNReal
namespace A056.Varifold

def TranslationInvariant {N m : ℕ} (C : Varifold (univ : Set (E N)) m) (y : E N) : Prop :=
  C.val.map (fun z => (⟨z.1.val + y, mem_univ _⟩, z.2) :
    GrassmannBundle (univ : Set (E N)) m → GrassmannBundle (univ : Set (E N)) m) = C.val

namespace TranslationSpineSpec

def statement : Prop :=
  ∀ {N m : ℕ} (C : Varifold (univ : Set (E N)) m), 1 ≤ m →
  C.val ≠ 0 → C.Stationary → C.IsIntegral → C.IsCone →
  (∀ y, C.HasTheta y (C.theta y) ∧ C.theta y < ∞ ∧ C.theta y ≤ C.theta 0 ∧
    (C.theta y = C.theta 0 ↔ C.TranslationInvariant y)) ∧
  ∃ L : Submodule ℝ (E N), (L : Set (E N)) = C.spine ∧
    (∀ z ∈ C.val.support, L ≤ planeSubspace z.2) ∧ Module.finrank ℝ L ≤ m

end TranslationSpineSpec
end A056.Varifold
