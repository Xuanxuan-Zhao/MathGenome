import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_RADIAL

open MeasureTheory Set
namespace A056.Varifold.RadialHomogeneitySpec

def support : Prop :=
  ∀ {N m : ℕ} (V : Varifold (univ : Set (E N)) m) (a : E N), 1 ≤ m →
  V.Stationary → (∀ r s : ℝ, 0 < r → 0 < s → V.massRatio a r = V.massRatio a s) →
  ∀ z ∈ V.val.support, z.1.val - a ∈ planeSubspace z.2

def weight : Prop :=
  ∀ {N m : ℕ} (V : Varifold (univ : Set (E N)) m) (a : E N), 1 ≤ m →
  V.Stationary → (∀ r s : ℝ, 0 < r → 0 < s → V.massRatio a r = V.massRatio a s) →
  ∀ A : Set (E N), MeasurableSet A → ∀ t : ℝ, 0 < t →
    V.ambientWeight ((fun x => a + t • (x - a)) '' A) =
      ENNReal.ofReal t ^ m * V.ambientWeight A

end A056.Varifold.RadialHomogeneitySpec
