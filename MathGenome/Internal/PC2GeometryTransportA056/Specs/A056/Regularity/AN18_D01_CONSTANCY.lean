import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.StationaryPlane
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RadialHomogeneity
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldTangent
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiablePush

open MeasureTheory Set
noncomputable section
namespace A056.Varifold

def dilation {N : ℕ} (a : E N) (t : ℝ) (ht : 0 < t) :
    C1Diffeomorphism (univ : Set (E N)) univ :=
  ⟨(fun x => a + t • (x - a), fun y => a + t⁻¹ • (y - a)),
    isOpen_univ, isOpen_univ, fun _ _ => trivial, fun _ _ => trivial,
    ⟨fun x _ => by simp [inv_smul_smul₀ ht.ne'], fun y _ => by simp [smul_inv_smul₀ ht.ne']⟩,
    by fun_prop, by fun_prop⟩

namespace ConstancySpec

def plane : Prop :=
  ∀ {N m : ℕ} (V : Varifold (univ : Set (E N)) m) (a : E N) (P : G N m),
    1 ≤ m → V.Stationary → V.M ⊆ {x | x.val - a ∈ planeSubspace P} →
    ∃ c : ℝ, 0 ≤ c ∧ V.val = ENNReal.ofReal c • unitPlaneVarifold univ a P

def radial : Prop :=
  ∀ {N m : ℕ} (V : Varifold (univ : Set (E N)) m) (a : E N), 1 ≤ m →
    V.Stationary → (∀ r s : ℝ, 0 < r → 0 < s → V.massRatio a r = V.massRatio a s) →
    (∀ A : Set (E N), MeasurableSet A → ∀ t : ℝ, 0 < t →
      V.ambientWeight ((fun x => a + t • (x - a)) '' A) =
        ENNReal.ofReal t ^ m * V.ambientWeight A) ∧
    (V.IsRectifiable → ∀ t : ℝ, ∀ ht : 0 < t, V.push (dilation a t ht) = V.val)

end ConstancySpec
end A056.Varifold
