import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Scales

open Set Function

namespace Specs.YeChenExp.MFixedCount

abbrev limitFixedPoints_type := ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → Set ℂ

/-- Fixed points of nonidentity holomorphic limits of rescaled iterates on disks,
with a common scale sequence and ultrafilter. -/
def limitFixedPoints : limitFixedPoints_type := fun c U r =>
  {z | ∃ (a : ℂ) (R : ℝ) (i : ℕ → ℕ) (G : ℂ → ℂ),
    z ∈ Base.disk a R ∧
    Limits.HolomorphicConvergesOn (Limits.freeFilter U) (fun _ => univ)
      (Base.disk a R) (Scales.rescaledIterate c r i) G ∧
    G z = z ∧ ¬ EqOn G id (Base.disk a R)}

def limitFixedPoints_countable_type : Prop :=
  ∀ (c : ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ),
    Scales.IsScale U r → (limitFixedPoints c U r).Countable

end Specs.YeChenExp.MFixedCount
