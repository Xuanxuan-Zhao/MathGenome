import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Specs.IndexGeometry.AN10.C01

def WienerInversion : Prop :=
  ∀ (f : Circle → ℂ) (a : ℤ → ℂ),
    Summable (fun n => ‖a n‖) →
    (∀ z : Circle, f z = ∑' n : ℤ, a n * (z : ℂ) ^ n) →
    (∀ z, f z ≠ 0) →
    ∃ b : ℤ → ℂ, Summable (fun n => ‖b n‖) ∧
      ∀ z : Circle, HasSum (fun n : ℤ => b n * (z : ℂ) ^ n) (1 / f z)

end Specs.IndexGeometry.AN10.C01
