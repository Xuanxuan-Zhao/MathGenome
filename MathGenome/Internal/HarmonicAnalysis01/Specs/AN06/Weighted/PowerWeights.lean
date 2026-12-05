import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry

def PowerWeightType := ∀ {d : ℕ}, ℝ → ℝ → Point d → ℝ

noncomputable def powerWeightValue : PowerWeightType :=
  fun b atOrigin x => if x = 0 then atOrigin else ‖x‖ ^ b

/-- The exact range for the Euclidean power weights, with an arbitrary real value at zero. -/
def IsApPowerWeightIff : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {p : ℝ}, 1 < p → ∀ b atOrigin : ℝ,
    isApValue p (powerWeightValue (d := d) b atOrigin) ↔
      -(d : ℝ) < b ∧ b < (d : ℝ) * (p - 1)

end Specs.AN06.Weighted
