import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs

open Filter
open scoped Topology

namespace OrdinaryV89.AffineThreePointSpec

/-- The ordinary three-point case with arbitrary shifted multiplicative factors.
The coprime multiplication law also includes the paper's identically zero case. -/
def mixedThreePointStatement : Prop :=
  ∀ h l : ℤ, 0 < h → h < l →
    ∀ b₂ b₃ : ArithmeticSequence,
      OneBounded b₂ → OneBounded b₃ →
      LocalUniformity.CoprimeMultiplicative b₂ →
      LocalUniformity.CoprimeMultiplicative b₃ →
      C_s 3 liouville →
      Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n =>
        liouville n * b₂ ((n : ℤ) + h).toNat * b₃ ((n : ℤ) + l).toNat))
        atTop (𝓝 (0 : ℂ))

/-- The ordinary Liouville three-point correlation under the order-three window test. -/
def threePointStatement : Prop :=
  ∀ h l : ℤ, 0 < h → h < l → C_s 3 liouville →
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n =>
      liouville n * liouville ((n : ℤ) + h).toNat * liouville ((n : ℤ) + l).toNat))
      atTop (𝓝 (0 : ℂ))

end OrdinaryV89.AffineThreePointSpec
