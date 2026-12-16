import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter OrdinaryV89
open scoped BigOperators Topology

namespace ShiftLimits.Coding.ThreePointSpec

/-- Under the order-three logarithmic window test for Liouville, the ordinary
mixed correlation vanishes for every pair of positive ordered shifts.
Either multiplicative partner may vanish identically on positive integers. -/
def mixedThreePointStatement : Prop :=
  ∀ h l : ℤ, 0 < h → h < l →
    ∀ f g : ArithmeticSequence,
      OneBounded f → OneBounded g →
      (Multiplicative f ∨ ZeroOnPositive f) →
      (Multiplicative g ∨ ZeroOnPositive g) →
      C_s 3 liouville →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N,
          liouville n * f ((n : ℤ) + h).toNat * g ((n : ℤ) + l).toNat) / (N : ℂ))
        atTop (𝓝 (0 : ℂ))

/-- The ordinary three-point correlation with Liouville at all three sites. -/
def threePointStatement : Prop :=
  ∀ h l : ℤ, 0 < h → h < l → C_s 3 liouville →
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N,
        liouville n * liouville ((n : ℤ) + h).toNat * liouville ((n : ℤ) + l).toNat) /
        (N : ℂ))
      atTop (𝓝 (0 : ℂ))

end ShiftLimits.Coding.ThreePointSpec
