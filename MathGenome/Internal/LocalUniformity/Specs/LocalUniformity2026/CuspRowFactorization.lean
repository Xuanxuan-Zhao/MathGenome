import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Cusp

namespace LocalUniformity.Eisenstein.CuspRowFactorizationSpec

open CuspSpec
open KubSpec (Group)
open ZSeriesSpec (Character)

/-- Regroup the absolutely summable nonzero rows into the cube sum and the
local factors. The zero rows are accounted for in the unfolding formula. -/
def rowFactorizationStatement : Prop :=
  ∀ (ν : Character) (f : Family) (g : Group) (s : ℂ), 2 < s.re →
    Summable (fun C : {C : Integer // C ≠ 0} =>
      (elementNorm C.val : ℂ) ^ (-s) * unfoldedCoefficient ν f g C.val) →
    (∑' C : {C : Integer // C ≠ 0},
      (elementNorm C.val : ℂ) ^ (-s) * unfoldedCoefficient ν f g C.val) =
      (∑' b : {b : Integer // allowedBase f b},
        cubeCoefficient b.val * (elementNorm b.val : ℂ) ^ (-s)) * localSeries ν f g s

end LocalUniformity.Eisenstein.CuspRowFactorizationSpec
