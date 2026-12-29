import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.RectanglePeriods

open D12Complex.TorusSurface
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.HalfPeriodValues (branchValue halfPeriod)
open scoped Classical
namespace Specs.JointExpansions.AN14

/-- Orders of the three right sides of Theorem 4.6, in S, C, D order.
The half periods indexed 0, 1, 2 are K, iK', K+iK' respectively. -/
def jacobiDivisors : Prop :=
  ∀ m ∈ Set.Ioo (0 : ℝ) 1,
    let u := 2 * (Legendre.K m : ℂ)
    let v := 2 * Complex.I * Legendre.K (1-m)
    let F := fun i z => weierstrassP u v z - branchValue u v i
    let q := projection u v
    let h := fun i => q (halfPeriod u v i)
    let data := fun (f : ℂ → ℂ) (s : Torus u v) =>
      Meromorphic f ∧ ∀ z, meromorphicOrderAt f z =
        if q z = h 1 then -2 else if q z = s then 2 else 0
    data (fun z => 1 / F 1 z) 0 ∧
    data (fun z => F 0 z / F 1 z) (h 0) ∧
    data (fun z => F 2 z / F 1 z) (h 2)

end Specs.JointExpansions.AN14
