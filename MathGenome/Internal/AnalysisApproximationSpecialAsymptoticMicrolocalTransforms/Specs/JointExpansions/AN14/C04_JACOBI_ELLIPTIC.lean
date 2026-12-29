import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.RectanglePeriods

open Filter Set
open scoped Topology
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.HalfPeriodValues (branchValue)

namespace Specs.JointExpansions.AN14
open Legendre Jacobi

/-- Theorem 4.6. The quotients are compared on punctured neighborhoods,
so totalized values of ℘ at lattice points do not prescribe removable values. -/
def jacobiElliptic : Prop :=
  rectangleOrder ∧ rectanglePeriods ∧
  ∀ m ∈ Ioo (0 : ℝ) 1,
    let u := 2 * (K m : ℂ)
    let v := 2 * Complex.I * K (1-m)
    let B := fun i z => weierstrassP u v z - branchValue u v i
    let extendsReal := fun (r : ℂ → ℂ) (g : ℝ → ℝ) (f : ℂ → ℂ) =>
      Meromorphic r ∧ (∀ x : ℝ, AnalyticAt ℂ r x ∧ r x = g x) ∧
      ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, r w ^ 2 = f w
    ∃ S C D : ℂ → ℂ,
      extendsReal S (sn m) (fun w => 1 / B 1 w) ∧
      extendsReal C (cn m) (fun w => B 0 w / B 1 w) ∧
      extendsReal D (dn m) (fun w => B 2 w / B 1 w)

end Specs.JointExpansions.AN14
