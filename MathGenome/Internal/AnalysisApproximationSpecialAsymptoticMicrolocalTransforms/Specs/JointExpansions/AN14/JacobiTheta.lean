import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_JACOBI_ELLIPTIC
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_THETA_PRODUCT

open Complex Filter Set JointExpansions.AN14
open scoped Real Topology
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.HalfPeriodValues (branchValue)
namespace Specs.JointExpansions.AN14
open Legendre Jacobi

def jacobiTheta : Prop :=
  ∀ m ∈ Ioo (0 : ℝ) 1,
    let u := 2 * (K m : ℂ)
    let v := 2 * I * K (1-m)
    let τ := v / u
    let t₂ := theta2 τ 0
    let t₃ := theta3 τ 0
    let t₄ := theta4 τ 0
    let pos := fun t : ℂ => ∃ r : ℝ, 0 < r ∧ t = r
    let B := fun i z => weierstrassP u v z - branchValue u v i
    let bridge := fun (g : ℝ → ℝ) (f : ℂ → ℂ) (a : ℂ) (θ : ℂ → ℂ) (s : ℂ) =>
      ∃ r : ℂ → ℂ, Meromorphic r ∧ (∀ x : ℝ, AnalyticAt ℂ r x ∧ r x = g x) ∧
        ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, r w ^ 2 = f w ∧
          r w = a * (θ (π / u * w) / theta4 τ (π / u * w)) ∧ r (w + v) = s * r w
    pos t₂ ∧ pos t₃ ∧ pos t₄ ∧
    bridge (sn m) (fun w => 1 / B 1 w) (t₃ / t₂) (theta1 τ) 1 ∧
    bridge (cn m) (fun w => B 0 w / B 1 w) (t₄ / t₂) (theta2 τ) (-1) ∧
    bridge (dn m) (fun w => B 2 w / B 1 w) (t₄ / t₃) (theta3 τ) (-1)

end Specs.JointExpansions.AN14
