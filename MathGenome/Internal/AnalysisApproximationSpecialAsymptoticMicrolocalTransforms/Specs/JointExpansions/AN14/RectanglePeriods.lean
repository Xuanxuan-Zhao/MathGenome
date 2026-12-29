import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.RectangleOrder
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_JACOBI_REAL

open Set Real
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.HalfPeriodValues (branchValue)
namespace Specs.JointExpansions.AN14
open Legendre Jacobi

def rectanglePeriods : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    let P := weierstrassP (2 * (a : ℂ)) (2 * Complex.I * b)
    let E := branchValue (2 * (a : ℂ)) (2 * Complex.I * b)
    let d := √((E 0).re - (E 1).re)
    let m := ((E 2).re - (E 1).re) / d^2
    0 < d ∧ m ∈ Ioo (0 : ℝ) 1 ∧ d*a = K m ∧ d*b = K (1-m) ∧
    (∀ x ∈ Ioc 0 a, d / √((P x).re - (E 1).re) = sn m (d*x)) ∧
    (∀ y ∈ Ioc 0 b, d / √((E 0).re - (P (Complex.I*y)).re) = sn (1-m) (d*y))

def rectangleNormalization : Prop :=
  StrictAntiOn (fun m => K (1-m) / K m) (Ioo (0 : ℝ) 1) ∧
  ∀ m ∈ Ioo (0 : ℝ) 1,
    let a := K m
    let b := K (1-m)
    let E := branchValue (2 * (a : ℂ)) (2 * Complex.I * b)
    let d := √((E 0).re - (E 1).re)
    0 < a ∧ 0 < b ∧ ((E 2).re - (E 1).re) / d^2 = m ∧ d = 1

end Specs.JointExpansions.AN14
