import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C04_WEIERSTRASS

open Filter Set
open scoped Topology
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.HalfPeriodValues (branchValue)

namespace Specs.JointExpansions.AN14

/-- Theorem 4.6, rectangular branch values and the two initial axis segments. -/
def rectangleOrder : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    let P := weierstrassP (2 * (a : ℂ)) (2 * Complex.I * b)
    let E := branchValue (2 * (a : ℂ)) (2 * Complex.I * b)
    let X := fun x : ℝ => (P x).re
    let Y := fun y : ℝ => (P (Complex.I * y)).re
    E 0 = P a ∧ E 2 = P (a + Complex.I * b) ∧ E 1 = P (Complex.I * b) ∧
    (∀ i, ((E i).re : ℂ) = E i) ∧
    (E 2).re < (E 0).re ∧ (E 1).re < (E 2).re ∧
    (∀ x : ℝ, (X x : ℂ) = P x) ∧ (∀ y : ℝ, (Y y : ℂ) = P (Complex.I * y)) ∧
    StrictAntiOn X (Ioc 0 a) ∧ StrictMonoOn Y (Ioc 0 b) ∧
    Tendsto X (𝓝[>] 0) atTop ∧ Tendsto Y (𝓝[>] 0) atBot

end Specs.JointExpansions.AN14
