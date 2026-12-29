import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MaskedMultiplier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.HomogeneousMultiplier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_03

open MeasureTheory JointExpansions.AN19
open P102.Specs.U3.TemperedFourier (Induces)
open scoped ContDiff
namespace JointExpansions.AN16.C05_05
open HomogeneousMultiplier

/-- The radial multiplier uses the real power of degree 1-n with constant
angular part. The two orientations contribute the factor 2. -/
def Expected.normal : Prop :=
  ∀ {n : ℕ}, 2 ≤ n →
  let a := mult (1 - (n : ℝ)) (fun _ : E n => 2 * (2 * (Real.pi : ℂ)) ^ (n - 1))
  LocallyIntegrable a volume ∧
  (∀ f : SchwartzMap (E n) ℂ,
    Integrable (a * fourier f) ∧
    (∃ u : Tempered n, Induces u (backprojection (R f)) ∧
      Induces (fourierDual u) (a * fourier f)) ∧
    ∀ x, backprojection (R f) x =
      (FiberPolar.area (n - 1)).toReal •
        ∫ y, ‖x - y‖⁻¹ • f y ∂euclideanVolume n) ∧
  ∀ χ : E n → ℂ, Cut χ →
    PrincipalHomogeneous Set.univ (1 - (n : ℝ)) (liftSym (χ * a)) (liftSym a) ∧
    let l := (1 - χ) * a
    Integrable l ∧ ContDiff ℝ ∞ (inverseFourier l) ∧
    ∃ H L : Tempered n, Induces L (inverseFourier l) ∧
      Acts (χ * a) H ∧ Acts l L ∧ Acts a (H + L)

end JointExpansions.AN16.C05_05
