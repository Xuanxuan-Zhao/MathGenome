import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneSlices
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OffsetFilter

noncomputable section
open MeasureTheory JointExpansions.AN19
open P102.Specs.U3.TemperedFourier (Induces)
namespace JointExpansions.AN16.C05_06
open FiberPolar PlaneSlices

def constant (d n : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ d * ((area (n-d) / area n).toReal : ℂ)

def spectrum {n : ℕ} (d : ℕ) (f : SchwartzMap (E n) ℂ) (ξ : E n) : ℂ :=
  constant d n * ((‖ξ‖ ^ d)⁻¹ : ℝ) * fourier f ξ

def Expected.result : Prop :=
  PlaneSliceIdentity.Expected.uniform ∧ PlaneSliceIdentity.Expected.slice ∧
  PlaneSliceIdentity.Expected.frequency ∧ PlaneSliceIdentity.Expected.injective ∧
  PlaneSlices.Expected.adjoint ∧ PlaneSlices.Expected.normal ∧
  ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ (W : Plane d n) (f : SchwartzMap (E n) ℂ),
    constant d n ≠ 0 ∧ Integrable (spectrum d f) ∧
    backproject W (Td f) = inverseFourier (spectrum d f) ∧
    (fun ξ => ((‖ξ‖ ^ d : ℝ) : ℂ) / constant d n * spectrum d f ξ) =ᵐ[volume] fourier f ∧
    ∃ U F : Tempered n, Induces U (backproject W (Td f)) ∧
      Induces (fourierDual U) (spectrum d f) ∧ Induces F f ∧
      OffsetFilter.Expected.absD d ((constant d n)⁻¹ • U) F

end JointExpansions.AN16.C05_06
