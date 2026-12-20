import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Volume
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Divergence
import Mathlib.MeasureTheory.Integral.CompactlySupported

set_option autoImplicit false

noncomputable section

namespace Geo0702.Divergence

open Specs.Geo0702.Core.Divergence
open SmoothManifolds.ModelData SmoothManifolds.BoundaryData
open P202.GreenData P202.ScalarData
open MeasureTheory
open scoped CompactlySupported

universe u

abbrev ComplexField : ComplexFieldType.{u} := @ComplexFieldValue

def complexSupport : ComplexSupportType.{u} := @complexSupportValue

def complexDivergence : ComplexDivergenceType.{u} := @complexDivergenceValue

theorem integral_divergence_zero : IntegralDivergenceZero.{u} := by
  intro n a M _ S g C hC X hX hInterior
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨b, _, _⟩ := Geo0701.C0109.boundary_geometry g
  obtain ⟨F, Q, hF, hQ, hIntegral⟩ := Geo0701.C0109.divergence_theorem g C hC b X hX
  have hQzero : Q = 0 := by
    ext p
    have hXzero : X.val p.val = 0 := by
      by_contra hNonzero
      exact (hInterior (subset_closure hNonzero)) p.property
    simp [hQ p, flux, hXzero]
  have hDensityZero : P202.VolumeData.integral g F = 0 := by
    rw [hIntegral, hQzero]
    exact P202.Geometry.DivergenceGreen.metric_integral_zero b.metric
  have hMeasure := Geo0702.Volume.measure_regular g
  let _ : IsFiniteMeasureOnCompacts (Geo0702.Volume.measure g) :=
    ⟨fun _ hK => hMeasure.2.1 _ hK⟩
  have hEq : (F : M → ℝ) = divergence C X := funext hF
  rw [← hEq]
  exact ⟨F.integrable, (hMeasure.2.2 F).trans hDensityZero⟩

theorem integral_complexDivergence_zero : IntegralComplexDivergenceZero.{u} := by
  intro n a M _ S g C hC X hX hInterior
  let _ : MeasurableSpace M := borel M
  have hRe : sectionSupport X.1.val ⊆ complexSupportValue X := Set.subset_union_left
  have hIm : sectionSupport X.2.val ⊆ complexSupportValue X := Set.subset_union_right
  obtain ⟨hReIntegrable, hReZero⟩ := integral_divergence_zero g C hC X.1
    (hX.of_isClosed_subset isClosed_closure hRe) (hRe.trans hInterior)
  obtain ⟨hImIntegrable, hImZero⟩ := integral_divergence_zero g C hC X.2
    (hX.of_isClosed_subset isClosed_closure hIm) (hIm.trans hInterior)
  have hEq : complexDivergenceValue C X =
      fun p => (divergence C X.1 p : ℂ) + (divergence C X.2 p : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [complexDivergenceValue, Complex.mul_re, Complex.mul_im]
  rw [hEq]
  have hReComplex : Integrable (fun p => (divergence C X.1 p : ℂ))
      (Geo0702.Volume.measure g) := Complex.ofRealCLM.integrable_comp hReIntegrable
  have hImComplex : Integrable (fun p => (divergence C X.2 p : ℂ))
      (Geo0702.Volume.measure g) := Complex.ofRealCLM.integrable_comp hImIntegrable
  refine ⟨hReComplex.add (hImComplex.mul_const Complex.I), ?_⟩
  rw [integral_add hReComplex (hImComplex.mul_const Complex.I), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, hReZero, hImZero]
  simp

end Geo0702.Divergence
