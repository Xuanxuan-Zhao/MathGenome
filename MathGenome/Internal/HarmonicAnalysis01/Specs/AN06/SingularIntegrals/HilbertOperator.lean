import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HomogeneousPrincipalValue
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.SingularIntegrals.HilbertTransform
import Mathlib.Basic.Real.Sign

/-!
# The normalized Hilbert transform on the line

The line uses native Lebesgue measure and the Fourier convention of Chapter 1.
The principal value is taken over all positive cutoff radii.
-/

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology ContDiff Distributions

namespace Specs.AN06.SingularIntegrals.HilbertOperator

open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.SingularIntegrals (Operator HomogeneousKernel SmoothL2Action)
open _root_.ExpandedFA.SingularIntegrals.HilbertTransform (ComplexL2 RealL2)

noncomputable section

abbrev lineIsometryType : Type := ℝ ≃ₗᵢ[ℝ] Euclidean 1

def lineIsometry : lineIsometryType := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

def lineCoordinatesType : Prop :=
  (∀ (x : ℝ) (j : Fin 1), lineIsometry x j = x) ∧
  MeasurePreserving lineIsometry (volume : Measure ℝ) (volume : Measure (Euclidean 1)) ∧
  MeasurePreserving lineIsometry.symm (volume : Measure (Euclidean 1)) (volume : Measure ℝ)

def hilbertKernelType : Type := ℝ → ℂ

/-- Reciprocal with the factor π, with the harmless value zero at the origin. -/
def hilbertKernel : hilbertKernelType := fun t => ((Real.pi * t : ℝ) : ℂ)⁻¹

def hilbertEuclideanKernelType : Type := Euclidean 1 → ℂ

def hilbertEuclideanKernel : hilbertEuclideanKernelType :=
  fun z => hilbertKernel (lineIsometry.symm z)

def hilbertHomogeneousKernelType : Prop := HomogeneousKernel hilbertEuclideanKernel

abbrev hilbertType : Type := ComplexL2 → ComplexL2

def hilbert : hilbertType := ExpandedFA.SingularIntegrals.HilbertTransform.complexHilbert

def hilbertMultiplierType : Prop :=
  (∀ ξ : ℝ, ExpandedFA.SingularIntegrals.HilbertTransform.multiplier ξ =
    -Complex.I * (Real.sign ξ : ℂ)) ∧
  ∀ f : ComplexL2,
    (Lp.fourierTransformₗᵢ ℝ ℂ (hilbert f) : ℝ → ℂ) =ᵐ[volume]
      fun ξ => (-Complex.I * (Real.sign ξ : ℂ)) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ

def hilbertBoundedLinearType : Prop :=
  ∃ H : ComplexL2 →L[ℂ] ComplexL2, (∀ f, H f = hilbert f) ∧ ∀ f, ‖H f‖ = ‖f‖

abbrev LineTest (𝕜 : Type) [RCLike 𝕜] :=
  TestFunction (⊤ : Opens ℝ) 𝕜 ⊤

abbrev LineL2 (𝕜 : Type) [RCLike 𝕜] := Lp 𝕜 2 (volume : Measure ℝ)

/-- Existence of every positive-radius integral, convergence at every point,
and agreement of the canonical principal values with the L² operator. -/
def LineTestAction (𝕜 : Type) [RCLike 𝕜] (H : LineL2 𝕜 → LineL2 𝕜) : Prop :=
  ∀ φ : LineTest 𝕜,
    let truncation (ε x : ℝ) :=
      ∫ t in {t : ℝ | ε < |t|}, ((Real.pi * t : ℝ) : 𝕜)⁻¹ * φ (x - t) ∂volume
    let pv x := limUnder (𝓝[>] (0 : ℝ)) (fun ε => truncation ε x)
    (∀ x ε : ℝ, 0 < ε →
      IntegrableOn (fun t => ((Real.pi * t : ℝ) : 𝕜)⁻¹ * φ (x - t))
        {t : ℝ | ε < |t|} volume) ∧
    (∀ x : ℝ, Tendsto (fun ε => truncation ε x) (𝓝[>] 0) (𝓝 (pv x))) ∧
    (H ((φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ) : ℝ → 𝕜)
      =ᵐ[volume] pv

def hilbertSmoothPrincipalValueType : Prop := LineTestAction ℂ hilbert

/-- A single bounded Euclidean operator represents the line multiplier and
has the smooth principal-value action required by the homogeneous theorem. -/
def hilbertEuclideanActionType : Prop :=
  ∃ T : Operator 1,
    (∀ f : ComplexL2,
      Lp.compMeasurePreserving lineIsometry lineIsometry.measurePreserving
        (T (Lp.compMeasurePreserving lineIsometry.symm lineIsometry.symm.measurePreserving f))
        = hilbert f) ∧
    SmoothL2Action T hilbertEuclideanKernel

def hilbertRealRestrictionType : Prop :=
  ∃ H : RealL2 →L[ℝ] RealL2,
    (∀ f : RealL2,
      hilbert (Complex.ofRealCLM.compLpL 2 volume f) =
        Complex.ofRealCLM.compLpL 2 volume (H f)) ∧
    LineTestAction ℝ H

end

end Specs.AN06.SingularIntegrals.HilbertOperator
