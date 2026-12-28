import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.WeakPlane
import Mathlib.Analysis.Fourier.LpSpace

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace FourVolumeAnalysis.AN04

abbrev PlaneL2 : Type := Lp ℂ 2 (volume : Measure ℂ)

/-- Plancherel extension on the real inner product plane, with the
negative exponential and factor 2π of Real.fourier_eq'. -/
def planeFourier : PlaneL2 ≃ₗᵢ[ℂ] PlaneL2 := Lp.fourierTransformₗᵢ ℂ ℂ

def weightedFourier (h : PlaneL2) (ξ : ℂ) : ℂ :=
  ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * planeFourier h ξ

def MemPlaneH2 (h : PlaneL2) : Prop :=
  MemLp (weightedFourier h) 2 volume

/-- Sobolev norm on the domain MemPlaneH2. -/
def planeH2Norm (h : PlaneL2) : ℝ :=
  (eLpNorm (weightedFourier h) 2 volume).toReal

/-- In coordinates ξ = ξ₁ + iξ₂ the numerator is ξ₁ - iξ₂. -/
def beurlingSymbol (ξ : ℂ) : ℂ :=
  if ξ = 0 then 1 else conj ξ / ξ

theorem beurlingSymbol_mul_memLp (g : PlaneL2) :
    MemLp (fun ξ => beurlingSymbol ξ * g ξ) 2 volume := by
  have hm : Measurable beurlingSymbol :=
    Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
      (Complex.continuous_conj.measurable.div measurable_id)
  apply (Lp.memLp g).of_le (hm.aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ξ => by
    by_cases h : ξ = 0
    · simp [beurlingSymbol, h]
    · simp [beurlingSymbol, h, norm_ne_zero_iff.mpr h]

/-- B on area L², defined by conjugating frequency multiplication. -/
def beurling (h : PlaneL2) : PlaneL2 :=
  planeFourier.symm ((beurlingSymbol_mul_memLp (planeFourier h)).toLp _)

/-- Pointwise convolution where integrable, with the Bochner integral's
default value elsewhere. For compactly supported L² data use it a.e. -/
def cauchyPotential (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w : ℂ, cauchyKernel (z - w) * h w ∂volume

namespace Expected

def PlaneL2Type := Type
def planeFourierType := PlaneL2 ≃ₗᵢ[ℂ] PlaneL2
def weightedFourierType := PlaneL2 → ℂ → ℂ
def MemPlaneH2Type := PlaneL2 → Prop
def planeH2NormType := PlaneL2 → ℝ
def beurlingSymbolType := ℂ → ℂ
def beurlingType := PlaneL2 → PlaneL2
def cauchyPotentialType := (ℂ → ℂ) → ℂ → ℂ

end Expected
end FourVolumeAnalysis.AN04
