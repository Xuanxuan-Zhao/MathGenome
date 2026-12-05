import MathGenome.Internal.FourierSobolev.Specs.P102.U3.RieszTransforms
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HilbertOperator
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.FunProp

noncomputable section

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace Specs.FourierAN06.Testing.RieszTransforms

open P102.Specs.U3 (Euclidean)
open P102.Specs.U3.Riesz (F2 IsMultiplier kernelValue symbolValue truncation)
open P102.U2.CZWeak (Operator Extension Compatible WeakBound UniqueWeakExtension)
open P102.U2.CZLpData (Exponent StrongOperator Agrees PairwiseCompatible EndpointCompatible)
open P102.Specs.U3.RieszTransforms (Convergence)
open Specs.AN06.SingularIntegrals
  (convolutionKernel radialTruncation HomogeneousKernel SmoothL2Action StandardKernel KernelHypotheses)
open Specs.AN06.SingularIntegrals.HilbertOperator (lineIsometry hilbertKernel)

abbrev rieszL2Type := ∀ {d : ℕ}, Fin d → Operator d

private lemma boundedSymbol {d : ℕ} (j : Fin d) :
    MemLp (symbolValue d j) ∞ (volume : Measure (Euclidean d)) := by
  refine memLp_top_of_bound ?_ 1 ?_
  · apply Measurable.aestronglyMeasurable
    unfold symbolValue
    fun_prop
  · refine Eventually.of_forall fun ξ => ?_
    by_cases hξ : ξ = 0
    · simp [hξ, symbolValue]
    · simpa [symbolValue, norm_mul, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (norm_nonneg ξ)] using
        (div_le_one (norm_pos_iff.mpr hξ)).mpr (PiLp.norm_apply_le ξ j)

/-- Conjugate multiplication by the specified symbol with the canonical
Plancherel transform of the negative-sign, \(2\pi\) Fourier convention. -/
def rieszL2Value : rieszL2Type := fun {d} j =>
  (F2 d).symm.toContinuousLinearEquiv.toContinuousLinearMap
    ∘L (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 ((boundedSymbol j).toLp _)
    ∘L (F2 d).toContinuousLinearEquiv.toContinuousLinearMap

/-- Complex-valued version of the normalized real kernel. -/
def complexKernel {d : ℕ} (j : Fin d) (z : Euclidean d) : ℂ :=
  (kernelValue d j z : ℂ)

def Result {d : ℕ} (j : Fin d) (T : Operator d) : Prop :=
  (∀ a : ℂ, IsMultiplier j a T) ∧ ‖T‖ ≤ 1 ∧
  (∀ (a : ℂ) (U : Operator d), IsMultiplier j a U → U = T) ∧
  ∃ (S : Extension d) (R : ∀ p : Exponent, StrongOperator d p)
    (C₁ : ℝ≥0) (C : Exponent → ℝ≥0),
    Compatible T S ∧ WeakBound S C₁ ∧ UniqueWeakExtension T S ∧
    (∀ p, ‖R p‖ ≤ C p) ∧ (∀ p, Agrees T p (R p)) ∧
    PairwiseCompatible R ∧ EndpointCompatible S R ∧
    (∀ p, Convergence j p (R p))

def fullTheorem : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ j : Fin d, Result j (rieszL2Value j)

def radialTruncationEq : Prop :=
  ∀ {d : ℕ} (j : Fin d) (ε : ℝ) (f : Euclidean d → ℂ) (x : Euclidean d),
    truncation j ε f x = radialTruncation (convolutionKernel (complexKernel j)) f ε x

/-- For compactly supported L² input the untruncated convolution exists
absolutely at every point off the support. Equality there is a.e., as the
operator takes values in L² classes. -/
def OffSupportConvolution {d : ℕ} (j : Fin d) (T : Operator d) : Prop :=
  ∀ (f : Euclidean d → ℂ) (h₂ : MemLp f 2 volume) (S : Set (Euclidean d)),
    IsCompact S → (∀ᵐ y ∂volume, y ∉ S → f y = 0) →
    (∀ x ∉ S, Integrable (fun z => complexKernel j z * f (x - z)) volume) ∧
    (∀ᵐ x ∂volume, x ∉ S →
      T (h₂.toLp f) x = ∫ z, complexKernel j z * f (x - z) ∂volume)

def kernelRepresentation : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ j : Fin d,
    HomogeneousKernel (complexKernel j) ∧
    SmoothL2Action (rieszL2Value j) (complexKernel j) ∧
    (∃ A : ℝ≥0, KernelHypotheses (rieszL2Value j) (complexKernel j) A) ∧
    (∃ A : ℝ≥0, StandardKernel (rieszL2Value j) (convolutionKernel (complexKernel j)) 1 A) ∧
    OffSupportConvolution j (rieszL2Value j)

abbrev LineLp (p : ℝ≥0∞) := Lp ℂ p (volume : Measure ℝ)
abbrev LineWeak := LineLp 1 →ₗ[ℂ] (ℝ →ₘ[(volume : Measure ℝ)] ℂ)
abbrev LineStrong (p : Exponent) := LineLp p.val →L[ℂ] LineLp p.val

def lineTruncation (ε : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in {t : ℝ | ε < |t|}, hilbertKernel t * f (x - t) ∂volume

def lineTruncationEq : Prop :=
  ∀ (ε : ℝ) (f : ℝ → ℂ) (x : ℝ),
    truncation (0 : Fin 1) ε (f ∘ lineIsometry.symm) (lineIsometry x) =
      lineTruncation ε f x

def LineConvergence (p : Exponent) (R : LineStrong p) : Prop :=
  ∀ (f : ℝ → ℂ) (hf : MemLp f p.val volume),
    (∀ (ε : ℝ), 0 < ε → ∀ x : ℝ,
      IntegrableOn (fun t => hilbertKernel t * f (x - t))
        {t : ℝ | ε < |t|} volume) ∧
    (∀ (ε : ℝ), 0 < ε → MemLp (lineTruncation ε f) p.val volume) ∧
    (∀ᵐ x ∂volume, Tendsto (fun ε => lineTruncation ε f x) (𝓝[>] 0)
      (𝓝 ((R (hf.toLp f) : ℝ → ℂ) x))) ∧
    Tendsto (fun ε => eLpNorm
      (fun x => lineTruncation ε f x - (R (hf.toLp f) : ℝ → ℂ) x)
      p.val volume) (𝓝[>] 0) (𝓝 0)

def hilbertTheorem : Prop :=
  (∀ x : ℝ, complexKernel (0 : Fin 1) (lineIsometry x) = hilbertKernel x) ∧
  (∀ ξ : ℝ, symbolValue 1 0 (lineIsometry ξ) = -Complex.I * (Real.sign ξ : ℂ)) ∧
  MeasurePreserving lineIsometry (volume : Measure ℝ) (volume : Measure (Euclidean 1)) ∧
  ∃ (H : LineLp 2 →L[ℂ] LineLp 2) (S : LineWeak) (R : ∀ p : Exponent, LineStrong p)
    (C₁ : ℝ≥0) (C : Exponent → ℝ≥0),
    (∀ f : LineLp 2,
      H f = Lp.compMeasurePreserving lineIsometry lineIsometry.measurePreserving
        (rieszL2Value 0
          (Lp.compMeasurePreserving lineIsometry.symm lineIsometry.symm.measurePreserving f))) ∧
    (∀ f : LineLp 2,
      (Lp.fourierTransformₗᵢ ℝ ℂ (H f) : ℝ → ℂ) =ᵐ[volume]
        fun ξ => (-Complex.I * (Real.sign ξ : ℂ)) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ) ∧
    (∀ (f : LineLp 1) (t : ℝ), 0 < t →
      volume {x : ℝ | t < ‖S f x‖} ≤ ENNReal.ofReal ((C₁ : ℝ) / t) * ENNReal.ofReal ‖f‖) ∧
    (∀ p, ‖R p‖ ≤ C p) ∧
    (∀ (f : ℝ → ℂ) (h₁ : MemLp f 1 volume) (h₂ : MemLp f 2 volume),
      (S (h₁.toLp f) : ℝ → ℂ) =ᵐ[volume] (H (h₂.toLp f) : ℝ → ℂ)) ∧
    (∀ (p : Exponent) (f : ℝ → ℂ) (hp : MemLp f p.val volume) (h₂ : MemLp f 2 volume),
      (R p (hp.toLp f) : ℝ → ℂ) =ᵐ[volume] (H (h₂.toLp f) : ℝ → ℂ)) ∧
    (∀ (p q : Exponent) (f : ℝ → ℂ) (hp : MemLp f p.val volume) (hq : MemLp f q.val volume),
      (R p (hp.toLp f) : ℝ → ℂ) =ᵐ[volume] (R q (hq.toLp f) : ℝ → ℂ)) ∧
    (∀ (p : Exponent) (f : ℝ → ℂ) (h₁ : MemLp f 1 volume) (hp : MemLp f p.val volume),
      (S (h₁.toLp f) : ℝ → ℂ) =ᵐ[volume] (R p (hp.toLp f) : ℝ → ℂ)) ∧
    (∀ p, LineConvergence p (R p))

end Specs.FourierAN06.Testing.RieszTransforms
