import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierData
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_01
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Distribution conventions for AN-19 and AN-16. Pairings are complex bilinear.
The AN11 and Mathlib kernels use 2π in the phase, so both transforms on
Schwartz tests are evaluated at the rescaled output frequency. -/
noncomputable section
open TopologicalSpace
namespace JointExpansions.AN19

abbrev TestSpace : {n : ℕ} → Opens (E n) → Type :=
  fun Ω => P102.U4.TestSpace ℂ Ω

def Expected.TestSpaceType := {n : ℕ} → Opens (E n) → Type

abbrev DistributionSpace : {n : ℕ} → Opens (E n) → Type :=
  fun Ω => P102.U4.DistributionSpace ℂ Ω

def Expected.DistributionSpaceType := {n : ℕ} → Opens (E n) → Type

def relativeSupport : {n : ℕ} → {Ω : Opens (E n)} → DistributionSpace Ω → Set (E n) :=
  fun u => P102.U4.relativeSupport u

def Expected.relativeSupportType := {n : ℕ} → {Ω : Opens (E n)} → DistributionSpace Ω → Set (E n)

abbrev SchwartzTests : ℕ → Type :=
  fun n => SchwartzMap (E n) ℂ

def Expected.SchwartzTestsType := ℕ → Type

abbrev Tempered : ℕ → Type :=
  fun n => SchwartzTests n →L[ℂ] ℂ

def Expected.TemperedType := ℕ → Type

def frequencyScale : (n : ℕ) → E n ≃L[ℝ] E n :=
  fun n => (LinearEquiv.smulOfNeZero ℝ (E n) (2 * Real.pi)⁻¹
    (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))).toContinuousLinearEquiv

def Expected.frequencyScaleType := (n : ℕ) → E n ≃L[ℝ] E n

def fourierSchwartz : (n : ℕ) → SchwartzTests n →L[ℂ] SchwartzTests n :=
  fun n => ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (frequencyScale n)).comp
      (FourierTransform.fourierCLM ℂ (SchwartzTests n)))

def Expected.fourierSchwartzType := (n : ℕ) → SchwartzTests n →L[ℂ] SchwartzTests n

def fourierDual : {n : ℕ} → Tempered n → Tempered n :=
  fun {n} u => u.comp (fourierSchwartz n)

def Expected.fourierDualType := {n : ℕ} → Tempered n → Tempered n

def inverseFourierSchwartz : (n : ℕ) → SchwartzTests n →L[ℂ] SchwartzTests n :=
  fun n => ((2 * (Real.pi : ℂ)) ^ n)⁻¹ •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (frequencyScale n)).comp
      (FourierTransform.fourierInvCLM ℂ (SchwartzTests n)))

def Expected.inverseFourierSchwartzType := (n : ℕ) → SchwartzTests n →L[ℂ] SchwartzTests n

def inverseFourierDual : {n : ℕ} → Tempered n → Tempered n :=
  fun {n} u => u.comp (inverseFourierSchwartz n)

def Expected.inverseFourierDualType := {n : ℕ} → Tempered n → Tempered n

def localizedFourier : {n : ℕ} → {Ω : Opens (E n)} → DistributionSpace Ω → TestSpace Ω → E n → ℂ :=
  fun {n} {_} u χ ξ => JointAnalysis.AN11.localizedFourier u χ (frequencyScale n ξ)

def Expected.localizedFourierType := {n : ℕ} → {Ω : Opens (E n)} → DistributionSpace Ω → TestSpace Ω → E n → ℂ

def compactFourier : {n : ℕ} → (u : DistributionSpace (n := n) ⊤) →
    IsCompact (relativeSupport u) → E n → ℂ :=
  fun {n} u h ξ => JointAnalysis.AN11.compactFourier u h (frequencyScale n ξ)

def Expected.compactFourierType := {n : ℕ} → (u : DistributionSpace (n := n) ⊤) →
    IsCompact (relativeSupport u) → E n → ℂ

def fourierLaplace : {n : ℕ} → (u : DistributionSpace (n := n) ⊤) →
    IsCompact (relativeSupport u) → EuclideanSpace ℂ (Fin n) → ℂ :=
  fun u h z => JointAnalysis.AN11.fourierLaplace u h ((2 * Real.pi)⁻¹ • z)

def Expected.fourierLaplaceType := {n : ℕ} → (u : DistributionSpace (n := n) ⊤) →
    IsCompact (relativeSupport u) → EuclideanSpace ℂ (Fin n) → ℂ

def concat : {m n : ℕ} → E m → E n → E (m + n) :=
  fun x y => WithLp.toLp 2 (Fin.append (fun i => x i) (fun j => y j))

def Expected.concatType := {m n : ℕ} → E m → E n → E (m + n)

end JointExpansions.AN19
