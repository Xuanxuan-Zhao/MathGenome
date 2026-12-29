import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DistributionData
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Fourier.SmoothPaleyWiener
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! AN-16 §4. All dimensions are allowed, including zero.
The distribution transform is AN19.fourierLaplace. -/
noncomputable section
namespace JointExpansions.AN16
open JointExpansions.AN19 (E euclideanVolume)

def IsSupportSet : {n : ℕ} → Set (E n) → Prop :=
  fun K => K.Nonempty ∧ IsCompact K ∧ Convex ℝ K

def Expected.IsSupportSetType := {n : ℕ} → Set (E n) → Prop

abbrev ComplexEuclidean : ℕ → Type :=
  ExpandedFA.Fourier.PaleyWiener.ComplexEuclidean

def Expected.ComplexEuclideanType := ℕ → Type

abbrev supportFunction : {n : ℕ} → Set (E n) → E n → ℝ :=
  @ExpandedFA.Fourier.PaleyWiener.supportFunction

def Expected.supportFunctionType := {n : ℕ} → Set (E n) → E n → ℝ

abbrev imaginaryPart : {n : ℕ} → ComplexEuclidean n → E n :=
  @ExpandedFA.Fourier.PaleyWiener.imaginaryPart

def Expected.imaginaryPartType := {n : ℕ} → ComplexEuclidean n → E n

abbrev complexPairing : {n : ℕ} → E n → ComplexEuclidean n → ℂ :=
  @ExpandedFA.Fourier.PaleyWiener.complexPairing

def Expected.complexPairingType := {n : ℕ} → E n → ComplexEuclidean n → ℂ

def supportInterval : {n : ℕ} → Set (E n) → E n → Set ℝ :=
  fun K ω => Set.Icc (-supportFunction K (-ω)) (supportFunction K ω)

def Expected.supportIntervalType := {n : ℕ} → Set (E n) → E n → Set ℝ

def fourierLaplaceIntegral : {n : ℕ} → (E n → ℂ) → ComplexEuclidean n → ℂ :=
  fun {n} f ζ =>
    ∫ x, Complex.exp (-Complex.I * complexPairing x ζ) * f x ∂euclideanVolume n

def Expected.fourierLaplaceIntegralType := {n : ℕ} → (E n → ℂ) → ComplexEuclidean n → ℂ

def PolynomialExponentialType : {n : ℕ} → Set (E n) → (ComplexEuclidean n → ℂ) → Prop :=
  fun K F => ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ζ,
    ‖F ζ‖ ≤ C * (1 + ‖ζ‖) ^ N * Real.exp (supportFunction K (imaginaryPart ζ))

def Expected.PolynomialExponentialTypeType := {n : ℕ} → Set (E n) → (ComplexEuclidean n → ℂ) → Prop

def RapidExponentialType : {n : ℕ} → Set (E n) → (ComplexEuclidean n → ℂ) → Prop :=
  fun K F => ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ,
    ‖F ζ‖ ≤ C * (1 + ‖ζ‖) ^ (-M) * Real.exp (supportFunction K (imaginaryPart ζ))

def Expected.RapidExponentialTypeType := {n : ℕ} → Set (E n) → (ComplexEuclidean n → ℂ) → Prop

end JointExpansions.AN16
