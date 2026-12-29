import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierData
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! AN-19, §D02. Integral formulas prior to the L² extension. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19

abbrev SemiParam : Type :=
  Set.Ioc (0 : ℝ) 1

abbrev Phase : ℕ → Type :=
  fun d => E d × E d

def semiFourier : {d : ℕ} → SemiParam → (E d → ℂ) → E d → ℂ :=
  fun {d} h u ξ =>
    (((2 * Real.pi * h.val) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      fourier u (h.val⁻¹ • ξ)

def semiInverseFourier : {d : ℕ} → SemiParam → (E d → ℂ) → E d → ℂ :=
  fun h v x => semiFourier h v (-x)

def semiMultiplier : {d : ℕ} → SemiParam → (E d → ℂ) → (E d → ℂ) → E d → ℂ :=
  fun h ψ u => semiInverseFourier h (fun ξ => ψ ξ * semiFourier h u ξ)

/-- Only phase derivatives are taken. The bound at order zero includes the symbol itself. -/
def IsSemiSymbol : {d : ℕ} → (SemiParam → Phase d → ℂ) → Prop :=
  fun {d} a =>
    (∀ h, ContDiff ℝ ∞ (a h)) ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ h : SemiParam, ∀ z : Phase d,
      ‖iteratedFDeriv ℝ k (a h) z‖ ≤ C

/-- In coordinates X = (x+y)/2 and s = x-y, transform in s first. -/
def weylTest : {d : ℕ} → SemiParam → SchwartzMap (E d) ℂ → SchwartzMap (E d) ℂ → Phase d → ℂ :=
  fun {d} h u v z =>
    ∫ s : E d, Complex.exp (Complex.I * ((dot s z.2 / h.val : ℝ) : ℂ)) *
      hermitian (u (z.1 - (2 : ℝ)⁻¹ • s)) (v (z.1 + (2 : ℝ)⁻¹ • s)) ∂euclideanVolume d

def weylPairing : {d : ℕ} → SemiParam → (Phase d → ℂ) → SchwartzMap (E d) ℂ → SchwartzMap (E d) ℂ → ℂ :=
  fun {d} h a u v =>
    (((2 * Real.pi * h.val) ^ d : ℝ) : ℂ)⁻¹ *
      ∫ z, a z * weylTest h u v z ∂(euclideanVolume d).prod (euclideanVolume d)

/-- The first derivative acts in the primed argument, the outer derivative in the unprimed one. -/
def weylLambda : {d : ℕ} → (Phase d → Phase d → ℂ) → Phase d → Phase d → ℂ :=
  fun {d} F z w =>
    ∑ j : Fin d, let e : E d := EuclideanSpace.single j (1 : ℝ)
      fderiv ℝ (fun p => fderiv ℝ (F p) w (e, 0)) z (0, e) -
      fderiv ℝ (fun p => fderiv ℝ (F p) w (0, e)) z (e, 0)

def weylLambdaPower : {d : ℕ} → ℕ → (Phase d → ℂ) → (Phase d → ℂ) → Phase d → ℂ :=
  fun j a b z => (weylLambda^[j]) (fun p q => a p * b q) z z

def poissonBracket : {d : ℕ} → (Phase d → ℂ) → (Phase d → ℂ) → Phase d → ℂ :=
  fun a b => weylLambdaPower 1 a b

def Expected.SemiParamType := Type

def Expected.PhaseType := ℕ → Type

def Expected.semiFourierType := {d : ℕ} → SemiParam → (E d → ℂ) → E d → ℂ

def Expected.semiInverseFourierType := {d : ℕ} → SemiParam → (E d → ℂ) → E d → ℂ

def Expected.semiMultiplierType := {d : ℕ} → SemiParam → (E d → ℂ) → (E d → ℂ) → E d → ℂ

def Expected.IsSemiSymbolType := {d : ℕ} → (SemiParam → Phase d → ℂ) → Prop

def Expected.weylTestType := {d : ℕ} → SemiParam → SchwartzMap (E d) ℂ → SchwartzMap (E d) ℂ → Phase d → ℂ

def Expected.weylPairingType := {d : ℕ} → SemiParam → (Phase d → ℂ) → SchwartzMap (E d) ℂ → SchwartzMap (E d) ℂ → ℂ

def Expected.weylLambdaType := {d : ℕ} → (Phase d → Phase d → ℂ) → Phase d → Phase d → ℂ

def Expected.weylLambdaPowerType := {d : ℕ} → ℕ → (Phase d → ℂ) → (Phase d → ℂ) → Phase d → ℂ

def Expected.poissonBracketType := {d : ℕ} → (Phase d → ℂ) → (Phase d → ℂ) → Phase d → ℂ

end JointExpansions.AN19
