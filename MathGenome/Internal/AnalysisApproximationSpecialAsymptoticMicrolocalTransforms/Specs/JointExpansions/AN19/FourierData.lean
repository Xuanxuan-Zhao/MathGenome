import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Euclidean conventions shared by AN-19 and AN-16.
The integral formulas use the ordinary Bochner integral. Statements of inversion
and pairing identities impose their own convergence and regularity hypotheses.
-/
noncomputable section
open MeasureTheory
namespace JointExpansions.AN19

abbrev E : ℕ → Type :=
  fun n => EuclideanSpace ℝ (Fin n)

def Expected.EType := ℕ → Type

def euclideanVolume : (n : ℕ) → Measure (E n) :=
  fun _ => volume

def Expected.euclideanVolumeType := (n : ℕ) → Measure (E n)

def dot : {n : ℕ} → E n → E n → ℝ :=
  fun x ξ => inner ℝ x ξ

def Expected.dotType := {n : ℕ} → E n → E n → ℝ

def rho : {n : ℕ} → E n → ℝ :=
  fun ξ => Real.sqrt (1 + ‖ξ‖ ^ 2)

def Expected.rhoType := {n : ℕ} → E n → ℝ

def fourier : {n : ℕ} → (E n → ℂ) → E n → ℂ :=
  fun {n} u ξ =>
  ∫ x, Complex.exp (-Complex.I * (dot x ξ : ℂ)) * u x ∂euclideanVolume n

def Expected.fourierType := {n : ℕ} → (E n → ℂ) → E n → ℂ

def inverseFourier : {n : ℕ} → (E n → ℂ) → E n → ℂ :=
  fun {n} v x =>
  ((2 * (Real.pi : ℂ)) ^ n)⁻¹ *
    ∫ ξ, Complex.exp (Complex.I * (dot x ξ : ℂ)) * v ξ ∂euclideanVolume n

def Expected.inverseFourierType := {n : ℕ} → (E n → ℂ) → E n → ℂ

def D : {n : ℕ} → Fin n → (E n → ℂ) → E n → ℂ :=
  fun j u x =>
  -Complex.I * fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))

def Expected.DType := {n : ℕ} → Fin n → (E n → ℂ) → E n → ℂ

def hermitian : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] → H → H → ℂ :=
  fun u v => inner ℂ v u

def Expected.hermitianType := {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] → H → H → ℂ

def l2Pairing : {n : ℕ} → (E n → ℂ) → (E n → ℂ) → ℂ :=
  fun {n} u v =>
  ∫ x, hermitian (u x) (v x) ∂euclideanVolume n

def Expected.l2PairingType := {n : ℕ} → (E n → ℂ) → (E n → ℂ) → ℂ

def testPairing : {n : ℕ} → (E n → ℂ) → (E n → ℂ) → ℂ :=
  fun {n} u φ =>
  ∫ x, u x * φ x ∂euclideanVolume n

def Expected.testPairingType := {n : ℕ} → (E n → ℂ) → (E n → ℂ) → ℂ

/-- Induced plane measure in an affine isometric parametrization.
The frame is supplied by the caller, keeping orientation choices explicit. -/
def fiberVolume : {n m : ℕ} → E n → (E m →ₗᵢ[ℝ] E n) → Measure (E n) :=
  fun {_ m} a e =>
  Measure.map (fun y => a + e y) (euclideanVolume m)

def Expected.fiberVolumeType := {n m : ℕ} → E n → (E m →ₗᵢ[ℝ] E n) → Measure (E n)

end JointExpansions.AN19
