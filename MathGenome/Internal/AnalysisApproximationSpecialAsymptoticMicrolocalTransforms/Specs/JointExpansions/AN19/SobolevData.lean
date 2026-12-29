import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DistributionData
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-! Real-order Sobolev spaces in the angular frequency variable ξ of AN-19.
The rescaling from Mathlib frequencies already occurs in fourierDual and
localizedFourier. All tests act bilinearly. -/
noncomputable section
open MeasureTheory TopologicalSpace
namespace JointExpansions.AN19

def sobolevWeight : {n : ℕ} → ℝ → (E n → ℂ) → E n → ℂ :=
  fun s f ξ => (rho ξ ^ s : ℝ) • f ξ

def Expected.sobolevWeightType := {n : ℕ} → ℝ → (E n → ℂ) → E n → ℂ

/-- Normalized norm on Fourier representatives with weighted MemLp at exponent two. -/
def sobolevFourierNorm : {n : ℕ} → ℝ → (E n → ℂ) → ℝ :=
  fun {n} s f => (2 * Real.pi) ^ (-(n : ℝ) / 2) *
    lpNorm (sobolevWeight s f) 2 (euclideanVolume n)

def Expected.sobolevFourierNormType := {n : ℕ} → ℝ → (E n → ℂ) → ℝ

def isSobolevRepresentative : {n : ℕ} → ℝ → Tempered n → (E n → ℂ) → Prop :=
  fun {n} s u f =>
    MemLp (sobolevWeight s f) 2 (euclideanVolume n) ∧
    ∀ φ : SchwartzTests n, Integrable (fun ξ => f ξ * φ ξ) (euclideanVolume n) ∧
      fourierDual u φ = testPairing f φ

def Expected.isSobolevRepresentativeType := {n : ℕ} → ℝ → Tempered n → (E n → ℂ) → Prop

def memSobolev : {n : ℕ} → ℝ → Tempered n → Prop :=
  fun s u => ∃ f, isSobolevRepresentative s u f

def Expected.memSobolevType := {n : ℕ} → ℝ → Tempered n → Prop

abbrev SobolevSpace : ℕ → ℝ → Type :=
  fun n s => {u : Tempered n // memSobolev s u}

def Expected.SobolevSpaceType := ℕ → ℝ → Type

/-- A Fourier representative, with defining properties given by Classical.choose_spec. -/
def sobolevRepresentative : {n : ℕ} → {s : ℝ} → SobolevSpace n s → E n → ℂ :=
  fun u => Classical.choose u.property

def Expected.sobolevRepresentativeType := {n : ℕ} → {s : ℝ} → SobolevSpace n s → E n → ℂ

def sobolevNorm : {n : ℕ} → {s : ℝ} → SobolevSpace n s → ℝ :=
  fun {_ s} u => sobolevFourierNorm s (sobolevRepresentative u)

def Expected.sobolevNormType := {n : ℕ} → {s : ℝ} → SobolevSpace n s → ℝ

/-- Use the Fourier transform of the zero extension of χu, as in AN11.localizedFourier_spec. -/
def memLocalSobolev : {n : ℕ} → {Ω : Opens (E n)} → ℝ → DistributionSpace Ω → Prop :=
  fun {n} {_} s u => ∀ χ : TestSpace _,
    MemLp (sobolevWeight s (localizedFourier u χ)) 2 (euclideanVolume n)

def Expected.memLocalSobolevType := {n : ℕ} → {Ω : Opens (E n)} → ℝ → DistributionSpace Ω → Prop

abbrev LocalSobolevSpace : {n : ℕ} → Opens (E n) → ℝ → Type :=
  fun Ω s => {u : DistributionSpace Ω // memLocalSobolev s u}

def Expected.LocalSobolevSpaceType := {n : ℕ} → Opens (E n) → ℝ → Type

/-- Evaluated on local members, or whenever the given cutoff has finite weighted L² norm. -/
def localSobolevSeminorm : {n : ℕ} → {Ω : Opens (E n)} → ℝ → TestSpace Ω → DistributionSpace Ω → ℝ :=
  fun s χ u => sobolevFourierNorm s (localizedFourier u χ)

def Expected.localSobolevSeminormType := {n : ℕ} → {Ω : Opens (E n)} → ℝ → TestSpace Ω → DistributionSpace Ω → ℝ

end JointExpansions.AN19
