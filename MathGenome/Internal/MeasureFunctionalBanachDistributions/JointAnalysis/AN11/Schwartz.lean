import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Schwartz

noncomputable section
open MeasureTheory FourierTransform
open scoped FourierTransform
open P102.Specs.U3 (Euclidean)

namespace JointAnalysis.AN11.Schwartz

abbrev Space (d : ℕ) := P102.Specs.U3.Test d
abbrev WeakDual (d : ℕ) := P102.Specs.U3.WeakTempered d
abbrev StrongDual (d : ℕ) := P102.Specs.U3.Tempered d

variable {d : ℕ}

def p (m N : ℕ) : Seminorm ℂ (Space d) :=
  P102.U3.manuscriptSeminorm N m

abbrev toWeak (u : StrongDual d) : WeakDual d := u
abbrev toStrong (u : WeakDual d) : StrongDual d := u

/-- The bilinear pairing for regular representatives, used when the product is integrable. -/
def regularPairing (f : Euclidean d → ℂ) (φ : Space d) : ℂ :=
  ∫ x, f x * φ x

def fourier (d : ℕ) : Space d →L[ℂ] Space d := fourierCLM ℂ _
def fourierInv (d : ℕ) : Space d →L[ℂ] Space d := fourierInvCLM ℂ _

def weakFourier (d : ℕ) : WeakDual d →L[ℂ] WeakDual d :=
  fourierCLM ℂ (WeakDual d)

def weakFourierInv (d : ℕ) : WeakDual d →L[ℂ] WeakDual d :=
  fourierInvCLM ℂ (WeakDual d)

def strongFourier (d : ℕ) : StrongDual d →L[ℂ] StrongDual d :=
  ContinuousLinearMap.precomp ℂ (fourier d)

def strongFourierInv (d : ℕ) : StrongDual d →L[ℂ] StrongDual d :=
  ContinuousLinearMap.precomp ℂ (fourierInv d)

@[simp] theorem weakFourier_apply (u : WeakDual d) (φ : Space d) :
    weakFourier d u φ = u (𝓕 φ) := rfl

@[simp] theorem weakFourierInv_apply (u : WeakDual d) (φ : Space d) :
    weakFourierInv d u φ = u (𝓕⁻ φ) := rfl

@[simp] theorem strongFourier_apply (u : StrongDual d) (φ : Space d) :
    strongFourier d u φ = u (𝓕 φ) := rfl

@[simp] theorem strongFourierInv_apply (u : StrongDual d) (φ : Space d) :
    strongFourierInv d u φ = u (𝓕⁻ φ) := rfl

theorem regularPairing_lp {q : ENNReal} [Fact (1 ≤ q)]
    (f : Lp ℂ q (volume : Measure (Euclidean d))) (φ : Space d) :
    regularPairing f φ = Lp.toTemperedDistribution f φ := by
  rw [regularPairing, Lp.toTemperedDistribution_apply]
  simp only [smul_eq_mul, mul_comm]

end JointAnalysis.AN11.Schwartz
