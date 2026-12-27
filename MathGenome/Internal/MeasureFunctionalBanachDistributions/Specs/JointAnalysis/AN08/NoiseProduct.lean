import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NoisePair
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SignLaw

noncomputable section
namespace Specs.JointAnalysis.AN08.NoiseProduct
open SignLaw NoisePair

def weightType := ℕ → ∀ {N : ℕ}, (Fin N → Bool) → (Fin N → Bool) → ℝ
def weight (m : ℕ) {N : ℕ} (x y : Fin N → Bool) : ℝ :=
  ∏ i, if x i = y i then (1 + rho m) / 2 else (1 - rho m) / 2

def operatorType := ℕ → ∀ {N : ℕ}, ((Fin N → Bool) → ℝ) → (Fin N → Bool) → ℝ
def operator (m : ℕ) {N : ℕ} (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ y, weight m x y * f y

def weight_nonnegType : Prop := ∀ (m : ℕ), 1 ≤ m → ∀ {N : ℕ} (x y : Fin N → Bool),
  0 ≤ weight m x y

def positiveType : Prop := ∀ (m : ℕ), 1 ≤ m → ∀ {N : ℕ} (f : (Fin N → Bool) → ℝ),
  (∀ y, 0 ≤ f y) → ∀ x, 0 ≤ operator m f x

def constantType : Prop := ∀ (m : ℕ), 1 ≤ m → ∀ {N : ℕ} (c : ℝ) (x : Fin N → Bool),
  operator m (fun _ => c) x = c

def eigenType : Prop := ∀ (m : ℕ), 1 ≤ m → ∀ {N : ℕ} (i : Fin N) (x : Fin N → Bool),
  operator m (sign i) x = rho m * sign i x

def contractionType : Prop := ∀ (m : ℕ), 1 ≤ m → ∀ {N : ℕ} (f : (Fin N → Bool) → ℝ),
  moment ((2*m : ℕ) : ℝ) (operator m f) ≤ moment 2 f

end Specs.JointAnalysis.AN08.NoiseProduct
