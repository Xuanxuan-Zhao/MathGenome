import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
namespace Specs.JointAnalysis.AN08.NoisePair

def rhoType := ℕ → ℝ
def rho (m : ℕ) : ℝ := (Real.sqrt (2 * (m : ℝ) - 1))⁻¹

def noiseType := ℝ → (Bool → ℝ) → Bool → ℝ
def noise (r : ℝ) (f : Bool → ℝ) (s : Bool) : ℝ :=
  (1 + r) / 2 * f s + (1 - r) / 2 * f (!s)

def coefficientType : Prop := ∀ (m j : ℕ), 1 ≤ m → j ≤ m →
  ((2*m).choose (2*j) : ℝ) * rho m ^ (2*j) ≤ (m.choose j : ℝ)

def expansionType : Prop := ∀ (m : ℕ) (a b : ℝ),
  (|a+b|^(2*m) + |a-b|^(2*m)) / 2 =
    ∑ j ∈ Finset.range (m+1), ((2*m).choose (2*j) : ℝ) * a^(2*(m-j)) * b^(2*j)

def contractionType : Prop := ∀ (m : ℕ), 1 ≤ m → ∀ f : Bool → ℝ,
  ((|noise (rho m) f true|^(2*m) + |noise (rho m) f false|^(2*m)) / 2) ^
    (1 / ((2*m : ℕ) : ℝ)) ≤
  ((|f true|^2 + |f false|^2) / 2) ^ (1 / (2 : ℝ))

end Specs.JointAnalysis.AN08.NoisePair
