import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.StripArrays

noncomputable section
open MeasureTheory Specs.AN06.Fourier Specs.FourierAN06.Scales
open scoped ENNReal
namespace JointAnalysis.AN11.StripUpper

abbrev Ambient (d : ℕ) := ℕ → (Euclidean d →ₘ[volume] ℂ)

variable {d : ℕ}

/-- True selects the f order, false the b order. -/
def size (f : Bool) (s : ℝ) (p q : ℝ≥0∞) (u : ℕ → Euclidean d → ℂ) :=
  if f then triebelLizorkinExpression (fun j : ℕ => (j : ℤ)) s p q u
  else besovExpression (fun j : ℕ => (j : ℤ)) s p q u

def reps (x : Ambient d) : ℕ → Euclidean d → ℂ := fun j => ⇑(x j)

/-- Identify each Banach endpoint in the common space of measurable arrays,
with its prescribed mixed norm. -/
def Realizes {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : X →ₗ[ℂ] Ambient d) (f : Bool) (s : ℝ) (p q : ℝ≥0∞) : Prop :=
  (∀ x, ‖x‖ₑ = size f s p q (reps (L x))) ∧
  ∀ u : Ambient d, size f s p q (reps u) < ∞ → ∃ x, L x = u

def upperType : Prop :=
  ∀ {d : ℕ} {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (C : RealCouple ℂ (Ambient d) X Y) (f : Bool) (θ s₀ s₁ : ℝ)
    (p₀ p₁ q₀ q₁ p q : ℝ≥0∞),
    0 < θ → θ < 1 →
    1 < p₀ → p₀ < ∞ → 1 < p₁ → p₁ < ∞ → 1 < q₀ → q₀ < ∞ → 1 < q₁ → q₁ < ∞ →
    1 < p → p < ∞ → 1 < q → q < ∞ →
    1/p.toReal = (1-θ)/p₀.toReal + θ/p₁.toReal →
    1/q.toReal = (1-θ)/q₀.toReal + θ/q₁.toReal →
    Realizes C.left f s₀ p₀ q₀ → Realizes C.right f s₁ p₁ q₁ →
    ∀ u : Ambient d, let N := size f ((1-θ)*s₀ + θ*s₁) p q (reps u)
    N < ∞ → ∃ F : C.Strip, C.sumValue (F.map θ) = u ∧ C.boundaryNorm F ≤ 4 * N.toReal

end JointAnalysis.AN11.StripUpper
