import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.StripArrays

noncomputable section
open MeasureTheory Specs.AN06.Fourier Specs.FourierAN06.Scales
open scoped ENNReal
namespace JointAnalysis.AN11.StripLower
open StripArrays

abbrev Ambient (d : ℕ) := ℕ → (Euclidean d →ₘ[volume] ℂ)
variable {d k m : ℕ}

def mixedNorm (f : Bool) (s p q : ℝ) (u : ℕ → Euclidean d → ℂ) : ℝ≥0∞ :=
  if f then triebelLizorkinExpression (fun j : ℕ => (j : ℤ)) s
    (ENNReal.ofReal p) (ENNReal.ofReal q) u
  else besovExpression (fun j : ℕ => (j : ℤ)) s
    (ENNReal.ofReal p) (ENNReal.ofReal q) u

def values (u : Ambient d) : ℕ → Euclidean d → ℂ := fun j => ⇑(u j)

def test (i : Euclidean d → Fin m) (g : Table (k+1) m) (l : ℕ) (x : Euclidean d) :=
  g ⟨min l k, by omega⟩ (i x)

def SimpleTest (i : Euclidean d → Fin m) (g : Table (k+1) m) : Prop :=
  Measurable i ∧ (∀ b, g (Fin.last k) b = 0) ∧
    ∀ a b, g a b ≠ 0 → Bornology.IsBounded (i ⁻¹' {b})

def pairing (u : Ambient d) (i : Euclidean d → Fin m) (g : Table (k+1) m) : ℂ :=
  ∑ l ∈ Finset.range k, ∫ x, u l x * test i g l x

def dual (p : ℝ) := p / (p - 1)

def normingType : Prop :=
  ∀ {d : ℕ} (f : Bool) (s p q : ℝ), 1 < p → 1 < q →
    ∀ (u : Ambient d), (∀ l, LocallyIntegrable ⇑(u l) volume) →
    ∀ M : ℝ≥0∞, mixedNorm f s p q (values u) ≤ M ↔
      ∀ {k m : ℕ} (i : Euclidean d → Fin m) (g : Table (k+1) m), SimpleTest i g →
        ‖pairing u i g‖ₑ ≤ M * mixedNorm f (-s) (dual p) (dual q) (test i g)

def lowerType : Prop :=
  ∀ {d : ℕ} {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (C : RealCouple ℂ (Ambient d) X Y) (f : Bool)
    (θ s₀ s₁ p₀ p₁ q₀ q₁ p q : ℝ),
    0 < θ → θ < 1 → 1 < p₀ → 1 < p₁ → 1 < q₀ → 1 < q₁ →
    1/p = (1-θ)/p₀ + θ/p₁ → 1/q = (1-θ)/q₀ + θ/q₁ →
    (∀ x, mixedNorm f s₀ p₀ q₀ (values (C.left x)) ≤ ‖x‖ₑ) →
    (∀ y, mixedNorm f s₁ p₁ q₁ (values (C.right y)) ≤ ‖y‖ₑ) →
    ∀ F : C.Strip, mixedNorm f ((1-θ)*s₀ + θ*s₁) p q
      (values (C.sumValue (F.map θ))) ≤ ENNReal.ofReal (C.boundaryNorm F)

end JointAnalysis.AN11.StripLower
