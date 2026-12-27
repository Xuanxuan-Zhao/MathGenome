import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Strip
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Arrays

noncomputable section
open MeasureTheory Complex.HadamardThreeLines
open scoped ENNReal
namespace JointAnalysis.AN11.StripArrays

/-- Finite simple arrays in common partition coordinates. For b use the
level as row and spatial cell as column, with counting and volume measures.
For f transpose these assignments. Use a zero cell outside each support.
W is the log weight, j * log 2 * s on level j. -/
abbrev Table (n m : ℕ) := Fin n → Fin m → ℂ

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  {n m : ℕ}

def mixed (μ : Measure α) (ν : Measure β) (i : α → Fin n) (j : β → Fin m)
    (p q : ℝ) (W : Fin n → Fin m → ℝ) (g : Table n m) : ℝ≥0∞ :=
  eLpNorm' (fun x => eLpNorm' (fun y =>
    ENNReal.ofReal (Real.exp (W (i x) (j y)) * ‖g (i x) (j y)‖)) p ν) q μ

def Regular (F : ℂ → Table n m) : Prop :=
  Differentiable ℂ F ∧ BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1)

def powersType : Prop :=
  ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {n m : ℕ}
    (μ : Measure α) (ν : Measure β) (i : α → Fin n) (j : β → Fin m)
    (θ p₀ p₁ q₀ q₁ p q : ℝ) (W₀ W₁ : Fin n → Fin m → ℝ) (g : Table n m),
    0 < θ → θ < 1 → 1 < p₀ → 1 < p₁ → 1 < q₀ → 1 < q₁ →
    1/p = (1-θ)/p₀ + θ/p₁ → 1/q = (1-θ)/q₀ + θ/q₁ →
    let N := mixed μ ν i j p q (fun a b => (1-θ)*W₀ a b + θ*W₁ a b) g
    ∃ F : ℂ → Table n m, Regular F ∧ F θ = g ∧
      (∀ z a b, g a b = 0 → F z a b = 0) ∧
      (∀ t : ℝ, mixed μ ν i j p₀ q₀ W₀ (F (t * Complex.I)) = N) ∧
      (∀ t : ℝ, mixed μ ν i j p₁ q₁ W₁ (F (1 + t * Complex.I)) = N)

def liftType : Prop :=
  ∀ {n m : ℕ} {V X Y : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (C : RealCouple ℂ V X Y) (L : Table n m →ₗ[ℂ] X) (R : Table n m →ₗ[ℂ] Y),
    (∀ g, C.left (L g) = C.right (R g)) →
    ∀ F : ℂ → Table n m, Regular F →
    ∃ G : C.Strip, (∀ z, C.sumValue (G.map z) = C.left (L (F z))) ∧
      (∀ t, G.trace₀ t = L (F (t * Complex.I))) ∧
      (∀ t, G.trace₁ t = R (F (1 + t * Complex.I)))

end JointAnalysis.AN11.StripArrays
