import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTStepEnvelope

open MeasureTheory Set
namespace A056.Transport
noncomputable section
universe u
variable {Z : Type u} [MetricSpace Z]

def MinimizingSteps (F : Z → EReal) (x : Z) (τ : ℝ) (X : ℕ → Z) : Prop :=
  X 0 = x ∧ ∀ k, StepMin F (X k) τ (X (k+1))

def meshCurve (X : ℕ → Z) (τ t : ℝ) : Z := X ⌊t / τ⌋₊

def meshControl (τ : ℝ) (g : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  let k := ⌊t / τ⌋₊
  if k * τ < t then g k (t - k * τ) else 0

def meshSpeed (X : ℕ → Z) (τ : ℝ) : ℝ → ℝ :=
  meshControl τ fun k _ => dist (X k) (X (k+1)) / τ

/-- Lean's deriv is zero at nondifferentiability points. -/
def meshSlope (F : Z → EReal) (X : ℕ → Z) (τ : ℝ) : ℝ → ℝ :=
  meshControl τ fun k r => Real.sqrt (-2 * deriv (stepEnvelope F (X k)) r)

def Expected.discreteDissipation : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] {F : Z → EReal} {x : Z} {τ : ℝ},
    IsEnergy F → (∀ y, 0 ≤ F y) →
    (∀ c : ℝ, IsCompact {y | F y ≤ (c : EReal)}) → F x ≠ ⊤ → 0 < τ →
    (∃ X, MinimizingSteps F x τ X) ∧
    ∀ X, MinimizingSteps F x τ X →
      let a := meshSpeed X τ
      let b := meshSlope F X τ
      Measurable a ∧ Measurable b ∧
      (∀ k : ℕ, IntegrableOn (fun r => a r ^ 2 + b r ^ 2) (Ioc 0 (k * τ)) ∧
        (F (X k)).toReal + (1/2) * (∫ r in Ioc 0 (k * τ), a r ^ 2 + b r ^ 2) =
          (F x).toReal) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        dist (meshCurve X τ s) (meshCurve X τ t) ≤ ∫ r in Ioc (s - τ) t, a r

end
end A056.Transport
