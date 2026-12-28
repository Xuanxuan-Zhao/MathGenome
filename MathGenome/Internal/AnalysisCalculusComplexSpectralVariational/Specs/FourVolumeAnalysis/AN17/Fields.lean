import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Sobolev.CaratheodoryIntegrands
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

noncomputable section
open MeasureTheory VariationalNotes.Sobolev.CaratheodorySpecs
open scoped ENNReal

namespace FourVolumeAnalysis.AN17

abbrev State (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Gradient (m d : ℕ) := EuclideanSpace ℝ (Fin m × Fin d)

variable {Ω : Type*} [MeasurableSpace Ω] {m d : ℕ}

abbrev StateLp (μ : Measure Ω) (p : ℝ) (m : ℕ) := Lp (State m) (ENNReal.ofReal p) μ
abbrev GradientLp (μ : Measure Ω) (p : ℝ) (m d : ℕ) :=
  Lp (Gradient m d) (ENNReal.ofReal p) μ

abbrev Integrand (Ω : Type*) (m d : ℕ) := Ω → State m → Gradient m d → ℝ

def IsCaratheodory (μ : Measure Ω) (F : Integrand Ω m d) : Prop :=
  (∀ s A, AEMeasurable (fun x => F x s A) μ) ∧
  ∀ᵐ x ∂μ, Continuous (fun z : State m × Gradient m d => F x z.1 z.2)

def fieldEnergy (μ : Measure Ω) (F : Integrand Ω m d) {p : ℝ}
    (u : StateLp μ p m) (A : GradientLp μ p m d) : EReal :=
  extendedIntegral μ (fun x => F x (u x) (A x))

namespace FieldsSpecs

def substitution : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m d : ℕ}
    {F : Integrand Ω m d} {u : Ω → State m} {A : Ω → Gradient m d},
    IsCaratheodory μ F → AEMeasurable u μ → AEMeasurable A μ →
    AEMeasurable (fun x => F x (u x) (A x)) μ

def substitution_congr : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m d : ℕ}
    {F G : Integrand Ω m d} {u v : Ω → State m} {A B : Ω → Gradient m d},
    F =ᵐ[μ] G → u =ᵐ[μ] v → A =ᵐ[μ] B →
    let f := fun x => F x (u x) (A x)
    let g := fun x => G x (v x) (B x)
    f =ᵐ[μ] g ∧ (NegativePartIntegrable μ f ↔ NegativePartIntegrable μ g) ∧
      extendedIntegral μ f = extendedIntegral μ g

def fieldEnergy_wellDefined : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m d : ℕ}
    {F : Integrand Ω m d} {g : Ω → ℝ} {p : ℝ},
    IsCaratheodory μ F → Integrable g μ → (∀ᵐ x ∂μ, ∀ s A, -g x ≤ F x s A) →
    ∀ (u : StateLp μ p m) (A : GradientLp μ p m d),
    let f := fun x => F x (u x) (A x)
    AEMeasurable f μ ∧ NegativePartIntegrable μ f ∧
      (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) ≠ ∞ ∧ fieldEnergy μ F u A ≠ ⊥

end FieldsSpecs
end FourVolumeAnalysis.AN17
