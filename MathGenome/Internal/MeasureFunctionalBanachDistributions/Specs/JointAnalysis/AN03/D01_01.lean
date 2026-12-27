import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
universe u v
namespace Specs.JointAnalysis.AN03.D01_01

def strong_iff : Prop :=
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E), AEStronglyMeasurable f μ ↔
      ∃ s : ℕ → SimpleFunc X E, ∀ᵐ x ∂μ,
        Tendsto (fun n => ‖s n x - f x‖) atTop (𝓝 0)

def simple_iff : Prop :=
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (s : SimpleFunc X E),
    Integrable s μ ↔ ∀ y, y ≠ 0 → μ (s ⁻¹' {y}) < ∞

def partition : Prop := by
  classical
  exact ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X) (s : SimpleFunc X E)
    (r : ℕ) (A : Fin r → Set X) (w : Fin r → E),
    (∀ j, MeasurableSet (A j)) → Pairwise (Function.onFun Disjoint A) →
    (∀ j, w j ≠ 0 → μ (A j) < ∞) →
    (∀ x, s x = ∑ j, (A j).indicator (fun _ => w j) x) →
    Integrable s μ ∧ s.integral μ = ∑ j with w j ≠ 0, μ.real (A j) • w j

def BochnerIntegrableType :=
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E],
    Measure X → (X → E) → Prop

def BochnerIntegrableValue : BochnerIntegrableType.{u,v} :=
  fun μ f => AEStronglyMeasurable f μ ∧ ∃ s : ℕ → SimpleFunc _ _,
    (∀ n, Integrable (s n) μ) ∧
    Tendsto (fun n => eLpNorm (f - ⇑(s n)) 1 μ) atTop (𝓝 0)

def representative : Prop :=
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E), AEStronglyMeasurable f μ →
    ∃ g : X → E, StronglyMeasurable g ∧ f =ᵐ[μ] g ∧ Measurable (fun x => ‖g x‖) ∧
      eLpNorm f 1 μ = ∫⁻ x, ‖g x‖ₑ ∂μ

def class_eq : Prop :=
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f g : X → E) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ),
    (AEEqFun.mk f hf = AEEqFun.mk g hg ↔ f =ᵐ[μ] g) ∧
    (f =ᵐ[μ] g → eLpNorm f 1 μ = eLpNorm g 1 μ ∧
      (BochnerIntegrableValue μ f ↔ BochnerIntegrableValue μ g))

end Specs.JointAnalysis.AN03.D01_01
