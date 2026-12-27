import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory
open scoped ENNReal NNReal
universe u
namespace Specs.JointAnalysis.AN03.ScalarLp

def spaceType := ∀ {X : Type u} [MeasurableSpace X] (𝕜 : Type) [RCLike 𝕜]
    (p : ℝ≥0∞) (_hp : 1 ≤ p) (_μ : Measure X), Type u

def spaceValue : spaceType.{u} := fun 𝕜 _ p _ μ => Lp 𝕜 p μ

def mem_finite : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure X} {p : ℝ≥0∞} (_hp : 1 ≤ p) (_ht : p ≠ ∞)
    (f : X → 𝕜), Measurable f →
    (MemLp f p μ ↔ (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) < ∞)

def mem_top : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure X} (f : X → 𝕜), Measurable f →
    (MemLp f ∞ μ ↔ ∃ C : ℝ≥0, ∀ᵐ x ∂μ, ‖f x‖₊ ≤ C)

def class_eq_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    {μ : Measure X} {p : ℝ≥0∞} {f g : X → 𝕜} (hf : MemLp f p μ) (hg : MemLp g p μ),
    hf.toLp f = hg.toLp g ↔ f =ᵐ[μ] g

def representative : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure X} {p : ℝ≥0∞} (F : Lp 𝕜 p μ),
    Measurable (⇑F) ∧ ∃ h : MemLp (⇑F) p μ, h.toLp (⇑F) = F

def coe_class : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    {μ : Measure X} {p : ℝ≥0∞} {f : X → 𝕜} (hf : MemLp f p μ),
    ⇑(hf.toLp f) =ᵐ[μ] f

def norm_finite : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    {μ : Measure X} {p : ℝ≥0∞} (_hp : 1 ≤ p) (_ht : p ≠ ∞)
    {f : X → 𝕜} (hf : MemLp f p μ),
    ‖hf.toLp f‖ = ((∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)).toReal

def norm_top : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    {μ : Measure X} {f : X → 𝕜} (hf : MemLp f ∞ μ),
    ‖hf.toLp f‖ = (essSup (fun x => ‖f x‖ₑ) μ).toReal

def nonzero_levels : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure X} {p : ℝ≥0∞} (_hp : 1 ≤ p) (_ht : p ≠ ∞)
    {f : X → 𝕜}, Measurable f → MemLp f p μ →
    {x | f x ≠ 0} = (⋃ n : ℕ, {x | 1 / ((n : ℝ≥0) + 1) ≤ ‖f x‖₊}) ∧
    ∀ n : ℕ, MeasurableSet {x | 1 / ((n : ℝ≥0) + 1) ≤ ‖f x‖₊} ∧
      μ {x | 1 / ((n : ℝ≥0) + 1) ≤ ‖f x‖₊} < ∞

end Specs.JointAnalysis.AN03.ScalarLp
