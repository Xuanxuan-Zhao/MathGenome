import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.Basic

open Filter Set Topology

namespace Specs.FourVolumeAnalysis.AN02

def chain_rule : Prop :=
  ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set F} {x : E} {f : E → F} {g : F → G},
    IsOpen U → x ∈ U → DifferentiableAt ℝ f x → f x ∈ interior V →
    DifferentiableAt ℝ g (f x) →
    (∀ᶠ y in 𝓝 x, y ∈ U ∧ f y ∈ V) ∧
      HasFDerivAt (g ∘ f) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x

def finite_sum_rule : Prop :=
  ∀ {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} (s : Finset ι) (f : ι → E → F),
    (∀ i ∈ s, DifferentiableAt ℝ (f i) x) →
    HasFDerivAt (∑ i ∈ s, f i) (∑ i ∈ s, fderiv ℝ (f i) x) x

def scalar_multiple_rule : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {f : E → F} (c : ℝ), DifferentiableAt ℝ f x →
    HasFDerivAt (fun y => c • f y) (c • fderiv ℝ f x) x

def reciprocal_rule : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {x : E} {q : E → ℝ},
    IsOpen U → x ∈ U → DifferentiableAt ℝ q x → q x ≠ 0 →
    HasFDerivAt (fun y => (q y)⁻¹) ((-(q x ^ 2)⁻¹) • fderiv ℝ q x) x ∧
    0 < |q x| / 2 ∧
    ∀ᶠ y in 𝓝 x, y ∈ U ∧ |q x| / 2 ≤ |q y| ∧
      (DifferentiableAt ℝ q y → DifferentiableAt ℝ (fun z => (q z)⁻¹) y)

def quotient_rule : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {f : E → F} {q : E → ℝ},
    DifferentiableAt ℝ f x → DifferentiableAt ℝ q x → q x ≠ 0 →
    DifferentiableAt ℝ (fun y => (q y)⁻¹ • f y) x ∧
    ∀ h : E, fderiv ℝ (fun y => (q y)⁻¹ • f y) x h =
      (q x)⁻¹ • fderiv ℝ f x h - (fderiv ℝ q x h / q x ^ 2) • f x

end Specs.FourVolumeAnalysis.AN02
