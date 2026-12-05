import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.PontryaginDual

/-! Specifications for the compact-open character group and the scalar Haar Fourier integral. -/

open MeasureTheory
open scoped ComplexConjugate

namespace Specs.AN06.Groups

universe u

def characterGroupType :=
  (G : Type u) → [Monoid G] → [TopologicalSpace G] → Type u

def characterGroup (G : Type u) [Monoid G] [TopologicalSpace G] : Type u :=
  PontryaginDual G

def addCharacterGroupType :=
  (A : Type u) → [AddMonoid A] → [TopologicalSpace A] → Type u

def addCharacterGroup (A : Type u) [AddMonoid A] [TopologicalSpace A] : Type u :=
  PontryaginDual (Multiplicative A)

section Monoid

variable {G : Type u} [Monoid G] [TopologicalSpace G]

def bidualEvalType :=
  {G : Type u} → [Monoid G] → [TopologicalSpace G] →
    G →* PontryaginDual (PontryaginDual G)

noncomputable def bidualEval : G →* PontryaginDual (PontryaginDual G) where
  toFun x := show PontryaginDual (PontryaginDual G) from
    { toFun := fun χ => χ x
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := show Continuous (fun χ : G →ₜ* Circle => χ x) from
        continuous_eval_const x }
  map_one' := PontryaginDual.ext fun χ => map_one χ
  map_mul' x y := PontryaginDual.ext fun χ => map_mul χ x y

def continuousBidualEvalProp : Prop :=
  ∀ (G : Type u) [Monoid G] [TopologicalSpace G] [LocallyCompactSpace G],
    Continuous (bidualEval (G := G))

variable [MeasurableSpace G]

def fourierIntegralType :=
  {G : Type u} → [Monoid G] → [TopologicalSpace G] → [MeasurableSpace G] →
    Measure G → (G → ℂ) → PontryaginDual G → ℂ

noncomputable def fourierIntegral (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) : ℂ :=
  ∫ x, f x * conj (χ x : ℂ) ∂μ

def fourierType :=
  {G : Type u} → [Monoid G] → [TopologicalSpace G] → [MeasurableSpace G] →
    (μ : Measure G) → (G →₁[μ] ℂ) → PontryaginDual G → ℂ

noncomputable def fourier (μ : Measure G) (f : G →₁[μ] ℂ) (χ : PontryaginDual G) : ℂ :=
  ∫ x, f x * conj (χ x : ℂ) ∂μ

def integrableFourierIntegrandProp : Prop :=
  ∀ {G : Type u} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] {μ : Measure G} {f : G → ℂ},
    Integrable f μ → ∀ χ : PontryaginDual G,
      Integrable (fun x => f x * conj (χ x : ℂ)) μ

def fourierIntegralCongrAeProp : Prop :=
  ∀ {G : Type u} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} {f g : G → ℂ},
    f =ᵐ[μ] g → fourierIntegral μ f = fourierIntegral μ g

def integrableFourierL1IntegrandProp : Prop :=
  ∀ {G : Type u} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] {μ : Measure G}
    (f : G →₁[μ] ℂ) (χ : PontryaginDual G),
    Integrable (fun x => f x * conj (χ x : ℂ)) μ

def fourierEqOfAeEqProp : Prop :=
  ∀ {G : Type u} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} (f : G →₁[μ] ℂ) {g : G → ℂ},
    (f : G → ℂ) =ᵐ[μ] g → fourier μ f = fourierIntegral μ g

end Monoid

end Specs.AN06.Groups
