import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp

open Filter Function Set

namespace Specs.YeChenExp.CExclude

open CAnnulus CAnnulusDef CReturnDef CNesting

/-- The conclusions hold for the very same embedded return annulus, using its
zero-iterate section charts. The section is fixed before the ultrafilter limit. -/
def annulus_exclusion_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {c : ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b α γ x σ : ℝ}
    {U V : ι → Set ℂ},
    let f := Exp.f c
    let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
    let D := fun i => annulusInnerDisk (Φ i) x
    c ≠ 0 →
    ReturnData l f I chart p q a b →
    IsAnnulusInterval I α γ →
    x ∈ Ioo α γ →
    (∀ s t r v : ℝ, returnRectangle s t r v ⊆ returnStrip I →
      ∀ᶠ i in l.toFilter, ∀ z ∈ returnRectangle s t r v, chart i z ≠ 0) →
    (∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id α γ σ) →
    (∀ s t : ℝ, α < s → s ≤ t → t < γ →
      ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter,
        ∀ j : ℤ, AnnulusChartOn (Φ i) id
          (annulusIterateChart f (chart i) (p i) (q i) j)
          (annulusBaseHeight (p i) (q i) a b j) α γ σ x s t R ε) →
    (I = univ → ∀ᶠ i in l.toFilter, (0 : ℂ) ∉ closure (D i)) ∧
    (∀ d : ι → ℕ, (∀ᶠ i in l.toFilter, 0 < d i) →
      ReturnConverges l.toFilter (returnStrip I) f chart d 0 →
      (∀ᶠ i in l.toFilter, (0 : ℂ) ∉ closure (D i)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ z ∈ closure (D i),
        ‖(f^[d i]) z / z - 1‖ < ε)

/-- At any prescribed mark in the strip, the annulus construction supplies the
section to which both exclusion conclusions apply. -/
def annulus_exclusion_at_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {c : ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b x : ℝ},
    let f := Exp.f c
    c ≠ 0 →
    ReturnData l f I chart p q a b →
    x ∈ I →
    (∀ s t r v : ℝ, returnRectangle s t r v ⊆ returnStrip I →
      ∀ᶠ i in l.toFilter, ∀ z ∈ returnRectangle s t r v, chart i z ≠ 0) →
    ∃ (α γ σ : ℝ) (U V : ι → Set ℂ),
      let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
      let D := fun i => annulusInnerDisk (Φ i) x
      IsAnnulusInterval I α γ ∧ x ∈ Ioo α γ ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id α γ σ) ∧
      (I = univ → ∀ᶠ i in l.toFilter, (0 : ℂ) ∉ closure (D i)) ∧
      (∀ d : ι → ℕ, (∀ᶠ i in l.toFilter, 0 < d i) →
        ReturnConverges l.toFilter (returnStrip I) f chart d 0 →
        (∀ᶠ i in l.toFilter, (0 : ℂ) ∉ closure (D i)) ∧
        ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ z ∈ closure (D i),
          ‖(f^[d i]) z / z - 1‖ < ε)

end Specs.YeChenExp.CExclude
