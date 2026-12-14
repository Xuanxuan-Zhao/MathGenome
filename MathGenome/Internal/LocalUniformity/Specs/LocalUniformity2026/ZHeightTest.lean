import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZQuotient
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace LocalUniformity.Eisenstein.ZHeightTestSpec

open Hyperbolic ZSeriesSpec ZQuotientSpec
open KubSpec (Group)

noncomputable section

local instance (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) := borel _

abbrev L2 {X : Type} [MeasurableSpace X] (μ : Measure X) := Lp ℂ 2 μ

/-- A closed fundamental parallelogram, with its two real-linearly independent edges. -/
structure PeriodCell where
  origin : ℂ
  edge₁ : ℂ
  edge₂ : ℂ
  independent : edge₁.re * edge₂.im - edge₂.re * edge₁.im ≠ 0

def PeriodCell.area (Q : PeriodCell) : ℝ :=
  |Q.edge₁.re * Q.edge₂.im - Q.edge₂.re * Q.edge₁.im|

def PeriodCell.region (Q : PeriodCell) : Set ℂ :=
  (fun t : ℝ × ℝ => Q.origin + (t.1 : ℂ) * Q.edge₁ + (t.2 : ℂ) * Q.edge₂) ''
    (Icc 0 1 ×ˢ Icc 0 1)

def prism (Q : PeriodCell) (a b : ℝ) : Set Coordinates :=
  {p | horizontal p ∈ Q.region ∧ p 2 ∈ Icc a b}

def prismVolume (Q : PeriodCell) (a b : ℝ) : Measure Coordinates :=
  volume.restrict (prism Q a b)

def PeriodCharacter (Q : PeriodCell) (η : ℂ → ℂ) : Prop :=
  Continuous η ∧ (∀ z, ‖η z‖ = 1) ∧
    (∀ z w, η (z + w) = η z * η w) ∧ η Q.edge₁ = 1 ∧ η Q.edge₂ = 1

def HeightTest (a b : ℝ) (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo a b

/-- Extend the quotient projection to ambient coordinates for use with restricted measures. -/
def projection (H : Subgroup Group) (p : Coordinates) : OrbitSpace H := by
  classical
  exact
  if hp : p ∈ upper then project H ⟨p, hp⟩
  else project H ⟨fun _ => 1, by norm_num [upper]⟩

def translatedProjection (H : Subgroup Group) (g : Group) (p : Coordinates) : OrbitSpace H := by
  classical
  exact
  projection H (integralAction g p)

/-- The volume induced by the hyperbolic metric, expressed in injective projection charts. -/
def IsQuotientVolume (H : Subgroup Group) (μ : Measure (OrbitSpace H)) : Prop :=
  ∀ U : Set Coordinates, IsOpen U → U ⊆ upper → InjOn (projection H) U →
    Measure.map (projection H) (hyperbolicVolume.restrict U) =
      μ.restrict (projection H '' U)

def quotientVolumeStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m →
    ∃ μ : Measure (OrbitSpace H), IsQuotientVolume H μ

def pullbackStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m →
    ∀ (μ : Measure (OrbitSpace H)), IsQuotientVolume H μ →
    ∀ (g : Group) (Q : PeriodCell) (a b : ℝ), 0 < a → a < b →
    ∀ W : Set (OrbitSpace H), IsOpen W → translatedProjection H g '' prism Q a b ⊆ W →
    ∃ P : L2 (μ.restrict W) →L[ℂ] L2 (prismVolume Q a b),
      ∀ f : L2 (μ.restrict W),
        P f =ᵐ[prismVolume Q a b] fun p => f (translatedProjection H g p)

/-- Laurent coefficients are indexed from exponent minus N. The regularized series
converges in norm on a punctured neighborhood of its center. -/
def LaurentExpansion {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (s₀ : ℂ) (N : ℕ) (c : ℕ → E) : Prop :=
  ∀ᶠ s in 𝓝[≠] s₀, HasSum (fun n : ℕ => (s - s₀)^n • c n) ((s - s₀)^N • F s)

def functionalStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m →
    ∀ (μ : Measure (OrbitSpace H)), IsQuotientVolume H μ →
    ∀ (g : Group) (Q : PeriodCell) (a b : ℝ), 0 < a → a < b →
    ∀ W : Set (OrbitSpace H), IsOpen W → translatedProjection H g '' prism Q a b ⊆ W →
    ∀ (η : ℂ → ℂ) (φ : ℝ → ℂ), PeriodCharacter Q η → HeightTest a b φ →
    ∃ L : L2 (μ.restrict W) →L[ℂ] ℂ,
      (∀ f, L f = ∫ p, f (translatedProjection H g p) * star (η (horizontal p)) *
        φ (p 2) / (Q.area : ℂ) ∂prismVolume Q a b) ∧
      ∀ (F : ℂ → L2 (μ.restrict W)) s₀ N c, LaurentExpansion F s₀ N c →
        LaurentExpansion (L ∘ F) s₀ N (L ∘ c)

/-- The identity principle on each compact prism applies to the two local L² expressions
obtained by period or translate pullback. The equality is of meromorphic germs. -/
def continuationStatement : Prop :=
  ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G],
    ∀ (P : E →L[ℂ] G) (Q : F →L[ℂ] G) (f : ℂ → E) (g : ℂ → F)
      (D O : Set ℂ), IsOpen D → IsPreconnected D → IsOpen O → O.Nonempty → O ⊆ D →
    MeromorphicOn f D → MeromorphicOn g D → EqOn (P ∘ f) (Q ∘ g) O →
    ∀ s ∈ D, P ∘ f =ᶠ[𝓝[≠] s] Q ∘ g

end
end LocalUniformity.Eisenstein.ZHeightTestSpec
