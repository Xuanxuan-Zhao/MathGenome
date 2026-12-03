import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! Selecting the numerator degree in localization and representing the degree-zero
summand by actual stage maps. -/

open CategoryTheory CategoryTheory.Limits

universe u v w g

namespace KTheoryFoundations.GradedLocalizationSpec

/-- For colimiting coproduct legs, compatible numerator degrees and translations
reduce representation in the degree-zero summand to the transfer equation on
each summand of the selected numerator degree. -/
def stageSurjectivity : Prop :=
  ∀ {I : Type v} {K : Type w} {G : Type g} [AddCommGroup G]
    {A B : ModuleCat.{u} ℤ} {A₀ : I → ModuleCat.{u} ℤ} {B₀ : K → ModuleCat.{u} ℤ}
    (uLeg : ∀ i, A₀ i ⟶ A) (vLeg : ∀ j, B₀ j ⟶ B),
    IsColimit (Cofan.mk A uLeg) → IsColimit (Cofan.mk B vLeg) →
    ∀ (p : I → G) (q : K → G) (r : G) (j₀ : K),
    q j₀ = 0 →
    ∀ (F : A ⟶ B) (T : ℕ → B ≃ₗ[ℤ] B) (C : ℕ → ModuleCat.{u} ℤ)
      (J : ∀ n, C n ⟶ B₀ j₀),
    (∀ i, ∃ j, q j = p i ∧ ∃ f : A₀ i ⟶ B₀ j, uLeg i ≫ F = f ≫ vLeg j) →
    (∀ m a (b : B), T (m + a) b = T a (T m b)) →
    (∀ n j, ∃ k, q k = q j + n • r ∧
      ∃ t : B₀ j ⟶ B₀ k, vLeg j ≫ ModuleCat.ofHom (T n).toLinearMap = t ≫ vLeg k) →
    Monotone (fun n => LinearMap.range (J n).hom) →
    (∀ y : B₀ j₀, ∃ (m : ℕ) (z : A), T m (vLeg j₀ y) = F z) →
    (∀ (m : ℕ) (i : I), p i = m • r → ∀ x : A₀ i,
      ∃ (a : ℕ) (w : C (m + a)),
        T a (F (uLeg i x)) = T (m + a) (vLeg j₀ (J (m + a) w))) →
    ∀ y : B₀ j₀, ∃ (n : ℕ) (w : C n), J n w = y

end KTheoryFoundations.GradedLocalizationSpec
