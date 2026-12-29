import MathGenome.Internal.Specs.D07.Ch22.LocalizationUniversal

/-! R057-D07-502, supplement to K07.22.localization_universal. -/
namespace Specs.NotesR057.D07.U502

open Specs.D07.Ch22.LocalizationUniversal Polynomial

universe u

def CrossingLocalization : Prop :=
  ∀ (k : Type u) [CommRing k] [Nontrivial k],
    (∃ ev : CrossingRing k →+* Polynomial k,
      ev (crossingX k) = X ∧ ev (crossingY k) = 0 ∧
      ∀ a : k, ev (Ideal.Quotient.mk (CrossingIdeal k) (MvPolynomial.C a)) = C a) ∧
    (∀ n : ℕ, crossingX k ^ n ≠ 0) ∧
    Nontrivial (Localization (Submonoid.powers (crossingX k))) ∧
    crossingY k ≠ 0 ∧ crossingX k * crossingY k = 0 ∧
    algebraMap (CrossingRing k) (Localization (Submonoid.powers (crossingX k)))
      (crossingY k) = 0 ∧
    ¬ Function.Injective
      (algebraMap (CrossingRing k) (Localization (Submonoid.powers (crossingX k))))

def NilpotentLocalization : Prop :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R] (a : R), IsNilpotent a →
    Subsingleton (Localization (Submonoid.powers a)) ∧
    ¬ Function.Injective (algebraMap R (Localization (Submonoid.powers a)))

end Specs.NotesR057.D07.U502
