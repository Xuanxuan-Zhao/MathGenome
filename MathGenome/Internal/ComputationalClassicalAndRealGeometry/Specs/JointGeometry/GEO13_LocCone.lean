import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Localization.Defs

namespace Specs.JointGeometry.GEO13

universe u

def QuotientLocalizationType := ∀ {A : Type u} [CommRing A], Ideal A → Submonoid A → Type u

/-- The localization of the quotient at the image of the original submonoid. -/
abbrev QuotientLocalization {A : Type u} [CommRing A] (I : Ideal A) (S : Submonoid A) :=
  Localization (S.map (Ideal.Quotient.mk I))

def quotientLocalizationMapType :=
  ∀ {A : Type u} [CommRing A] (I : Ideal A) (S : Submonoid A), A →+* QuotientLocalization I S

/-- The composite of the quotient and localization maps. -/
abbrev quotientLocalizationMap {A : Type u} [CommRing A] (I : Ideal A) (S : Submonoid A) :
    A →+* QuotientLocalization I S :=
  (algebraMap (A ⧸ I) (QuotientLocalization I S)).comp (Ideal.Quotient.mk I)

def localizedPreorderingType :=
  ∀ {A : Type u} [CommRing A] (I : Ideal A) (S : Submonoid A),
    Set A → Set (QuotientLocalization I S)

/-- Fractions with numerator from the preordering and denominator a square from the submonoid. -/
def localizedPreordering {A : Type u} [CommRing A] (I : Ideal A) (S : Submonoid A)
    (T : Set A) : Set (QuotientLocalization I S) :=
  {x | ∃ t ∈ T, ∃ s : S,
    x = IsLocalization.mk' (QuotientLocalization I S) (Ideal.Quotient.mk I t)
      ((⟨Ideal.Quotient.mk I ↑s, S.apply_coe_mem_map (Ideal.Quotient.mk I) s⟩ :
        S.map (Ideal.Quotient.mk I)) ^ 2)}

def localizedPreordering_isLeast : Prop :=
  ∀ {A : Type u} [CommRing A] (I : Ideal A) (S : Submonoid A) (T : Set A),
    IsPreordering T →
    IsLeast {P : Set (QuotientLocalization I S) |
      IsPreordering P ∧ quotientLocalizationMap I S '' T ⊆ P} (localizedPreordering I S T)

def neg_one_mem_localizedPreordering_iff : Prop :=
  ∀ {A : Type u} [CommRing A] (I : Ideal A) (S : Submonoid A) (T : Set A),
    IsPreordering T →
    (-1 ∈ localizedPreordering I S T ↔
      ∃ s ∈ S, ∃ t ∈ T, ∃ i ∈ I, s ^ 2 + t + i = 0)

end Specs.JointGeometry.GEO13
