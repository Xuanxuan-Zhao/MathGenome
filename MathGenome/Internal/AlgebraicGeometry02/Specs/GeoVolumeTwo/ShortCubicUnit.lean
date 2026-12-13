import Mathlib.RingTheory.RingHom.Smooth

universe u

namespace Specs.GeoVolumeTwo.ShortCubicUnit

def discriminant_isUnit : Prop :=
  ∀ {R S : Type u} [CommRing R] [CommRing S] (a b : R), IsUnit (6 : R) →
    ∀ (f : R →+* S), f.Smooth → ∀ (x y : S),
    y^2 = x^3 + f a * x + f b →
    (∀ (T : Type u) [CommRing T] (h : R →+* T) (X Y : T),
      Y^2 = X^3 + h a * X + h b →
      ∃ φ : S →+* T, φ.comp f = h ∧ φ x = X ∧ φ y = Y) →
    IsUnit (4*a^3 + 27*b^2)

end Specs.GeoVolumeTwo.ShortCubicUnit
