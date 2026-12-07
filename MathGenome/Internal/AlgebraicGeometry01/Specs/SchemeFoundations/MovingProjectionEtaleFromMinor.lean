import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.Unramified.LocalRing

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u v w

namespace Specs.SchemeFoundations.MovingProjectionEtaleFromMinor

/-- The rational point determined by evaluation in the ground field. -/
def rationalPoint {k : Type u} {R : Type v} [Field k] [CommRing R] [Algebra k R]
    (f : R →ₐ[k] k) : PrimeSpectrum R :=
  ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime f.toRingHom⟩

/-- Extend the rational evaluation to the chart where the denominator is invertible. -/
noncomputable def awayEvaluation {k : Type u} {B : Type v} [Field k] [CommRing B]
    [Algebra k B] (f : B →ₐ[k] k) (g : B) (hg : f g ≠ 0) :
    Localization.Away g →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom g (f := f) (isUnit_iff_ne_zero.mpr hg)

/-- The localized coordinate minors generate the point ideal only under the
stated spanning hypothesis. Together with the ratio formulas this gives unramifiedness. -/
def unramifiedAtOfCoordinateMinorType : Prop :=
  ∀ {k : Type u} {A : Type v} {B : Type w} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : B →ₐ[k] k) (g : B) (hg : f g ≠ 0)
    (ψ : A →ₐ[k] Localization.Away g) (_ : ψ.toRingHom.FiniteType)
    {n : ℕ} (G : Fin n → B) (a : Fin n → A)
    (_ : ∀ r, algebraMap B (Localization.Away g) g * ψ (a r) =
      algebraMap B (Localization.Away g) (G r))
    (_ : Ideal.span (Set.range fun r : Fin n =>
      algebraMap B (Localization.AtPrime (rationalPoint f).asIdeal)
        (algebraMap k B (f g) * G r - algebraMap k B (f (G r)) * g)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime (rationalPoint f).asIdeal)),
    letI : Algebra A (Localization.Away g) := ψ.toRingHom.toAlgebra
    Algebra.IsUnramifiedAt A (rationalPoint (awayEvaluation f g hg)).asIdeal

/-- Unramifiedness at the rational chart point gives an étale source open for
the finite flat morphism. -/
def etaleNeighborhoodOfChartType : Prop :=
  ∀ {k : Type v} {A B : Type u} [Field k] [CommRing A] [IsNoetherianRing A]
    [CommRing B] [Algebra k A] [Algebra k B]
    (f : B →ₐ[k] k) (g : B) (hg : f g ≠ 0) (ψ : A →ₐ[k] Localization.Away g)
    {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π]
    (e : Spec (.of (Localization.Away g)) ⟶ X) [IsOpenImmersion e]
    (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j]
    (_ : e ≫ π = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ j),
    letI : Algebra A (Localization.Away g) := ψ.toRingHom.toAlgebra
    Algebra.IsUnramifiedAt A (rationalPoint (awayEvaluation f g hg)).asIdeal →
    ∃ U : X.Opens, e (rationalPoint (awayEvaluation f g hg)) ∈ U ∧ Etale (U.ι ≫ π)

end Specs.SchemeFoundations.MovingProjectionEtaleFromMinor
