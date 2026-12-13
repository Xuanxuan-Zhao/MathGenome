import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Divisors
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Local

open AlgebraicGeometry CategoryTheory Order
open SchemeFoundations SchemeFoundations.DivisorSpecs SchemeFoundations.LineBundleSpecs
universe u
namespace Specs.GeoVolumeTwo.SmoothFactorial

def principal : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (p : Ideal R) [p.IsPrime], p.height = 1 → p.IsPrincipal

def factorial : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    IsDomain R ∧ UniqueFactorizationMonoid R

def comparison : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [Smooth f] [IsIntegral X] [IsLocallyNoetherian X],
    CartierWeilSpecs.LocallyFactorial X ∧
    ∃ w : CartierDiv X →+ WeilDiv X,
      (∀ (D : CartierDiv X) (U : X.Opens) (f : X.functionFieldˣ),
        HasEquation D U f →
        ∀ x : U, weilCoefficient (w D) x.1 = Scheme.ord f.val x.1) ∧
      (∀ (f : X.functionFieldˣ) (x : X),
        weilCoefficient (w (principalCartierHom X (Additive.ofMul f))) x =
          Scheme.ord f.val x) ∧
      Function.Injective w ∧
      Function.Bijective w ∧
      ∃ G : CommGroup (Pic X),
        letI : CommGroup (Pic X) := G
        (∀ (h : IsLineBundle (unit X)), (1 : Pic X) = picClass ⟨unit X, h⟩) ∧
        (∀ (L M : LineBundle X) (h : IsLineBundle (tensor L.val M.val)),
          picClass L * picClass M = picClass ⟨tensor L.val M.val, h⟩) ∧
        ∃ c : Additive (Pic X) →+ WeilClassGroup X,
          (∀ (D : CartierDiv X) (h : IsLineBundle (associatedModule D)),
            c (Additive.ofMul (picClass ⟨associatedModule D, h⟩)) =
              QuotientAddGroup.mk (s := PrincipalWeil X) (w D)) ∧
          Function.Injective c ∧
          Function.Bijective c

def boundary : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [Smooth f] [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (U : X.Opens), IsAffineOpen U → Nonempty U →
      ∃ D : EffectiveCartier X, (D.val.support : Set X) = (U : Set X)ᶜ

end Specs.GeoVolumeTwo.SmoothFactorial
