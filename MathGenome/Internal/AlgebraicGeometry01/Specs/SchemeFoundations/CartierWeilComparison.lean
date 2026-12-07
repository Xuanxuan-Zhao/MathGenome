import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierPicard
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalSchemes
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

open AlgebraicGeometry CategoryTheory Order

universe u

namespace SchemeFoundations.CartierWeilSpecs

open DivisorSpecs LineBundleSpecs

noncomputable section

instance (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] :
    AddCommGroup (WeilClassGroup X) :=
  inferInstanceAs (AddCommGroup (WeilDiv X ⧸ PrincipalWeil X))

/-- Local factoriality means unique factorization in each local domain. -/
def LocallyFactorial (X : Scheme.{u}) : Prop :=
  ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)

/-- The codimension-one local rings of an integral normal locally Noetherian scheme are DVRs. -/
def HeightOneDVR : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X],
    Specs.SchemeFoundations.NormalSchemes.isNormal X →
    ∀ x : X, coheight x = 1 → IsDiscreteValuationRing (X.presheaf.stalk x)

/-- The divisor map is determined by the orders of local equations. The Picard group
uses tensor multiplication, and the map to the Weil class group sends the class of
the fractional line bundle of a Cartier divisor to the class of its Weil divisor. -/
def Comparison : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X],
    Specs.SchemeFoundations.NormalSchemes.isNormal X →
    ∃ w : CartierDiv X →+ WeilDiv X,
      (∀ (D : CartierDiv X) (U : X.Opens) (f : X.functionFieldˣ),
        HasEquation D U f →
        ∀ x : U, weilCoefficient (w D) x.1 = Scheme.ord f.val x.1) ∧
      (∀ (f : X.functionFieldˣ) (x : X),
        weilCoefficient (w (principalCartierHom X (Additive.ofMul f))) x =
          Scheme.ord f.val x) ∧
      Function.Injective w ∧
      (LocallyFactorial X → Function.Bijective w) ∧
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
          (LocallyFactorial X → Function.Bijective c)

end

end SchemeFoundations.CartierWeilSpecs
