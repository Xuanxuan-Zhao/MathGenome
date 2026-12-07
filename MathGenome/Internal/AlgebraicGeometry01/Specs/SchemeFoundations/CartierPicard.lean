import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemeFoundations.CartierPicardSpecs

open DivisorSpecs LineBundleSpecs
noncomputable section

/-- The Cartier class group is the quotient by the divisors of global rational units. -/
abbrev CartierClassGroup (X : Scheme.{u}) [IsIntegral X] :=
  CartierDiv X ⧸ (principalCartierHom X).range

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
instance (X : Scheme.{u}) [IsIntegral X] : AddCommGroup (CartierClassGroup X) :=
  @QuotientAddGroup.Quotient.addCommGroup (CartierDiv X) (inferInstance : AddCommGroup (CartierDiv X))
    (principalCartierHom X).range

/-- Every line bundle on an integral scheme is the fractional module of a Cartier divisor. -/
def RepresentsLineBundles : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] (L : LineBundle X),
    ∃ D : CartierDiv X, Nonempty (associatedModule D ≅ L.val)

/-- The kernel and surjectivity of the Cartier-to-Picard map, and its induced isomorphism.
The group operation on the isomorphism classes of line bundles is tensor product. -/
def Comparison : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X], ∃ G : CommGroup (Pic X),
    letI : CommGroup (Pic X) := G
    (∀ (h : IsLineBundle (unit X)), (1 : Pic X) = picClass ⟨unit X, h⟩) ∧
    (∀ (L M : LineBundle X) (h : IsLineBundle (tensor L.val M.val)),
      picClass L * picClass M = picClass ⟨tensor L.val M.val, h⟩) ∧
    ∃ p : CartierDiv X →+ Additive (Pic X),
      (∀ (D : CartierDiv X) (h : IsLineBundle (associatedModule D)),
        p D = Additive.ofMul (picClass ⟨associatedModule D, h⟩)) ∧
      p.ker = (principalCartierHom X).range ∧
      Function.Surjective p ∧
      ∃ e : CartierClassGroup X ≃+ Additive (Pic X),
        ∀ D : CartierDiv X, e (QuotientAddGroup.mk (s := (principalCartierHom X).range) D) = p D

end

end SchemeFoundations.CartierPicardSpecs
