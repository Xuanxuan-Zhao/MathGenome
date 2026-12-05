import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.CohomologyCrossProduct
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.HomologyCrossProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficients

/-! Relative external products and their Kronecker pairing, TOP-03 Theorem 1.2. -/

noncomputable section

open CategoryTheory
open scoped TensorProduct
open P202Specs.RelativeSingularChains (Pair ordinary relativeHomology)
open P202Specs.RelativeCupProduct (HR)
open Top03Specs.HomologyCrossProduct (homologyCrossProduct unionPair)
open Top03Specs.CohomologyCrossProduct (product)

namespace Top03Specs.RelativeExternalProducts

universe u v

/-- The representative-independent evaluation on the full dual cohomology. -/
abbrev kronecker (R : Type u) [CommRing R] (P : Pair.{v}) (n : ℕ) :=
  P202Specs.UniversalCoefficients.evaluation R R (ordinary R R P) (n : ℤ)

/-- The two branches of the pairing, allowing any bidegrees of the same total degree. -/
structure Pairing : Prop where
  matching :
    ∀ (R : Type u) [CommRing R] (P Q : Pair.{v})
      (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace) (p q : ℕ)
      (a : HR R P p) (b : HR R Q q)
      (x : relativeHomology R R P (p : ℤ)) (y : relativeHomology R R Q (q : ℤ)),
      kronecker R (unionPair P Q) (p + q)
        (product R P Q hP hQ p q (a ⊗ₜ[R] b))
        (homologyCrossProduct R P Q p q (x ⊗ₜ[R] y)) =
        kronecker R P p a x * kronecker R Q q b y
  offDiagonal :
    ∀ (R : Type u) [CommRing R] (P Q : Pair.{v})
      (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace)
      (p q r t : ℕ) (h : r + t = p + q) (_ : (r, t) ≠ (p, q))
      (a : HR R P p) (b : HR R Q q)
      (x : relativeHomology R R P (r : ℤ)) (y : relativeHomology R R Q (t : ℤ)),
      kronecker R (unionPair P Q) (p + q)
        (product R P Q hP hQ p q (a ⊗ₜ[R] b))
        (h ▸ homologyCrossProduct R P Q r t (x ⊗ₜ[R] y)) = 0

/-- The properties of the canonical shuffle and projection-cup products on the
same relative homology and cohomology modules. -/
structure Result : Prop where
  homology_cycles : Top03Specs.HomologyCrossProduct.homologyCrossProduct_represents_type.{u,v}
  homology_natural : Top03Specs.HomologyCrossProduct.homologyCrossProduct_natural_type.{u,v}
  homology_absolute : Top03Specs.HomologyCrossProduct.homologyCrossProduct_absolute_type.{u,v}
  cohomology_aw : Top03Specs.CohomologyCrossProduct.represents_type.{u,v}
  cohomology_natural : Top03Specs.CohomologyCrossProduct.naturality_type.{u,v}
  cohomology_absolute : Top03Specs.CohomologyCrossProduct.absolute_type.{u,v}
  pairing : Pairing.{u,v}

def relativeExternalProducts_type : Prop := Result.{u,v}

end Top03Specs.RelativeExternalProducts
