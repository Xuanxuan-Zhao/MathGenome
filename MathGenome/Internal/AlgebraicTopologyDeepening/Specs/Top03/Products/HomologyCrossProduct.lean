import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.RelativeEZ
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularChains

/-! The homological part of TOP-03 Theorem 1.2. -/

noncomputable section

open CategoryTheory HomologicalComplex
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.AlexanderWhitney (Diagonal productSpace)
open P202.Homology.CoefficientExtension (ordinaryRelativeExtensionIso ordinaryRelativeHomologyIso)
open Top03.Products.Expected (productSubspaces productPairMap)
open Top03Specs.QuotientEZ (Comparison)
open Top03Specs.TensorQuotient (relativeTotal)
open Top03Specs.RelativeEZ (relativeShuffle)

namespace Top03Specs.HomologyCrossProduct

universe u v
variable (R : Type u) [CommRing R]

abbrev unionPair (P Q : Pair.{v}) := (productSubspaces P Q).unionPair

abbrev nonnegativeChains (P : Pair.{v}) := nonnegative R R P

/-- Homology in the integer grading, identified with homology in nonnegative degree. -/
abbrev homologyIso (P : Pair.{v}) (n : ℕ) :
    relativeHomology R R P (n : ℤ) ≅ (nonnegativeChains R P).homology n :=
  ordinaryRelativeHomologyIso R R P n

/-- The actual relative shuffle expressed on nonnegative complexes. -/
def shuffleNonnegative (e : Comparison.{u,v} R) (P Q : Pair.{v}) :
    relativeTotal R P Q ⟶ nonnegativeChains R (unionPair P Q) :=
  ((degreeEmbedding 0).extendFunctor (ModuleCat.{max u v} R)).preimage
    (relativeShuffle R e P Q ≫ (ordinaryRelativeExtensionIso R R (unionPair P Q)).hom)

/-- Inclusion of the indicated bidegree into the tensor total. -/
def tensorEntry {K L : ChainComplex (ModuleCat.{max u v} R) ℕ}
    (p q : ℕ) (a : K.X p) (b : L.X q) : P202.ThomClass.TensorTotal R K L (p + q) := by
  classical
  exact Pi.single (⟨(p, q), rfl⟩ : Diagonal (p + q)) (a ⊗ₜ[R] b)

abbrev ProductMap (P Q : Pair.{v}) (p q : ℕ) :=
  relativeHomology R R P (p : ℤ) ⊗[R] relativeHomology R R Q (q : ℤ) →ₗ[R]
    relativeHomology R R (unionPair P Q) ((p + q : ℕ) : ℤ)

/-- The product is prescribed on all pairs of cycle representatives, with no extra sign. -/
def Represents (e : Comparison.{u,v} R) (P Q : Pair.{v}) (p q : ℕ)
    (F : ProductMap R P Q p q) : Prop :=
  ∀ (a : (nonnegativeChains R P).cycles p) (b : (nonnegativeChains R Q).cycles q),
    ∃ z : (nonnegativeChains R (unionPair P Q)).cycles (p + q),
      (nonnegativeChains R (unionPair P Q)).iCycles (p + q) z =
        (shuffleNonnegative R e P Q).f (p + q)
          (tensorEntry R p q ((nonnegativeChains R P).iCycles p a)
            ((nonnegativeChains R Q).iCycles q b)) ∧
      F ((homologyIso R P p).inv ((nonnegativeChains R P).homologyπ p a) ⊗ₜ[R]
          (homologyIso R Q q).inv ((nonnegativeChains R Q).homologyπ q b)) =
        (homologyIso R (unionPair P Q) (p + q)).inv
          ((nonnegativeChains R (unionPair P Q)).homologyπ (p + q) z)

def homologyCrossProduct_type :=
  ∀ (R : Type u) [CommRing R] (P Q : Pair.{v}) (p q : ℕ), ProductMap R P Q p q

/-- Choice by the cycle formula. The representative theorem establishes the defining
case, in which the formula characterizes the map on homology. -/
def homologyCrossProduct : homologyCrossProduct_type.{u,v} := by
  classical
  intro R _ P Q p q
  exact if h : ∃ F : ProductMap R P Q p q, ∀ e, Represents R e P Q p q F then
    h.choose else 0

def homologyCrossProduct_represents_type : Prop :=
  ∀ (R : Type u) [CommRing R] (e : Comparison.{u,v} R) (P Q : Pair.{v}) (p q : ℕ),
    Represents R e P Q p q (homologyCrossProduct R P Q p q)

def homologyCrossProduct_natural_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') (p q : ℕ),
    ((relativeHomologyFunctor R R ((p + q : ℕ) : ℤ)).map
      (productPairMap f g).unionMap).hom.comp (homologyCrossProduct R P Q p q) =
    (homologyCrossProduct R P' Q' p q).comp (TensorProduct.map
      ((relativeHomologyFunctor R R (p : ℤ)).map f).hom
      ((relativeHomologyFunctor R R (q : ℤ)).map g).hom)

/-- Absolute homology maps to relative homology by the canonical chain quotient.
These are the maps from the empty-subspace pairs under the usual identification. -/
abbrev absoluteToRelative (P : Pair.{v}) (n : ℕ) :=
  homologyMap (projection (ordinaryFunctor R R) P) (n : ℤ)

/-- The ordinary shuffle product in the integer-indexed ordinary homology modules. -/
def absoluteCrossProduct (X Y : TopCat.{v}) (p q : ℕ) :
    homology R R X (p : ℤ) ⊗[R] homology R R Y (q : ℤ) →ₗ[R]
      homology R R (productSpace X Y) ((p + q : ℕ) : ℤ) :=
  (P202Specs.EilenbergZilber.ordinaryHomologyIso R (productSpace X Y) (p + q)).inv.hom.comp
    (((P202.EilenbergZilber.externalProductData R).map X Y p q).comp (TensorProduct.map
      (P202Specs.EilenbergZilber.ordinaryHomologyIso R X p).hom.hom
      (P202Specs.EilenbergZilber.ordinaryHomologyIso R Y q).hom.hom))

def homologyCrossProduct_absolute_type : Prop :=
  ∀ (R : Type u) [CommRing R] (P Q : Pair.{v}) (p q : ℕ),
    (absoluteToRelative R (unionPair P Q) (p + q)).hom.comp
      (absoluteCrossProduct R P.space Q.space p q) =
    (homologyCrossProduct R P Q p q).comp (TensorProduct.map
      (absoluteToRelative R P p).hom (absoluteToRelative R Q q).hom)

end Top03Specs.HomologyCrossProduct
