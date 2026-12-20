import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficients
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.RelativeCupProduct

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped TensorProduct

namespace Geo0702.Cohomology.Spec

open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.AlexanderWhitney
open P202Specs.RelativeCupProduct

universe u v w t

abbrev Absolute (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ) :=
  ordinaryCohomology R R X n

abbrev Relative (R : Type u) [CommRing R] (P : Pair.{w}) (n : ℤ) :=
  relativeCohomology R R P n

abbrev pair (X : Type w) [TopologicalSpace X] (A : Set X) : Pair.{w} :=
  ⟨TopCat.of X, A⟩

variable (R : Type u) [CommRing R]

def pullback {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℤ) :
    Absolute R Y n →ₗ[R] Absolute R X n :=
  ((ordinaryCohomologyFunctor R R n).map f.op).hom

def relativePullback {P Q : Pair.{w}} (f : P ⟶ Q) (n : ℤ) :
    Relative R Q n →ₗ[R] Relative R P n :=
  ((relativeCohomologyFunctor R R n).map f.op).hom

def forgetRelative (P : Pair.{w}) (n : ℤ) : Relative R P n →ₗ[R] Absolute R P.space n :=
  (homologyMap (relativeToAbsolute R R P) n).hom

def eval (X : TopCat.{w}) (n : ℤ) : Absolute R X n →ₗ[R] (homology R R X n →ₗ[R] R) :=
  P202Specs.UniversalCoefficientsCohomology.evaluation R R (ordinaryComplex R R X) n

def relativeEval (P : Pair.{w}) (n : ℤ) :
    Relative R P n →ₗ[R] (relativeHomology R R P n →ₗ[R] R) :=
  P202Specs.UniversalCoefficientsCohomology.evaluation R R (ordinary R R P) n

def negative_type : Prop := P202Specs.CohomologyPairs.Expected.negative.{u,u,w} R R

def exterior (C : P202Specs.CupProduct.NaturalCohomologyRing.{u,w} R)
    {X Y : TopCat.{w}} (p q : ℕ) (a : Absolute R X p) (b : Absolute R Y q) :
    Absolute R (productSpace X Y) ((p + q : ℕ) : ℤ) :=
  (C.ring (productSpace X Y)).product p q
    (pullback R (firstProjection X Y) p a) (pullback R (secondProjection X Y) q b)

def productSubspaces (P Q : Pair.{w}) : TwoSubspaces.{w} where
  space := productSpace P.space Q.space
  left := Prod.fst ⁻¹' P.subspace
  right := Prod.snd ⁻¹' Q.subspace

def relativeExterior (C : NaturalRelativeCupProduct.{u,w} R)
    {P Q : Pair.{w}} (h : (productSubspaces P Q).IsOpen)
    (p q : ℕ) (a : Relative R P p) (b : Relative R Q q) :
    Relative R (productSubspaces P Q).unionPair ((p + q : ℕ) : ℤ) :=
  C.product (productSubspaces P Q) h p q
    (relativePullback R (show (productSubspaces P Q).leftPair ⟶ P from
      ⟨firstProjection P.space Q.space, fun _ hx => hx⟩) p a ⊗ₜ[R]
     relativePullback R (show (productSubspaces P Q).rightPair ⟶ Q from
      ⟨secondProjection P.space Q.space, fun _ hx => hx⟩) q b)

/-- Work in abelian groups so coefficient changes need only be additive. -/
abbrev asAb (K : CochainComplex (ModuleCat.{v} R) ℤ) :=
  ((forget₂ (ModuleCat.{v} R) Ab.{v}).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

def homologyAbIso (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    (asAb R K).homology n ≅ (forget₂ (ModuleCat.{v} R) Ab.{v}).obj (K.homology n) :=
  (K.sc n).mapHomologyIso (forget₂ (ModuleCat.{v} R) Ab.{v})

variable {R} {S : Type u} [CommRing S]

/-- Induce a map on the actual P202 cohomology groups by forgetting scalars. -/
def inducedCoefficientMap {K : CochainComplex (ModuleCat.{v} R) ℤ}
    {L : CochainComplex (ModuleCat.{v} S) ℤ}
    (F : asAb R K ⟶ asAb S L) (n : ℤ) : K.homology n →+ L.homology n :=
  (homologyAbIso R K n).inv ≫ homologyMap F n ≫ (homologyAbIso S L n).hom |>.hom

def simplexValue (X : TopCat.{w}) (n : ℕ) (a : (ordinaryCochains R R X).X (n : ℤ))
    (s : Simplex X n) : R :=
  ordinaryCochainsEquiv R R X n a (Finsupp.single s 1)

def relativeSimplexValue (P : Pair.{w}) (n : ℕ)
    (a : (relativeCochains R R P).X (n : ℤ)) (s : Simplex P.space n) : R :=
  (show chainQuotient R R P n →ₗ[R] R from quotientCochainsEquiv R R P n a)
    (Submodule.Quotient.mk (Finsupp.single s 1))

/-- Coefficient changes use the given additive map on each singular simplex. -/
structure CoefficientMaps (g : R →+ S) where
  absolute : ∀ X : TopCat.{w}, asAb R (ordinaryCochains R R X) ⟶
    asAb S (ordinaryCochains S S X)
  relative : ∀ P : Pair.{w}, asAb R (relativeCochains R R P) ⟶
    asAb S (relativeCochains S S P)
  absolute_value : ∀ (X : TopCat.{w}) (n : ℕ) (a : (ordinaryCochains R R X).X (n : ℤ))
    (s : Simplex X n), simplexValue X n ((absolute X).f (n : ℤ) a) s = g (simplexValue X n a s)
  relative_value : ∀ (P : Pair.{w}) (n : ℕ)
    (a : (relativeCochains R R P).X (n : ℤ)) (s : Simplex P.space n),
    relativeSimplexValue P n ((relative P).f (n : ℤ) a) s = g (relativeSimplexValue P n a s)

def coefficientMaps_type : Prop :=
  ∀ (g : R →+ S), Nonempty (CoefficientMaps.{u,w} g)

def absoluteCoefficientMap (g : R →+ S) (F : CoefficientMaps.{u,w} g)
    (X : TopCat.{w}) (n : ℤ) : Absolute R X n →+ Absolute S X n :=
  inducedCoefficientMap (F.absolute X) n

def relativeCoefficientMap (g : R →+ S) (F : CoefficientMaps.{u,w} g)
    (P : Pair.{w}) (n : ℤ) : Relative R P n →+ Relative S P n :=
  inducedCoefficientMap (F.relative P) n

def absolute_type := ∀ (R : Type u) [CommRing R], TopCat.{w} → ℤ → ModuleCat.{max u w} R
def relative_type := ∀ (R : Type u) [CommRing R], Pair.{w} → ℤ → ModuleCat.{max u w} R
def pullback_type := ∀ (R : Type u) [CommRing R] {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℤ),
  Absolute R Y n →ₗ[R] Absolute R X n
def relativePullback_type := ∀ (R : Type u) [CommRing R] {P Q : Pair.{w}} (f : P ⟶ Q) (n : ℤ),
  Relative R Q n →ₗ[R] Relative R P n
def forgetRelative_type := ∀ (R : Type u) [CommRing R] (P : Pair.{w}) (n : ℤ),
  Relative R P n →ₗ[R] Absolute R P.space n
def eval_type := ∀ (R : Type u) [CommRing R] (X : TopCat.{w}) (n : ℤ),
  Absolute R X n →ₗ[R] (homology R R X n →ₗ[R] R)
def relativeEval_type := ∀ (R : Type u) [CommRing R] (P : Pair.{w}) (n : ℤ),
  Relative R P n →ₗ[R] (relativeHomology R R P n →ₗ[R] R)
def exterior_type := ∀ (R : Type u) [CommRing R]
    (C : P202Specs.CupProduct.NaturalCohomologyRing.{u,w} R)
    {X Y : TopCat.{w}} (p q : ℕ), Absolute R X p → Absolute R Y q →
      Absolute R (productSpace X Y) ((p + q : ℕ) : ℤ)
def relativeExterior_type := ∀ (R : Type u) [CommRing R]
    (C : NaturalRelativeCupProduct.{u,w} R)
    {P Q : Pair.{w}} (h : (productSubspaces P Q).IsOpen)
    (p q : ℕ), Relative R P p → Relative R Q q →
      Relative R (productSubspaces P Q).unionPair ((p + q : ℕ) : ℤ)
def absoluteCoefficientMap_type := ∀ {R : Type u} [CommRing R] {S : Type u} [CommRing S]
    (g : R →+ S) (F : CoefficientMaps.{u,w} g) (X : TopCat.{w}) (n : ℤ),
    Absolute R X n →+ Absolute S X n
def relativeCoefficientMap_type := ∀ {R : Type u} [CommRing R] {S : Type u} [CommRing S]
    (g : R →+ S) (F : CoefficientMaps.{u,w} g) (P : Pair.{w}) (n : ℤ),
    Relative R P n →+ Relative S P n

def negativeDegrees_type : Prop :=
  ∀ (R : Type u) [CommRing R], negative_type.{u,w} R

def coefficientChange_type : Prop := ∀ (R S : Type u) [CommRing R] [CommRing S],
  coefficientMaps_type.{u,w} (R := R) (S := S)

/-! Bind the reused propositions from this independent Spec module. -/

def cohomologyRing_type : Prop :=
  P202Specs.CupProduct.cohomologyRing_type.{u,w}

def relativeCupProduct_type : Prop :=
  P202Specs.RelativeCupProduct.product_type.{u,w}

def pullbackOnCochains_type : Prop :=
  P202Specs.CohomologyPairs.pullback_type.{u,v,w}

def evaluationOnCycles_type : Prop :=
  P202Specs.UniversalCoefficients.evaluation_formula_type.{u,v,t}

def fieldDuality_type : Prop :=
  P202Specs.UniversalCoefficients.fieldDuality_type.{u,w}

end Geo0702.Cohomology.Spec
