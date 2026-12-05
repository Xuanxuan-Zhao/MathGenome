import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.AlexanderWhitney
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.RelativeCupProduct

/-! Product pairs and their projections for the relative products in Chapter 1. -/

noncomputable section

open CategoryTheory
open P202Specs.RelativeSingularChains P202Specs.RelativeCupProduct
open P202Specs.SingularChains
open P202Specs.AlexanderWhitney (productSpace productMap firstProjection secondProjection)

namespace Top03.Products.Expected

universe u w

def productSubspacesType := Pair.{w} → Pair.{w} → TwoSubspaces.{w}

/-- The ordered subspaces are (A × Y) and (X × B) in the usual product topology. -/
def productSubspaces : productSubspacesType.{w} := fun P Q =>
  { space := productSpace P.space Q.space
    left := Prod.fst ⁻¹' P.subspace
    right := Prod.snd ⁻¹' Q.subspace }

def productPairMapType :=
  ∀ {P P' Q Q' : Pair.{w}}, (P ⟶ P') → (Q ⟶ Q') →
    (productSubspaces P Q).Map (productSubspaces P' Q')

def productPairMap : productPairMapType.{w} := fun f g =>
  ⟨productMap f.map g.map, fun _ hz => f.mapsTo hz, fun _ hz => g.mapsTo hz⟩

def fstPairMapType := ∀ P Q : Pair.{w}, (productSubspaces P Q).leftPair ⟶ P
def sndPairMapType := ∀ P Q : Pair.{w}, (productSubspaces P Q).rightPair ⟶ Q

def fstPairMap : fstPairMapType.{w} := fun P Q =>
  ⟨firstProjection P.space Q.space, fun _ hz => hz⟩

def sndPairMap : sndPairMapType.{w} := fun P Q =>
  ⟨secondProjection P.space Q.space, fun _ hz => hz⟩

def productSubspacesIsOpenType : Prop :=
  ∀ (P Q : Pair.{w}), IsOpen P.subspace → IsOpen Q.subspace → (productSubspaces P Q).IsOpen

def fstPairMapNaturalType : Prop :=
  ∀ {P P' Q Q' : Pair.{w}} (f : P ⟶ P') (g : Q ⟶ Q'),
    (productPairMap f g).leftMap ≫ fstPairMap P' Q' = fstPairMap P Q ≫ f

def sndPairMapNaturalType : Prop :=
  ∀ {P P' Q Q' : Pair.{w}} (f : P ⟶ P') (g : Q ⟶ Q'),
    (productPairMap f g).rightMap ≫ sndPairMap P' Q' = sndPairMap P Q ≫ g

/-- The relation submodule for the native sum quotient, in ordinary chain coordinates. -/
def sumInclusionRangeType : Prop :=
  ∀ (R : Type u) [CommRing R] (P Q : Pair.{w}) (n : ℕ),
    ((sumInclusion R (productSubspaces P Q)).f (n : ℤ) ≫
      (ordinaryNonnegativeIso R R (productSubspaces P Q).space n).hom).hom.range =
      ((chainMap R R (productSubspaces P Q).leftPair.inclusion).f n).hom.range ⊔
        ((chainMap R R (productSubspaces P Q).rightPair.inclusion).f n).hom.range

end Top03.Products.Expected
