import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.RingPlusModel
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.StableSteinbergExtension
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RelativeHurewicz
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.SimplicialHomology

/-! SC05, using the based CW plus pair of C06 and the integral bar homology of B12. -/

noncomputable section

open CategoryTheory P202Specs.Topology

namespace KTheoryFoundations.SteinbergDegreeTwoSpec

open TopologyModelSpec GroupClassifyingSpec CoverSpec PlusCellModelSpec PlusExtensionSpec
open RingPlusModelSpec RelativeHurewiczSpec SimplicialHomologySpec
open Specs.SteinbergPresentation
open PerfectGroupUniversalCentralExtension.Spec (commutingBarClass)
open ALG02GroupTheory.IntegralBar (homology homologyMap)

universe u

abbrev H₂ := integralHomology.{u} 2

/-- Forget the lift of the object type in the classifying-space model. -/
def forgetGroupLift (G : Type u) [Group G] : GroupCategory G ⥤ SingleObj G where
  obj x := x.down
  map g := g

/-- Apply the forgetful functor on composable arrows. -/
def forgetGroupLiftNerve (G : GrpCat.{u}) : nerve (GroupCategory G) ⟶ groupNerve G where
  app _ := ↾fun x => (forgetGroupLift G).mapComposableArrows _ |>.obj x
  naturality _ _ _ := rfl

abbrev elementaryGroupHomology (R : Type u) [Ring R] := homology (P R) 2

set_option maxHeartbeats 1600000 in
/-- The natural group isomorphism factors through the Hurewicz map of the
universal cover, the lift of (BE(R)), and the integral bar comparison. -/
def steinbergDegreeTwo : Prop :=
  plusPairExists.{u} ∧ ringNaturality.{u} ∧
  ∃ o : SphereOrientation.{u},
  ∃ b : ∀ G : GrpCat.{u}, H₂.obj (realization.obj (groupNerve G)) ≅
      integralRestriction.obj (homology G 2),
  ∃ k : ∀ (R : Type u) [Ring R], K₂ R ≃* Multiplicative (elementaryGroupHomology R),
  ∃ j : ∀ (R : Type u) [Ring R] (X : PlusPair R),
      BasedMap (bgPoint (P R)) X.universalPlus.point,
  ∃ hurewicz : ∀ (R : Type u) [Ring R] (X : PlusPair R),
      PiSucc 1 X.universalPlus.point ≃* Multiplicative (H₂.obj X.universalPlus.space),
  ∃ e : ∀ (R : Type u) [Ring R] (X : PlusPair R),
      plusK X 1 ≃* Multiplicative (elementaryGroupHomology R),
  ∃ s : ∀ (R : Type u) [Ring R] (X : PlusPair R), plusK X 1 ≃* K₂ R,
    (∀ {G H : GrpCat.{u}} (f : G ⟶ H),
      H₂.map (realization.map (groupNerveMap f)) ≫ (b H).hom =
        (b G).hom ≫ integralRestriction.map (homologyMap f.hom 2)) ∧
    (∀ (R : Type u) [Ring R] {g h : P R} (c : g * h = h * g)
        (a d : Steinberg R), toElementary a = g → toElementary d = h →
      ((k R).symm (Multiplicative.ofAdd (commutingBarClass c)) : Steinberg R) =
        a * d * a⁻¹ * d⁻¹) ∧
    (∀ {R S : Type u} [Ring R] [Ring S] (f : R →+* S) (a : K₂ R),
      k S (k₂Map f a) =
        Multiplicative.ofAdd (homologyMap (elementaryMap f) 2 (k R a).toAdd)) ∧
    (∀ (R : Type u) [Ring R] (X : PlusPair R),
      letI := X.normal
      let p := X.universalPlus.projection.map
      (∃ q : QuotientModel (P R) ≃ₜ CoverPullback X.incl p,
        q (translationPoint (QuotientGroup.mk' (P R))) = pullbackPoint X.basedIncl X.universalPlus.projection ∧
        (∀ z, pullbackProjection X.incl p (q z) = translationMap (QuotientGroup.mk' (P R)) z) ∧
        (j R X).map = (pullbackLift X.incl p).comp
          ((⟨q, q.continuous⟩ : C(QuotientModel (P R), CoverPullback X.incl p)).comp (classifyingSpace.map (subgroupInclusion (P R)).toCatHom).hom)) ∧
      IsIso (H₂.map (TopCat.ofHom (pullbackLift X.incl p))) ∧
      ∃ hj : IsIso (H₂.map (TopCat.ofHom (j R X).map)),
      letI := hj
      (∀ g : ↥(GenLoop (Fin 2) X.universalPlus.space X.universalPlus.point),
        hurewicz R X (Quotient.mk _ g) =
          Multiplicative.ofAdd (H₂.map (sphereRepresentative g) (o 1))) ∧
      (∀ a : PiSucc 1 X.universalPlus.point,
        (b (GrpCat.of (P R))).hom
          (H₂.map (realization.map (forgetGroupLiftNerve (GrpCat.of (P R))))
            ((asIso (H₂.map (TopCat.ofHom (j R X).map))).inv (hurewicz R X a).toAdd)) =
          (e R X (higherInduced 1 X.universalPlus.projection (MulOpposite.op a))).toAdd) ∧
      (s R X).trans (k R) = e R X) ∧
    ∀ {R S : Type u} [Ring R] [Ring S] (f : R →+* S) (X : PlusPair R) (Y : PlusPair S)
      (F : BasedMap X.point Y.point),
      F.map.comp X.incl = Y.incl.comp (classifyingRingMap f) →
      ∀ a : plusK X 1,
        e S Y (higherInduced 1 F a) =
          Multiplicative.ofAdd (homologyMap (elementaryMap f) 2 (e R X a).toAdd) ∧
        s S Y (higherInduced 1 F a) = k₂Map f (s R X a)

end KTheoryFoundations.SteinbergDegreeTwoSpec
