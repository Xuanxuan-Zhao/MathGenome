import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Matsumoto
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.RingQuillenComparison
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.SteinbergDegreeTwo

/-! The degree-two Milnor comparison with the based plus and Q models. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits P202Specs.Topology

namespace KTheoryFoundations.Specs.HigherModelComparison

open _root_.Specs.KTheoryFoundations.Milnor (group mapDegree symbol)
open C04 FreeStabilizationSpec PlusExtensionSpec RingPlusModelSpec
open RingQuillenComparison TopologyModelSpec
open SteinbergPresentation (K₂ Steinberg toElementary elementaryMap k₂Map)
open SymbolHomomorphism (symbolMap)
open SteinbergDegreeTwoSpec GroupClassifyingSpec CoverSpec RelativeHurewiczSpec
open SimplicialHomologySpec PlusCellModelSpec
open PerfectGroupUniversalCentralExtension.Spec (commutingBarClass)
open ALG02GroupTheory.IntegralBar (homology homologyMap)

universe u

/-- The two identifications use the same plus pair and the zero component of the
product comparison for the module exact structure. -/
structure Comparison (F : Type u) [Field F] [HasFiniteBiproducts (Projectives F)] where
  projectives : ProjectiveModel F
  plusPair : PlusPair F
  extension : BasedMap plusPair.point (zeroPoint F)
  product : ProductComparison projectives plusPair extension
  plusToKernel : plusK plusPair 1 ≃* K₂ F
  milnorToPlus : group F 2 ≃+ Additive (plusK plusPair 1)
  kernel_formula : ∀ x : group F 2,
    plusToKernel (milnorToPlus x).toMul = (symbolMap F x).toMul
  delooping : HigherPi 2 (KSpace projectives.exact) (KBasepoint projectives.exact) ≃*
    KGroup projectives.exact 2
  delooping_formula : ∀ (p : CubeMap 2 (KBasepoint projectives.exact))
      (q : CubeMap 3 (zeroVertex projectives.exact)),
    (∀ t : UnitCube 3, q t = p (Fin.init t) (t (Fin.last 2))) →
    delooping (cubeClass p) = Quotient.mk _ q

variable {F : Type u} [Field F] [HasFiniteBiproducts (Projectives F)]

/-- The plus to Quillen equivalence through the based zero component. -/
def Comparison.plusToQuillen (c : Comparison F) :
    plusK c.plusPair 1 ≃* KGroup c.projectives.exact 2 :=
  (c.product.group 1).trans c.delooping

/-- The degree-two Quillen comparison, with the Milnor group written additively. -/
def Comparison.milnorToQuillen (c : Comparison F) :
    group F 2 ≃+ Additive (KGroup c.projectives.exact 2) :=
  c.milnorToPlus.trans c.plusToQuillen.toAdditive

set_option maxHeartbeats 1600000 in
/-- The plus-to-kernel equivalences use the SC05 factorization through the
universal plus cover and integral bar homology, with the B12 commutator formula. -/
def UsesSteinbergComparison
    (biproducts : ∀ (F : Type u) [Field F], HasFiniteBiproducts (Projectives F))
    (c : ∀ (F : Type u) [Field F], @Comparison F _ (biproducts F)) : Prop :=
  ∃ o : SphereOrientation.{u},
  ∃ b : ∀ G : GrpCat.{u}, H₂.obj (realization.obj (groupNerve G)) ≅
      integralRestriction.obj (homology G 2),
  ∃ k : ∀ (F : Type u) [Field F], K₂ F ≃* Multiplicative (elementaryGroupHomology F),
    (∀ {G H : GrpCat.{u}} (f : G ⟶ H),
      H₂.map (realization.map (groupNerveMap f)) ≫ (b H).hom =
        (b G).hom ≫ integralRestriction.map (homologyMap f.hom 2)) ∧
    (∀ (F : Type u) [Field F] {g h : P F} (comm : g * h = h * g)
        (a d : Steinberg F), toElementary a = g → toElementary d = h →
      ((k F).symm (Multiplicative.ofAdd (commutingBarClass comm)) : Steinberg F) =
        a * d * a⁻¹ * d⁻¹) ∧
    (∀ {F G : Type u} [Field F] [Field G] (f : F →+* G) (a : K₂ F),
      k G (k₂Map f a) =
        Multiplicative.ofAdd (homologyMap (elementaryMap f) 2 (k F a).toAdd)) ∧
    ∀ (F : Type u) [Field F],
      let X := (c F).plusPair
      letI := X.normal
      let p := X.universalPlus.projection.map
      ∃ j : BasedMap (bgPoint (P F)) X.universalPlus.point,
      ∃ hurewicz : PiSucc 1 X.universalPlus.point ≃*
          Multiplicative (H₂.obj X.universalPlus.space),
      ∃ e : plusK X 1 ≃* Multiplicative (elementaryGroupHomology F),
        (∃ q : QuotientModel (P F) ≃ₜ CoverPullback X.incl p,
          q (translationPoint (QuotientGroup.mk' (P F))) =
            pullbackPoint X.basedIncl X.universalPlus.projection ∧
          (∀ z, pullbackProjection X.incl p (q z) = translationMap (QuotientGroup.mk' (P F)) z) ∧
          j.map = (pullbackLift X.incl p).comp
            ((⟨q, q.continuous⟩ : C(QuotientModel (P F), CoverPullback X.incl p)).comp
              (classifyingSpace.map (subgroupInclusion (P F)).toCatHom).hom)) ∧
        IsIso (H₂.map (TopCat.ofHom (pullbackLift X.incl p))) ∧
        ∃ hj : IsIso (H₂.map (TopCat.ofHom j.map)),
        letI := hj
        (∀ g : ↥(GenLoop (Fin 2) X.universalPlus.space X.universalPlus.point),
          hurewicz (Quotient.mk _ g) =
            Multiplicative.ofAdd (H₂.map (sphereRepresentative g) (o 1))) ∧
        (∀ a : PiSucc 1 X.universalPlus.point,
          (b (GrpCat.of (P F))).hom
            (H₂.map (realization.map (forgetGroupLiftNerve (GrpCat.of (P F))))
              ((asIso (H₂.map (TopCat.ofHom j.map))).inv (hurewicz a).toAdd)) =
            (e (higherInduced 1 X.universalPlus.projection (MulOpposite.op a))).toAdd) ∧
        (c F).plusToKernel.trans (k F) = e

/-- The natural comparisons identify a Milnor symbol with the images of the
specified stable commutator in the two based models. -/
def higherModelComparison : Prop :=
  ∃ (biproducts : ∀ (F : Type u) [Field F], HasFiniteBiproducts (Projectives F))
    (c : ∀ (F : Type u) [Field F], @Comparison F _ (biproducts F)),
    UsesSteinbergComparison biproducts c ∧
    (∀ (F : Type u) [Field F] (a b : Fˣ),
      letI := biproducts F
      (RootLifts.symbol a b : Steinberg F) = RootLifts.symbolWord a b ∧
      ((c F).milnorToPlus (symbol F ![a, b])).toMul =
        (c F).plusToKernel.symm (RootLifts.symbol a b) ∧
      ((c F).milnorToQuillen (symbol F ![a, b])).toMul =
        (c F).plusToQuillen ((c F).plusToKernel.symm (RootLifts.symbol a b))) ∧
    (∀ (F : Type u) [Field F] (k : discreteKZero F),
      Subsingleton (HigherPi 2 (discreteKZero F) k)) ∧
    ∀ {F G : Type u} [Field F] [Field G] (f : F →+* G),
      letI := biproducts F
      letI := biproducts G
      ∃ (p : BasedMap (c F).plusPair.point (c G).plusPair.point)
        (a : ScalarExtension F f)
        (h : C01.isExactFunctorValue (c F).projectives.exact (c G).projectives.exact a.projectives)
        (q : ExactMaps h),
        p.map.comp (c F).plusPair.incl = (c G).plusPair.incl.comp (classifyingRingMap f) ∧
        ∀ x : group F 2,
          higherInduced 1 p (((c F).milnorToPlus x).toMul) =
            ((c G).milnorToPlus (mapDegree f 2 x)).toMul ∧
          q.group 2 (((c F).milnorToQuillen x).toMul) =
            ((c G).milnorToQuillen (mapDegree f 2 x)).toMul

end KTheoryFoundations.Specs.HigherModelComparison
