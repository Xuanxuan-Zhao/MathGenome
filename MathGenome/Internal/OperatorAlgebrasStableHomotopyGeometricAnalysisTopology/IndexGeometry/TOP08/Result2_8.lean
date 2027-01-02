import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Hurewicz
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HConnectedHomology
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08
open P202.Cellular P202Specs.Topology P202.Topology Function
open JointTopology JointTopology.Homotopy HPi.Spec HRel.Spec HDiskClass.Spec
open P202Specs.RelativeFundamentalClass CategoryTheory HomologicalComplex
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LiftedTest
open private moveBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws
open private connected from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HConnectedHomology
open private relIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

abbrev inc (A : Set X) : C(A,X) := ⟨Subtype.val,continuous_subtype_val⟩

lemma equivWeak (f : ContinuousMap.HomotopyEquiv X Y) : weakEquivalence f.toFun :=
  HWeakLaws.ofHomotopyInverse ⟨f.invFun,f.left_inv,f.right_inv⟩

lemma compare {A : Set X} {B : Set Y} (f : ContinuousMap.HomotopyEquiv X Y)
    (g : ContinuousMap.HomotopyEquiv A B) (e : ∀ a : A, (g a).val = f a.val) :
    weakEquivalence (inc A) ↔ weakEquivalence (inc B) := by
  have eq : (inc B).comp g.toFun = f.toFun.comp (inc A) := ContinuousMap.ext e
  constructor
  · intro h
    apply HWeakLaws.cancelRight g.toFun _ (equivWeak g)
    rw [eq]
    exact (HWeakLaws.twoOfThree _ _).1 h (equivWeak f)
  · intro h
    apply (HWeakLaws.twoOfThree _ f.toFun).2.1 (equivWeak f)
    rw [← eq]
    exact (HWeakLaws.twoOfThree _ _).1 (equivWeak g) h

lemma downstairs (A : Set X) (h : LiftedTestSpec.cwPairType A) :
    HasHomotopyInverse (inc A) ↔ weakEquivalence (inc A) := by
  refine ⟨fun w => HWeakLaws.ofHomotopyInverse w,fun w => ?_⟩
  obtain ⟨D,t,c,B,f,g,e⟩ := h
  obtain ⟨s,_⟩ := CWTopology.induced B
  obtain ⟨r,l,k⟩ := C2_3.whitehead _ ((compare f g e).mpr w)
  let d : ContinuousMap.HomotopyEquiv B.carrier D := ⟨inc _,r,l,k⟩
  let F := (g.symm.trans d).trans f
  have eq : f.toFun.comp d.toFun = (inc A).comp g.toFun :=
    (ContinuousMap.ext e).symm
  have H : F.toFun.Homotopic (inc A) := by
    change ((f.toFun.comp d.toFun).comp g.invFun).Homotopic _
    rw [eq]
    exact (ContinuousMap.Homotopic.refl (inc A)).comp g.right_inv
  exact ⟨F.invFun,((ContinuousMap.Homotopic.refl _).comp H.symm).trans F.left_inv,
    (H.symm.comp (.refl _)).trans F.right_inv⟩

open C1_4.Spec

lemma piOne {A : Set X} (a : A) (h : Bijective (incl a).induced) :
    Bijective (higherInduced 0 (incl a)) := by
  apply ((higherPiOneEquiv a.val).bijective.of_comp_iff' _).mp
  rw [show ⇑(higherPiOneEquiv a.val) ∘ ⇑(higherInduced 0 (incl a)) =
    ⇑(incl a).induced ∘ ⇑(higherPiOneEquiv a) from
      funext (higherPiOneNaturality _ _ _ _ _)]
  exact h.comp (higherPiOneEquiv a).bijective

lemma atBase [PathConnectedSpace X] {A : Set X} [PathConnectedSpace A]
    (a : A) (h : Bijective (higherInduced 0 (incl a))) :
    weakEquivalence (inc A) ↔ ∀ r, Bijective (higherInduced (r+1) (incl a)) := by
  refine ⟨fun w r => w.2 (r+1) a,fun w => ⟨?_,?_⟩⟩
  · let : Nonempty (PathComponents A) := ⟨ZerothHomotopy.mk a⟩
    exact bijective_of_subsingleton' _
  · intro n x
    apply moveBij (inc A) n (PathConnectedSpace.somePath a x)
    cases n with
    | zero => exact h
    | succ r => exact w r

lemma small [SimplyConnectedSpace X] (x : X) : Subsingleton (positivePi 0 X x) :=
  (higherPiOneEquiv x).injective.subsingleton

lemma cover [PathConnectedSpace X] [SimplyConnectedSpace Y]
    (A : Set X) [PathConnectedSpace A] (a : A) (h : Bijective (incl a).induced)
    (p : Y → X) (hp : Covering p) :
    weakEquivalence (inc A) ↔ weakEquivalence (inc (p ⁻¹' A)) := by
  obtain ⟨hq,sc⟩ := Covering.restriction p hp A a h
  let B := p ⁻¹' A
  obtain ⟨b,hb⟩ := hq.1 a
  let q : PointedMap B A b a :=
    ⟨⟨_,(covering_to_library hq).continuous⟩,hb⟩
  let P : PointedMap Y X b.val a.val :=
    ⟨⟨p,(covering_to_library hp).continuous⟩,congrArg Subtype.val hb⟩
  have low : Bijective (higherInduced 0 (incl b)) := by
    have := small b
    have := small b.val
    exact bijective_of_subsingleton' _
  rw [atBase a (piOne a h),atBase b low]
  apply forall_congr'
  intro r
  rw [← (Covering.higher q hq r).of_comp_iff,
    ← (Covering.higher P hp r).of_comp_iff']
  have sq : (incl a).comp q = P.comp (incl b) := rfl
  rw [← MonoidHom.coe_comp, ← MonoidHom.coe_comp, ← higherInduced_comp,
    ← higherInduced_comp,sq]

abbrev zeroH (A : Set X) : Prop :=
  ∀ n : ℕ, Subsingleton ((R n).obj (boundaryPair X A))

lemma hurewicz [CompactlyGeneratedSpace X] [SimplyConnectedSpace X]
    (A : Set X) [SimplyConnectedSpace A] :
    weakEquivalence (inc A) ↔ zeroH A := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hr,_⟩ := C2_8.hurewicz.{u}
  let a : A := Classical.choice (inferInstance : Nonempty A)
  constructor
  · intro w n
    obtain ⟨c,d⟩ := (HRelWeak.vanishing A).mp w
    exact (hr n X A a PathConnectedSpace.joined small
      ⟨c,fun r _ => d r⟩).2 n (by omega)
  · intro z
    have base : relativeConnected (0+1) A := by
      apply connected A 0 a PathConnectedSpace.joined PathConnectedSpace.joined
      · intro r h x
        obtain rfl : r = 0 := by omega
        have := small x
        have := small x.val
        exact (bijective_of_subsingleton' (higherInduced 0 (incl x))).2
      · intro r h
        omega
    have step (n : ℕ) : relativeConnected (n+1) A := by
      induction n with
      | zero => exact base
      | succ n ih =>
        refine ⟨ih.1,fun r h x => ?_⟩
        by_cases le : r+1 ≤ n+1
        · exact ih.2 _ le _
        obtain rfl : r = n+1 := by omega
        have := z (n+2)
        exact (hr n X A x PathConnectedSpace.joined small ih).1.1.subsingleton
    exact (HRelWeak.vanishing A).mpr ⟨base.1,fun n => (step n).2 n le_rfl⟩

lemma compareH [CWStructure X] (A : Subcomplex X) {B : Set Y}
    (f : ContinuousMap.HomotopyEquiv X Y)
    (g : ContinuousMap.HomotopyEquiv A.carrier B)
    (e : ∀ a : A.carrier, (g a).val = f a.val) :
    zeroH A.carrier ↔ zeroH B := by
  obtain ⟨s,_⟩ := CWTopology.induced A
  have maps : Set.MapsTo f.toFun A.carrier B := fun x hx =>
    (e ⟨x,hx⟩) ▸ (g ⟨x,hx⟩).property
  let m : boundaryPair X A.carrier ⟶ boundaryPair Y B := ⟨TopCat.ofHom f.toFun,maps⟩
  have eq : m.restrict.hom = g.toFun := ContinuousMap.ext fun a => Subtype.ext (e a).symm
  have : HCG.Spec.Generated (boundaryPair X A.carrier).space := C1_6.cwGenerated X
  have : HCG.Spec.Generated (boundaryPair X A.carrier).sub := C1_6.cwGenerated A.carrier
  unfold zeroH
  apply forall_congr'
  intro n
  have iso := relIso C2_4.weakHomology m (equivWeak f) (eq.symm ▸ equivWeak g) n
  have b := ConcreteCategory.bijective_of_isIso ((R n).map m)
  exact ⟨fun h => b.2.subsingleton,fun h => b.1.subsingleton⟩

lemma allDegrees (A : Set X) : zeroH A ↔
    ∀ n : ℤ, Subsingleton (TOP05.Chains.relativeHomology ⟨TopCat.of X,A⟩ ℤ n) := by
  let P := boundaryPair X A
  let C := TOP05.Chains.integralChains P
  have bij (n : ℤ) : Bijective (homologyMap (TOP05.integralTensorIso C).hom n) :=
    ConcreteCategory.bijective_of_isIso
      (((HomologicalComplex.homologyFunctor _ _ n).mapIso (TOP05.integralTensorIso C)).hom)
  constructor
  · intro z n
    have h : Subsingleton (C.homology n) := by
      by_cases hn : n < 0
      · exact ModuleCat.isZero_iff_subsingleton.mp
          (P202.RelativeSingularChains.ordinary_negative ℤ ℤ P n hn).2
      rw [← Int.toNat_of_nonneg (le_of_not_gt hn)]
      exact z _
    exact (bij n).2.subsingleton
  · intro z n
    have : Subsingleton ((TOP05.Chains.tensorChains C ℤ).homology (n : ℤ)) := z n
    exact (bij n).1.subsingleton

end LiftedTest

open LiftedTest

theorem liftedTest : LiftedTestSpec.statement.{u} := by
  intro W _ _ M _ model a i hi E _ _ p hp
  have sc := (Covering.restriction p hp M a hi).2
  refine (downstairs M model).trans ((cover M a hi p hp).trans
    (Iff.trans ?_ (allDegrees (p ⁻¹' M))))
  obtain ⟨X,t,c,B,f,g,e⟩ := model
  let q : CoveringSpec.Pull f.toFun p → X := fun z => z.val.1
  have hq : Covering q := Covering.pullCovering f.toFun hp
  obtain ⟨s,_,_,sub⟩ := (Covering.liftedCells q hq).2
  obtain ⟨D,hD⟩ := sub B
  obtain ⟨F,G,_,eq⟩ := Covering.pullPair f hp B.carrier M g e
  have test (L : Subcomplex (CoveringSpec.Pull f.toFun p))
      (J : ContinuousMap.HomotopyEquiv L.carrier (p ⁻¹' M : Set E))
      (he : ∀ z : L.carrier, (J z).val = F z.val) :
      weakEquivalence (inc (p ⁻¹' M)) ↔ zeroH (p ⁻¹' M) := by
    have := F.simplyConnectedSpace
    have := J.simplyConnectedSpace
    have := C1_6.cwGenerated (CoveringSpec.Pull f.toFun p)
    exact (compare F J he).symm.trans ((hurewicz L.carrier).trans (compareH L F J he))
  specialize test D
  rw [hD] at test
  exact test G eq

end IndexGeometry.TOP08
