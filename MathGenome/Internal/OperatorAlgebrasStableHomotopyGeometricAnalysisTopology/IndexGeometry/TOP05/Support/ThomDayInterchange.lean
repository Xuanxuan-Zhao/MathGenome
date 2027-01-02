import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomSmashGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomSmashWeak
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStablePrincipal
import Mathlib.LinearAlgebra.Matrix.Permutation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomDayInterchange
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorStages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorDescent
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem reflectsOrthWeak {X Y : Sp.{0}} (i : X ⟶ Y) [IsIso (orthQ.map i)] :
    orthWeak i := by
  intro j
  let G := restriction.{0} ⋙ Sequential.stableGroupFunctor j
  have h : orthWeak.IsInvertedBy G := fun _ _ f hf => hf j
  apply (NatIso.isIso_map_iff (Localization.fac G h orthQ) i).mp
  change IsIso ((Localization.lift G h orthQ).map (orthQ.map i))
  infer_instance

variable {B : BU} (F : BottSystem B) (M : Realization B) (D : DayModel)
    (C : ∀ P : Base B, Resolution M D P)

open Enriched

def resolved (P : Base B) : Resolution M D P := by
  let X := (M.obj P).E
  refine {
    C := derived.obj X
    cof := ?_
    E := replacement.obj X
    p := projection.app X
    q := kanAdjunction.unit.app (replacement.obj X)
    hp := (factor.hp (initialArrows.obj X)).2
    hq := Quillen.unitStable _ (replaced X).1
    iso := D.compare _ ≪≫ D.e.functor.mapIso (roundTrip.app X)
    formula := ?_ }
  · let _ := D.mc
    obtain ⟨Z,⟨hz⟩,i,hi⟩ := models.1 _ (replaced X).1
    apply (isCofibrant_iff_of_isInitial i hz).mpr
    rw [cofibration_iff,D.hc]
    exact hi
  · let q := kanAdjunction.unit.app (replacement.obj X)
    have iq : IsIso (L.map q) :=
      Sequential.stableEquivalences.Q_inverts q (Quillen.unitStable _ (replaced X).1)
    have eq : L.map q ≫ (roundTrip.app X).hom = L.map (projection.app X) := by
      let a := localizedIso Sequential.stableEquivalences.{0}.Q Sequential.stableEquivalences.{0}
        (Functor.whiskerLeft replacement kanAdjunction.unit)
        (fun Y => Quillen.unitStable _ (replaced Y).1)
      let b := localizedIso Sequential.stableEquivalences.{0}.Q Sequential.stableEquivalences.{0}
        projection (fun Y => (replaced Y).2)
      change (a.app X).hom ≫ (a.app X).inv ≫ (b.app X).hom = _
      rw [Iso.hom_inv_id_assoc]
      rfl
    rw [Iso.trans_hom,Iso.inv_hom_id_assoc,Functor.mapIso_hom,← Functor.map_comp,eq]

theorem compareNatural {X Y : Sp.{0}} (i : X ⟶ Y) :
    orthQ.map i ≫ (D.compare Y).hom =
      (D.compare X).hom ≫ D.e.functor.map (L.map (restriction.map i)) := by
  have h := D.e.counitIso.inv.naturality (orthQ.map i)
  change orthQ.map i ≫ _ = _ ≫ D.e.functor.map (D.e.inverse.map (orthQ.map i)) at h
  change orthQ.map i ≫ D.e.counitIso.inv.app (orthQ.obj Y) ≫ D.e.functor.map (D.loc.hom.app Y) =
    (D.e.counitIso.inv.app (orthQ.obj X) ≫ D.e.functor.map (D.loc.hom.app X)) ≫ _
  rw [← Category.assoc,h,Category.assoc,Category.assoc,← Functor.map_comp,← Functor.map_comp]
  exact congrArg (fun k => D.e.counitIso.inv.app (orthQ.obj X) ≫ D.e.functor.map k)
    (D.loc.hom.naturality i)

theorem resolvedNatural {P Q : Base B} (u : Over P Q) :
    orthQ.map (derived.map (M.map u)) ≫ (resolved M D Q).iso.hom =
      (resolved M D P).iso.hom ≫ D.e.functor.map (M.arrow u) := by
  simp only [resolved,Iso.trans_hom,Functor.mapIso_hom,← Category.assoc,compareNatural]
  rw [Category.assoc,Category.assoc,← Functor.map_comp,← Functor.map_comp]
  exact congrArg (fun k => (D.compare _).hom ≫ D.e.functor.map k) (roundTrip.hom.naturality (M.map u))


def tensorComparison (P Q : Base B) :
    letI := D.derivedTensor
    letI := D.tensor
    Tobj M D P ⊗ Tobj M D Q ≅
      orthQ.obj ((resolved M D P).C ⊗ (resolved M D Q).C) :=
  letI := D.mc
  letI := D.tensor
  letI := D.sym
  letI := D.cm
  letI := D.derivedTensor
  letI := D.derivedSym
  letI := D.braided
  ((resolved M D P).iso.symm ⊗ᵢ (resolved M D Q).iso.symm) ≪≫
    Functor.Monoidal.μIso (CofibrantObject.ι ⋙ orthQ.{0})
      ⟨_,(resolved M D P).cof⟩ ⟨_,(resolved M D Q).cof⟩

theorem tensorNatural {P Q R S : Base B} (u : Over P Q) (v : Over R S) :
    letI := D.derivedTensor
    letI := D.tensor
    (D.e.functor.map (M.arrow u) ⊗ₘ D.e.functor.map (M.arrow v)) ≫
        (tensorComparison M D Q S).hom =
      (tensorComparison M D P R).hom ≫ orthQ.map (derived.map (M.map u) ⊗ₘ derived.map (M.map v)) := by
  let _ := D.mc
  let _ := D.tensor
  let _ := D.sym
  let _ := D.cm
  let _ := D.derivedTensor
  let _ := D.derivedSym
  let _ := D.braided
  have h {X Y : Base B} (a : Over X Y) : D.e.functor.map (M.arrow a) ≫
      (resolved M D Y).iso.inv = (resolved M D X).iso.inv ≫ orthQ.map (derived.map (M.map a)) := by
    rw [Iso.comp_inv_eq,Category.assoc,resolvedNatural,Iso.inv_hom_id_assoc]
  dsimp only [tensorComparison,Iso.trans_hom,tensorIso_hom,Iso.symm_hom]
  rw [← Category.assoc,tensorHom_comp_tensorHom,h,h,← tensorHom_comp_tensorHom,
    Category.assoc,Category.assoc]
  apply congrArg (_ ≫ ·)
  let f : (⟨_,(resolved M D P).cof⟩ : CofibrantObject Sp.{0}) ⟶
      ⟨_,(resolved M D Q).cof⟩ := ObjectProperty.homMk (derived.map (M.map u))
  let g : (⟨_,(resolved M D R).cof⟩ : CofibrantObject Sp.{0}) ⟶
      ⟨_,(resolved M D S).cof⟩ := ObjectProperty.homMk (derived.map (M.map v))
  exact Functor.LaxMonoidal.μ_natural (CofibrantObject.ι ⋙ orthQ.{0}) f g

abbrev ModelPairing :=
  letI := D.tensor
  ∀ P Q : Base B, orthQ.obj ((resolved M D P).C ⊗ (resolved M D Q).C) ≅
    orthQ.obj (resolved M D (box F P Q)).C

def descendPair (p : ModelPairing F M D) : ExtType F M D :=
  fun P Q => tensorComparison M D P Q ≪≫ p P Q ≪≫ (resolved M D (box F P Q)).iso

theorem descendNatural (p : ModelPairing F M D)
    (h : letI := D.tensor
         ∀ {P Q R S : Base B} (u : Over P Q) (v : Over R S),
          orthQ.map (derived.map (M.map u) ⊗ₘ derived.map (M.map v)) ≫ (p Q S).hom =
          (p P R).hom ≫ orthQ.map (derived.map (M.map (boxMap F u v)))) :
    Natural F M D (descendPair F M D p) := by
  let _ := D.tensor
  let _ := D.derivedTensor
  intro P Q R S u v
  dsimp only [descendPair,Iso.trans_hom]
  rw [← Category.assoc,tensorNatural,Category.assoc,← Category.assoc _ (p Q S).hom,
    h,Category.assoc,resolvedNatural,Category.assoc,Category.assoc]

theorem onModels_descendPair (p : ModelPairing F M D) (P Q : Base B) :
    onModels F M D (resolved M D) (descendPair F M D p) P Q = p P Q := by
  unfold onModels
  rw [← Iso.trans_assoc]
  change (tensorComparison M D P Q).symm ≪≫
    (tensorComparison M D P Q ≪≫ p P Q ≪≫ (resolved M D (box F P Q)).iso) ≪≫
    (resolved M D (box F P Q)).iso.symm = _
  simp

open DerivedSmash CategoryTheory.Limits

/-- Retain the associator and unitor computations of coherent convolution
when performing the monoidal localization of Result 2.1. -/
theorem closedDayModel : ∃ D : DayModel, Nonempty (letI := D.tensor; MonoidalClosed Sp.{0}) := by
  obtain ⟨mc,t₀,s₀,cl₀,cm₀,d₀,z₀,b₀,a₀,m₀,hw,hc,r₀⟩ := DerivedSmash.result.{0}
  clear r₀ b₀ a₀ m₀ d₀ z₀ cm₀ cl₀ s₀ t₀
  obtain ⟨t,s,d,z,b,a,m,ass,_,uni,adj⟩ := Convolution.coherent.{0}
  have maps : ∀ {W X Y Z : Sp.{0}} (f : W ⟶ X) (g : Y ⟶ Z),
      PushoutProductSpec.induced (d W Y) (d X Z) f g (f ⊗ₘ g) :=
    fun {_ _ _ _} f g => m _ _ _ _ f g
  let closed : MonoidalClosed Sp.{0} := ⟨fun X =>
    ⟨(adj X).choose, (adj X).choose_spec.choose.ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight X).symm⟩⟩
  have law : BoxLaw Sp.{0} := boxOfDay hw hc d maps
  have cm : (cofibrantObjects Sp.{0}).IsMonoidal := by
    refine { prop_unit := ?_, prop_tensor := fun A B h k => leftObj _ (leftTensor law A h) B k }
    change IsCofibrant (𝟙_ Sp.{0})
    rw [isCofibrant_iff,cofibration_iff,hc]
    exact PushoutProduct.sphereCofibrant _ z b a _ initialIsInitial _
  have : orthQ.{0}.IsLocalization (weakEquivalences Sp.{0}) := by rw [hw]; infer_instance
  obtain ⟨t',s',br,_⟩ := descend orthQ law
  exact ⟨⟨stableComparison,d,hw,hc,maps,
    Localization.fac _ invertRestriction orthQ,z,b,a,ass,uni⟩,⟨closed⟩⟩

theorem dayModel : Nonempty DayModel := ⟨closedDayModel.choose⟩


open JointGeometry.Spectra.Specs EnrichedSpec JointTopology.Homotopy

/-- The comparison of the two free spectra is fixed by its value on
generators, which is needed for the Day product formula. -/
def prolongFreeIso {K : Spaces.Objects.{0}} {X : Seq.{0}} {n : ℕ}
    {a : BasedMap K.val (X.obj.stage n)} (h : SeqFree X n K a) :
    Enriched.F K n ≅ prolongFunctor.obj X := by
  let j := ((kanAdjunction.unit.app X).hom.level n).comp a
  let f : Enriched.F K n ⟶ prolongFunctor.obj X := freeLift j
  have hf : IsIso f := by
    apply isIso_of_coyoneda_map_bijective
    intro Y
    let u := freeEquiv (K := K) (a := n) (X := Y)
    have eq : (fun g : prolongFunctor.obj X ⟶ Y => f ≫ g) =
        fun g => u.symm (((kanAdjunction.homEquiv X Y g).hom.level n).comp a) := by
      funext g
      apply u.injective
      rw [Equiv.apply_symm_apply]
      have v : (f.level n).comp (generator K n) = j :=
        (freeEquiv (K := K) (a := n) (X := prolongFunctor.obj X)).apply_symm_apply j
      exact congrArg (g.level n).comp v
    rw [eq]
    exact u.symm.bijective.comp ((h _).comp (kanAdjunction.homEquiv X Y).bijective)
  exact asIso f

theorem prolongFreeIso_gen {K : Spaces.Objects.{0}} {X : Seq.{0}} {n : ℕ}
    {a : BasedMap K.val (X.obj.stage n)} (h : SeqFree X n K a) (x : K.val) :
    (prolongFreeIso h).hom.level n (gen n K x) = (kanAdjunction.unit.app X).hom.level n (a x) :=
  (prolongFunctor.obj X).property.identity n ((kanAdjunction.unit.app X).hom.level n (a x))

/-- A sequential free stage with a stable map to the rank spectrum
gives the required cofibrant stage over its functorial resolution. -/
theorem resolveLift {P : Base B} {r : ℕ} {K : Spaces.Objects.{0}} {X : Seq.{0}}
    {a : BasedMap K.val (X.obj.stage (2*r))} (h : SeqFree X (2*r) K a)
    (hx : QuillenSpec.cofibrant X)
    (f : X ⟶ (M.obj P).E) (hf : Sequential.stableEquivalences f)
    : ∃ (k : Enriched.F K (2*r) ⟶ (resolved M D P).C)
        (g : BasedMap K.val ((resolved M D P).E.obj.stage (2*r))),
      (letI := D.mc; IsCofibrant (Enriched.F K (2*r))) ∧ orthWeak k ∧
      (∀ x, (resolved M D P).p.hom.level _ (g x) = f.hom.level _ (a x)) ∧
      ∀ x, (resolved M D P).q.hom.level _ (g x) = k.level _ (gen _ K x) := by
  let _ := D.mc
  let Y := (M.obj P).E
  obtain ⟨Z,⟨hz⟩,i,hi⟩ := id hx
  have lp := hi (projection.app Y) (factor.hp (initialArrows.obj Y))
  let g := hz.to (replacement.obj Y)
  have sq : CommSq g i (projection.app Y) f := ⟨hz.hom_ext _ _⟩
  let l := sq.lift
  have w : Sequential.stableEquivalences l := by
    have : Sequential.stableEquivalences.{0}.HasTwoOutOfThreeProperty :=
      StableModel.stableTwo (𝟭 Seq.{0})
    exact Sequential.stableEquivalences.of_postcomp l _ (replaced Y).2
      (by rw [show l ≫ projection.app Y = f from sq.fac_right]; exact hf)
  let e := prolongFreeIso h
  let k := e.hom ≫ prolongFunctor.map l
  have hc : IsCofibrant (prolongFunctor.obj X) := by
    obtain ⟨O,⟨ho⟩,j,hj⟩ := models.1 X hx
    rw [isCofibrant_iff_of_isInitial j ho,cofibration_iff,D.hc]
    exact hj
  refine ⟨k,(l.hom.level _).comp a,isCofibrant_of_cofibration e.inv,?_,?_,?_⟩
  · have hw := prolongWeak l hx (replaced Y).1 w
    have : IsIso (orthQ.map (prolongFunctor.map l)) := orthWeak.Q_inverts _ hw
    refine @reflectsOrthWeak _ _ k (by
      unfold k
      rw [Functor.map_comp]
      infer_instance)
  · intro x
    change (l ≫ projection.app Y).hom.level _ (a x) = _
    rw [show l ≫ projection.app Y = f from sq.fac_right]
    rfl
  · intro x
    change (kanAdjunction.unit.app (replacement.obj Y)).hom.level _ (l.hom.level _ (a x)) =
      (prolongFunctor.map l).level _ ((prolongFreeIso h).hom.level _ (gen _ K x))
    rw [prolongFreeIso_gen]
    exact congrArg (fun t : X ⟶ restriction.obj (prolongFunctor.obj (replacement.obj Y)) =>
      t.hom.level _ (a x)) (kanAdjunction.unit.naturality l)

theorem resolveFreeStage {P : Base B} {r : ℕ} {K : Spaces.Objects.{0}} {X : Seq.{0}}
    {a : BasedMap K.val (X.obj.stage (2*r))} (h : SeqFree X (2*r) K a)
    (hx : QuillenSpec.cofibrant X)
    (f : X ⟶ (M.obj P).E) (hf : Sequential.stableEquivalences f)
    (b : BasedMap K.val (level P M.A r))
    (hb : HPi.Spec.weakEquivalence b.hom)
    (eq : ∀ x, HEq (f.hom.level _ (a x)) (b x)) :
    Nonempty (FreeStage (resolved M D P) r) := by
  obtain ⟨k,g,c,w,hg,hk⟩ := resolveLift M D h hx f hf
  exact ⟨⟨K,b,hb,freeSpec K _,c,k,w,g,fun x => (heq_of_eq (hg x)).trans (eq x),hk⟩⟩

open IndexGeometry.TOP05.Convolution ThomLevels

theorem freeDayGenerator {K N : Spaces.Objects.{0}} {r s : ℕ} {Y : Sp.{0}}
    (d : Day (Enriched.F K r) (Enriched.F N s) Y) (x : K.val) (y : N.val) :
    (freeIso d).hom.level _ (d.p r s (gen r K x) (gen s N y)) =
      gen (r+s) (spaceSmash K N) (pairClass (X := K.val) (Y := N.val) x y) := by
  have e := freeBackCell d (unit (r+s)) x y
  rw [Y.property.identity] at e
  change (freeIso d).inv.level _ (gen _ (spaceSmash K N)
    (pairClass (X := K.val) (Y := N.val) x y)) = d.p _ _ _ _ at e
  refine (congrArg ((freeIso d).hom.level _) e.symm).trans ?_
  exact congrArg (fun f : Enriched.F (spaceSmash K N) (r+s) ⟶
    Enriched.F (spaceSmash K N) (r+s) => f.level (r+s) (gen (r+s) (spaceSmash K N) (pairClass
      (X := K.val) (Y := N.val) x y))) (freeIso d).inv_hom_id

theorem dayLift {K N : Spaces.Objects.{0}} {r s n : ℕ} {Y Z : Sp.{0}}
    (d : Day (Enriched.F K r) (Enriched.F N s) Y) (eq : r+s = n)
    (i : Enriched.F (spaceSmash K N) n ⟶ Z) (hi : orthWeak i) :
    ∃ k : Y ⟶ Z, orthWeak k ∧ ∀ x y,
      HEq (i.level _ (gen _ (spaceSmash K N) (pairClass (X := K.val) (Y := N.val) x y)))
        (k.level _ (d.p r s (gen r K x) (gen s N y))) := by
  subst n
  refine ⟨(freeIso d).hom ≫ i,?_,?_⟩
  · have := orthWeak.Q_inverts i hi
    refine @reflectsOrthWeak _ _ _ ?_
    rw [Functor.map_comp]
    infer_instance
  · intro x y
    exact heq_of_eq (congrArg (i.level _) (freeDayGenerator d x y).symm)

theorem invertedTensor {W X Y Z : Sp.{0}}
    (f : W ⟶ X) (g : Y ⟶ Z) (hf : orthWeak f) (hg : orthWeak g)
    (c : letI := D.mc
         IsCofibrant W ∧ IsCofibrant X ∧ IsCofibrant Y ∧ IsCofibrant Z) :
    letI := D.tensor
    IsIso (orthQ.map (f ⊗ₘ g)) := by
  let _ := D.mc
  let _ := D.tensor
  let _ := D.sym
  let _ := D.cm
  let _ := D.derivedTensor
  let _ := D.derivedSym
  let _ := D.braided
  obtain ⟨a,b,c,d⟩ := c
  let U := CofibrantObject.ι ⋙ orthQ.{0}
  let i := CofibrantObject.homMk f
  let j := CofibrantObject.homMk g
  have fi : IsIso (U.map i) := orthWeak.Q_inverts f hf
  have gj : IsIso (U.map j) := orthWeak.Q_inverts g hg
  have e := Functor.LaxMonoidal.μ_natural U i j
  change IsIso (U.map (i ⊗ₘ j))
  rw [show U.map (i ⊗ₘ j) = _ from (IsIso.eq_inv_comp _).mpr e.symm]
  infer_instance

variable {P Q : Base B} {r s : ℕ}

def stageSource (a : FreeStage (resolved M D P) r) (b : FreeStage (resolved M D Q) s) :
    letI := D.tensor
    orthQ.obj (a.obj ⊗ b.obj) ≅ orthQ.obj ((resolved M D P).C ⊗ (resolved M D Q).C) := by
  let _ := D.tensor
  have := invertedTensor D a.i b.i a.hi b.hi ⟨a.cof,(resolved M D P).cof,b.cof,(resolved M D Q).cof⟩
  exact asIso (orthQ.map (a.i ⊗ₘ b.i))

open Block

/-- The data still needed to evaluate the comparison at a particular
finite presentation. The output lift has domain the actual smash of
the two generator spaces. -/
structure StageData (R : ThomRingSpec.Ring M.A) (P Q : Base B) where
  r : ℕ
  s : ℕ
  z : C(P.X × Q.X,B.Space)
  path : ContinuousMap.Homotopy z (box F P Q).f
  family : Block.Family M P Q r s z
  pres₁ : Presented P r
  pres₂ : Presented Q s
  pres₃ : Presented (target P Q z) (r+s)
  placed : Placed R P Q r s z
  ordered : Ordered M R P Q r s z family
  a : FreeStage (resolved M D P) r
  b : FreeStage (resolved M D Q) s
  g : BasedMap (smash a.K.val b.K.val) ((resolved M D (target P Q z)).E.obj.stage (2*(r+s)))
  k : Enriched.F (spaceSmash a.K b.K) (2*(r+s)) ⟶ (resolved M D (target P Q z)).C
  stable : orthWeak k
  project : ∀ x y, HEq ((resolved M D (target P Q z)).p.hom.level _
    (g (pairClass (X := a.K.val) (Y := b.K.val) x y)))
    (family 0 0 (pairClass (X := level P M.A r) (Y := level Q M.A s) (a.a x) (b.a y)))
  generator : ∀ t, (resolved M D (target P Q z)).q.hom.level _ (g t) =
    k.level _ (gen _ (spaceSmash a.K b.K) t)

namespace StageData
variable {F M D} {R : ThomRingSpec.Ring M.A} (A : StageData F M D R P Q)

theorem dayMapExists :
    letI := D.tensor
    ∃ k : A.a.obj ⊗ A.b.obj ⟶ (resolved M D (target P Q A.z)).C, orthWeak k ∧
      ∀ x y, HEq ((resolved M D (target P Q A.z)).q.hom.level _
          (A.g (pairClass (X := A.a.K.val) (Y := A.b.K.val) x y)))
        (k.level _ ((D.d A.a.obj A.b.obj).p _ _ (gen _ A.a.K x) (gen _ A.b.K y))) := by
  let _ := D.tensor
  obtain ⟨k,w,e⟩ := dayLift (K := A.a.K) (N := A.b.K) (r := 2*A.r) (s := 2*A.s)
    (D.d A.a.obj A.b.obj) (Nat.mul_add 2 A.r A.s).symm A.k A.stable
  exact ⟨k,w,fun x y => (heq_of_eq (A.generator _)).trans (e x y)⟩

def dayMap := A.dayMapExists.choose

def beforeTransport :
    letI := D.tensor
    orthQ.obj ((resolved M D P).C ⊗ (resolved M D Q).C) ≅ D.e.functor.obj (M.T (target P Q A.z)) := by
  let _ := D.tensor
  have : IsIso (orthQ.map A.dayMap) := orthWeak.Q_inverts _ A.dayMapExists.choose_spec.1
  exact (stageSource M D A.a A.b).symm ≪≫ asIso (orthQ.map A.dayMap) ≪≫
    (resolved M D (target P Q A.z)).iso

def transported (e : M.T (target P Q A.z) ≅ M.T (box F P Q)) :
    letI := D.tensor
    orthQ.obj ((resolved M D P).C ⊗ (resolved M D Q).C) ≅
      orthQ.obj (resolved M D (box F P Q)).C :=
  A.beforeTransport ≪≫ D.e.functor.mapIso e ≪≫ (resolved M D (box F P Q)).iso.symm

theorem geometric (p : ModelPairing F M D)
    (e : M.T (target P Q A.z) ≅ M.T (box F P Q))
    (h : e.hom ≫ M.arrow (lastFace A.path) = M.arrow (firstFace A.path))
    (hp : p P Q = A.transported e) :
    Geometric F M D (resolved M D) (descendPair F M D p) R P Q := by
  let _ := D.tensor
  refine ⟨A.r,A.s,A.z,A.path,A.family,A.a,A.b,A.dayMap,A.pres₁,A.pres₂,A.pres₃,A.placed,
    A.ordered,A.dayMapExists.choose_spec.1,⟨A.g,fun x y =>
      ⟨A.project x y,A.dayMapExists.choose_spec.2 x y⟩⟩,?_⟩
  rw [onModels_descendPair,hp]
  change (stageSource M D A.a A.b).hom ≫ _ = _
  dsimp only [transported,beforeTransport,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,asIso_hom]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp,h]

theorem ofSequential
    (z : C(P.X × Q.X,B.Space)) (path : ContinuousMap.Homotopy z (box F P Q).f)
    (f : Block.Family M P Q r s z)
    (hp : Presented P r) (hq : Presented Q s) (hz : Presented (target P Q z) (r+s))
    (pl : Placed R P Q r s z) (ord : Ordered M R P Q r s z f)
    (a : FreeStage (resolved M D P) r) (b : FreeStage (resolved M D Q) s)
    {X : Seq.{0}} {i : BasedMap (spaceSmash a.K b.K).val (X.obj.stage (2*(r+s)))}
    (h : SeqFree X (2*(r+s)) (spaceSmash a.K b.K) i)
    (hx : QuillenSpec.cofibrant X)
    (m : X ⟶ (M.obj (target P Q z)).E) (hm : Sequential.stableEquivalences m)
    (eq : ∀ x y, HEq (m.hom.level _ (i (pairClass (X := a.K.val) (Y := b.K.val) x y)))
      (f 0 0 (pairClass (X := level P M.A r) (Y := level Q M.A s) (a.a x) (b.a y)))) :
    Nonempty (StageData F M D R P Q) := by
  obtain ⟨k,g,_,w,hg,hk⟩ := resolveLift M D (r := r+s) h hx m hm
  exact ⟨⟨r,s,z,path,f,hp,hq,hz,pl,ord,a,b,g,k,w,
    fun x y => (heq_of_eq (hg _)).trans (eq x y),hk⟩⟩

end StageData

open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs

/-- Keep the point comparison before localization. The non-basepoint
of the zero sphere goes to the zero vector in the rank zero chart. -/
def pointIso : Enriched.S Exterior.zeroSpace ≅ (M.obj (point B)).E := by
  let X := M.obj (point B)
  let e := (pointChart (frameZero B) M.A).choose
  let i : BasedMap Exterior.zeroSpace.val (level (point B) M.A 0) :=
    ⟨⟨twoPoints.trans e,(twoPoints.trans e).continuous⟩,
      (pointChart (frameZero B) M.A).choose_spec.1⟩
  have z : X.E.obj.stage 0 = level (point B) M.A 0 := (X.stages 0).1
  let j : BasedMap Exterior.zeroSpace.val (X.E.obj.stage 0) := z.symm ▸ i
  have v : ThomRealizationSpec.viaHomeo j := by
    unfold j
    generalize X.E.obj.stage 0 = V at z ⊢
    subst V
    exact ⟨twoPoints.trans e,fun _ => rfl⟩
  exact Triangles.liftIso (suspensionSpectrumExtension j)
    (Triangles.free_iso j (invertibleOfHomeo v) (pointFree B M.A X))

def strictUnit :
    letI := D.tensor
    restriction.obj (𝟙_ Sp.{0}) ≅ (M.obj (point B)).E := by
  let _ := D.tensor
  exact restriction.mapIso (freeUnit _ D.sphere D.base D.act) ≪≫
    (suspensionIso Exterior.zeroSpace).some.symm ≪≫ pointIso M

/-- The construction of derivedUnit, retaining the pre-localization map
instead of forgetting it under Nonempty. -/
def sphereUnit : UnitType M D :=
  letI := D.mc
  letI := D.tensor
  letI := D.sym
  letI := D.cm
  letI := D.derivedTensor
  letI := D.derivedSym
  letI := D.braided
  Functor.Monoidal.εIso (CofibrantObject.ι ⋙ orthQ.{0}) ≪≫
    D.compare _ ≪≫ D.e.functor.mapIso (L.mapIso (strictUnit M D))

theorem sphereUnit_formula : UnitFormula M D (sphereUnit M D) := ⟨strictUnit M D,rfl⟩


section Tail
open JointGeometry.StableModels
open JointGeometry.StableModels.SuspensionGeometry.Specs
open private backwardForwardMap from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

theorem freeAfterShift {K : Spaces.Objects.{0}} {X : Seq.{0}} {n : ℕ}
    {a : BasedMap K.val (X.obj.stage n)} (h : SeqFree X n K a) :
    SeqFree (backwardShiftFunctor.obj X) (n+1) K a := by
  intro Y
  let drop := fun f : backwardShiftFunctor.obj X ⟶ Y => forwardShiftFunctor.map f
  have bij : Function.Bijective drop := by
    constructor
    · intro f g e
      apply ObjectProperty.hom_ext _
      apply SpectrumMap.ext
      intro m t
      cases m with
      | zero =>
        have ht : t = ((backwardShiftFunctor.obj X).obj.stage 0).point :=
          Subsingleton.elim (α := PUnit) _ _
        rw [ht,BasedMap.point_eq,BasedMap.point_eq]
      | succ m => exact congrArg (fun u => (show X ⟶ forwardShiftFunctor.obj Y from u).hom.level m t) e
    · intro f
      exact ⟨backwardShiftFunctor.map f ≫ backwardForwardMap Y,
        ObjectProperty.hom_ext _ (SpectrumMap.ext fun _ _ => rfl)⟩
  exact (h (forwardShiftFunctor.obj Y)).comp bij

theorem freeTailComp {K N : Spaces.Objects.{0}} (p : BasedMap K.val N.val)
    (f₀ : Enriched.S K ⟶ Enriched.S N) (hf : Sequential.stableEquivalences f₀)
    (he : f₀.hom.level 0 = p) (n : ℕ) (Y : Seq.{0})
    (a : BasedMap N.val (Y.obj.stage n)) (ha : Triangles.invertible a)
    (h : ∀ m, n ≤ m → Triangles.invertible (Y.obj.structureMap m)) :
    ∃ (X : Seq.{0}) (i : BasedMap K.val (X.obj.stage n)) (f : X ⟶ Y),
      SeqFree X n K i ∧ Sequential.stableEquivalences f ∧ (f.hom.level n).comp i = a.comp p := by
  induction n generalizing Y with
  | zero =>
    let e := Triangles.liftIso (A := Enriched.S N) (B := Y) (suspensionSpectrumExtension a)
      (Triangles.free_iso a ha (fun m => h m (Nat.zero_le m)))
    refine ⟨_,_,f₀ ≫ e.hom,seqZero K,?_,?_⟩
    · apply stableOfIso
      have : IsIso (L.map f₀) := Sequential.stableEquivalences.Q_inverts _ hf
      rw [Functor.map_comp]
      infer_instance
    · exact congrArg a.comp he
  | succ n ih =>
    obtain ⟨X,i,f,hx,w,e⟩ := ih (forwardShiftFunctor.obj Y) a ha
      (fun m hm => h (m+1) (Nat.succ_le_succ hm))
    refine ⟨_,_,backwardShiftFunctor.map f ≫ backwardForwardMap Y,freeAfterShift hx,?_,?_⟩
    · apply (forwardShift_stableEquivalence_iff _).mp
      have eq : forwardShiftFunctor.map (backwardShiftFunctor.map f ≫ backwardForwardMap Y) = f :=
        ObjectProperty.hom_ext _ (SpectrumMap.ext fun _ _ => rfl)
      rw [eq]
      exact w
    · exact e

/-- When the structure maps are already invertible on a tail, the
free sequential model on the first space of that tail maps stably
equivalently to the full spectrum. -/
theorem freeTail (n : ℕ) (Y : Seq.{0}) (K : Spaces.Objects.{0})
    (a : BasedMap K.val (Y.obj.stage n)) (ha : Triangles.invertible a)
    (h : ∀ m, n ≤ m → Triangles.invertible (Y.obj.structureMap m)) :
    ∃ (X : Seq.{0}) (i : BasedMap K.val (X.obj.stage n)) (f : X ⟶ Y),
      SeqFree X n K i ∧ Sequential.stableEquivalences f ∧ (f.hom.level n).comp i = a := by
  exact freeTailComp (K := K) (N := K) (BasedMap.id _) (𝟙 _) (stableOfIso _ (L.map_isIso _))
    rfl n Y a ha h

theorem presentedTail (hp : Presented P r) (n : ℕ) (hn : 2*r ≤ n) :
    Triangles.invertible ((M.obj P).E.obj.structureMap n) := by
  apply invertibleOfHomeo
  let X := M.obj P
  obtain ⟨m,he⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2,by omega⟩
  rcases he with rfl|rfl
  · exact homeoCongr (congrArg suspension (X.stages m).1) (X.stages m).2.1
      (X.stages m).2.2.1 ⟨Homeomorph.refl _,fun _ => rfl⟩
  · have eq : 2*m+1+1 = 2*(m+1) := by omega
    exact homeoCongr (congrArg suspension (X.stages m).2.1)
      ((congrArg X.E.obj.stage eq).trans (X.stages _).1)
      (X.stages m).2.2.2 (stepHomeo X (hp.later (by omega)))


theorem freeCofibrant {X : Seq.{0}} {K : Spaces.Objects.{0}} {n}
    {a : BasedMap K.val (X.obj.stage n)} (h : SeqFree X n K a) (c : liftsTrivial K) :
    QuillenSpec.cofibrant X := by
  let _ : HasColimitsOfSize.{0,0} Seq.{0} := LevelModel.seqColimits
  refine ⟨_,⟨initialIsInitial⟩,initial.to X,?_⟩
  intro A B p hp
  refine ⟨fun {f g} _ => ?_⟩
  obtain ⟨l,hl⟩ := c ⟨_,A.property n⟩ ⟨_,B.property n⟩ (p.hom.level n)
    (hp.1 n) (hp.2 n) ((g.hom.level n).comp a)
  obtain ⟨k,hk⟩ := (h A).surjective l
  refine ⟨⟨⟨k,initialIsInitial.hom_ext _ _,(h B).injective ?_⟩⟩⟩
  exact (congrArg (p.hom.level n).comp hk).trans hl

abbrev rankSpace (P : Base B) (r : ℕ) : Spaces.Objects.{0} :=
  ⟨level P M.A r,levelCG P M.A r⟩

theorem rankFree (hp : Presented P r) {K : Spaces.Objects.{0}}
    (a : BasedMap K.val (level P M.A r)) (ha : ThomRealizationSpec.viaHomeo a) :
    ∃ (X : Seq.{0}) (i : BasedMap K.val (X.obj.stage (2*r))) (f : X ⟶ (M.obj P).E),
      SeqFree X (2*r) K i ∧ Sequential.stableEquivalences f ∧
      ∀ x, HEq (f.hom.level _ (i x)) (a x) := by
  have aux {V W : BasedSpace.{0}} (e : V = W) (b : BasedMap K.val W)
      (hb : ThomRealizationSpec.viaHomeo b) :
      ∃ j : BasedMap K.val V, Triangles.invertible j ∧ ∀ x, HEq (j x) (b x) := by
    subst W
    exact ⟨b,invertibleOfHomeo hb,fun _ => HEq.rfl⟩
  obtain ⟨j,hj,he⟩ := aux ((M.obj P).stages r).1 a ha
  obtain ⟨X,i,f,h,w,e⟩ := freeTail (2*r) _ K j hj (presentedTail M hp)
  exact ⟨X,i,f,h,w,fun x => (heq_of_eq (congrArg (fun m : BasedMap K.val _ => m x) e)).trans (he x)⟩

theorem rankStage (hp : Presented P r) (c : liftsTrivial (rankSpace M P r)) :
    ∃ a : FreeStage (resolved M D P) r, a.K = rankSpace M P r ∧
      HEq a.a (BasedMap.id (level P M.A r)) := by
  obtain ⟨X,i,f,h,w,e⟩ := rankFree M hp (K := rankSpace M P r) (BasedMap.id _)
    ⟨Homeomorph.refl _,fun _ => rfl⟩
  obtain ⟨k,g,cof,hw,hg,hk⟩ := resolveLift M D (r := r) h (freeCofibrant h c) f w
  exact ⟨⟨rankSpace M P r,BasedMap.id _,
    P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl _),freeSpec _ _,cof,k,hw,g,
    fun x => (heq_of_eq (hg x)).trans (e x),hk⟩,rfl,HEq.rfl⟩


private theorem pairedGenerators {K N U V : Spaces.Objects.{0}} {W : BasedSpace.{0}}
    (a : BasedMap K.val U.val) (b : BasedMap N.val V.val)
    (e : K = U) (g : N = V) (ha : HEq a (BasedMap.id U.val)) (hb : HEq b (BasedMap.id V.val))
    (c : liftsTrivial (spaceSmash U V)) (m : BasedMap (smash U.val V.val) W)
    (hm : ThomRealizationSpec.viaHomeo m) :
    liftsTrivial (spaceSmash K N) ∧
    ∃ p : BasedMap (spaceSmash K N).val W, ThomRealizationSpec.viaHomeo p ∧
      ∀ x y, p (pairClass (X := K.val) (Y := N.val) x y) =
        m (pairClass (X := U.val) (Y := V.val) (a x) (b y)) := by
  subst K N
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  exact ⟨c,m,hm,fun _ _ => rfl⟩

/-- Direct finite comparison when the three based generator spaces have
the lifting property. This lemma does not assert such a property for
general Hausdorff pullbacks. -/
theorem stageOfCofibrant {R : ThomRingSpec.Ring M.A} (h : ComparisonAt M F R P Q r s)
    (cp : liftsTrivial (rankSpace M P r)) (cq : liftsTrivial (rankSpace M Q s))
    (c : liftsTrivial (spaceSmash (rankSpace M P r) (rankSpace M Q s))) :
    Nonempty (StageData F M D R P Q) := by
  obtain ⟨z,path,f,_,hp,hq,hz,pl,ord,_⟩ := h
  obtain ⟨a,ea,ha⟩ := rankStage M D hp cp
  obtain ⟨b,eb,hb⟩ := rankStage M D hq cq
  obtain ⟨cg,p,v,eq⟩ := pairedGenerators (K := a.K) (N := b.K)
    a.a b.a ea eb ha hb c (f 0 0) (ord.1 0 0)
  obtain ⟨X,i,m,hi,w,hm⟩ := rankFree M hz (K := spaceSmash a.K b.K) p v
  exact StageData.ofSequential z path f hp hq hz pl ord a b hi (freeCofibrant hi cg) m w
    (fun x y => (hm _).trans (heq_of_eq (eq x y)))

end Tail

theorem stabilizedStages (w : M.Invariance) :
    ∃ R : ThomRingSpec.Ring M.A, ThomRingSpec.comparison R ∧ ThomRingSpec.swapHomotopy R ∧
      ∀ P Q : Base B, (CompactSpace P.X ∨ ∃ r, Presented P r) →
        (CompactSpace Q.X ∨ ∃ s, Presented Q s) →
        ∃ r s, ComparisonAt M F R P Q r s ∧
          (liftsTrivial (rankSpace M P r) → liftsTrivial (rankSpace M Q s) →
            liftsTrivial (spaceSmash (rankSpace M P r) (rankSpace M Q s)) →
            Nonempty (StageData F M D R P Q)) := by
  obtain ⟨R,_,_,_,_,co,sw,_,_,_,h⟩ := Block.stabilized F M w
  refine ⟨R,co,sw,?_⟩
  intro P Q hp hq
  obtain ⟨r,s,hr⟩ := h P Q hp hq
  exact ⟨r,s,hr,stageOfCofibrant F M D hr⟩


/-- Naturality for a restricted placement reduces to the square before
the classifying homotopy. The homotopy must itself be restricted. -/
theorem restrictTransport (w : M.Invariance) {S T : Base B}
    (u : Over S P) (v : Over T Q) {z : C(P.X × Q.X,B.Space)}
    (d : ContinuousMap.Homotopy z (box F P Q).f)
    {U V : SH} (i : U ⟶ V)
    (f : V ⟶ Tobj M D (target P Q z))
    (g : U ⟶ Tobj M D (target S T (z.comp (onPair u v))))
    (h : i ≫ f = g ≫ D.e.functor.map (M.arrow (mapTarget u v z))) :
    i ≫ f ≫ D.e.functor.map (sumIso M w d).hom =
      (g ≫ D.e.functor.map (sumIso M w (restrictSum d u v)).hom) ≫
        D.e.functor.map (M.arrow (boxMap F u v)) := by
  rw [← Category.assoc,h,Category.assoc,Category.assoc,← Functor.map_comp,
    ← Functor.map_comp,sumIso_natural]

namespace Generator
open scoped OnePoint
open private jzero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
open private zeroSpace_isCGWH from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private weakId from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

private theorem noEmbedding (m : ℕ) (j : OrthogonalSpec.J (m+1) 0) : j = ∞ := by
  cases j using OnePoint.rec with
  | infty => rfl
  | coe p =>
    have inj := p.emb.injective
    have sub : Subsingleton (V (m+1)) := Function.Injective.subsingleton inj
    exact False.elim (not_subsingleton (V (m+1)) sub)

variable (K : Spaces.Objects.{0})
private def spotLevel : ℕ → BasedSpace.{0}
  | 0 => K.val
  | _+1 => JointGeometry.Spectra.Specs.zeroSpace

private def spotAct : ∀ {m n}, OrthogonalSpec.J m n → spotLevel K m → spotLevel K n
  | 0, 0, j, x => by classical exact if j = ∞ then (spotLevel K 0).point else x
  | _+1, 0, _, _ => (spotLevel K 0).point
  | _, _+1, _, _ => (spotLevel K _).point

private theorem actsUnit (x : spotLevel K 0) : spotAct K (unit 0) x = x := by
  simp [spotAct,unit]

private theorem actsZero {m n} (x : spotLevel K m) :
    spotAct K (∞ : OrthogonalSpec.J m n) x = (spotLevel K n).point := by
  cases n <;> cases m <;> simp [spotAct]

private theorem actsBase {m n} (j : OrthogonalSpec.J m n) :
    spotAct K j (spotLevel K m).point = (spotLevel K n).point := by
  cases n <;> cases m <;> simp [spotAct]

/-- Right adjoint to evaluation at zero. There are no finite arrows
from a positive degree to zero in the orthogonal indexing category. -/
def spot : Sp.{0} :=
  ⟨⟨spotLevel K,spotAct K⟩,{
    convenient := by
      rintro (_|n)
      · exact K.property
      · exact zeroSpace_isCGWH
    continuous := by
      rintro (_|m) (_|n)
      · let : Finite (OrthogonalSpec.J 0 0) := Set.finite_univ_iff.mp (by
          apply (Set.finite_singleton (unit 0) |>.insert ∞).subset
          exact fun j _ => jzero j)
        let : DiscreteTopology (OrthogonalSpec.J 0 0) := inferInstance
        apply continuous_iff_continuousAt.mpr
        intro p
        have h : Continuous (fun q : OrthogonalSpec.J 0 0 × spotLevel K 0 => spotAct K p.1 q.2) := by
          rcases jzero p.1 with e|e
          · simp only [e,actsZero]; exact continuous_const
          · simp only [e,actsUnit]; exact continuous_snd
        apply h.continuousAt.congr
        filter_upwards [continuous_fst.continuousAt (isOpen_discrete {p.1} |>.mem_nhds
          (show p.1 ∈ ({p.1} : Set (OrthogonalSpec.J 0 0)) from rfl))] with q hq
        change q.1 = p.1 at hq
        exact congrArg (fun j => spotAct K j q.2) hq.symm
      all_goals exact continuous_const
    infinity := fun _ _ x => actsZero K x
    based := fun j => actsBase K j
    identity := by
      rintro (_|n) x
      · exact actsUnit K x
      · exact Subsingleton.elim (α := PUnit) _ _
    composition := by
      intro l m n j i x
      change spotAct K (compose j i) x = spotAct K j (spotAct K i x)
      cases n with
      | succ n => exact Subsingleton.elim (α := PUnit) _ _
      | zero =>
        cases m with
        | succ m => rw [noEmbedding m j,infty_compose,actsZero,actsZero]
        | zero =>
          rcases jzero j with rfl|rfl
          · rw [infty_compose,actsZero,actsZero]
          · rw [unit_compose,actsUnit] }⟩

variable {K} {N : Spaces.Objects.{0}} {X : Sp.{0}}

def toSpot (b : BasedMap (X.val.level 0) K.val) : X ⟶ spot K where
  level
    | 0 => b
    | _+1 => BasedMap.const _ _
  natural := by
    intro m n j t
    cases n with
    | succ n => exact Subsingleton.elim (α := PUnit) _ _
    | zero =>
      change b (X.val.act j t) = spotAct K j _
      cases m with
      | succ m => erw [noEmbedding m j,X.property.infinity,actsZero]; exact b.point_eq
      | zero =>
        rcases jzero j with rfl|rfl
        · erw [X.property.infinity,actsZero]; exact b.point_eq
        · erw [X.property.identity,actsUnit]; rfl

def spotMap (p : BasedMap K.val N.val) : spot K ⟶ spot N := toSpot (X := spot K) p

theorem spotTrivial (p : BasedMap K.val N.val) (hp : LevelSpec.serre p.hom)
    (hw : HPi.Spec.weakEquivalence p.hom) :
    (LevelSpec.fib LevelSpec.orth ⊓ LevelSpec.weak LevelSpec.orth) (spotMap p) := by
  constructor
  · rintro (_|n)
    · exact hp
    · intro d a b _
      exact ⟨b,rfl,rfl⟩
  · rintro (_|n)
    · exact hw
    · have e : LevelSpec.orth.map (spotMap p) (n+1) =
          BasedMap.id JointGeometry.Spectra.Specs.zeroSpace.{0} :=
        BasedMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _
      change HPi.Spec.weakEquivalence (LevelSpec.orth.map (spotMap p) (n+1)).hom
      rw [e]
      exact weakId _

def atZero (X : Sp.{0}) : Spaces.Objects.{0} := ⟨_,X.property.convenient 0⟩

theorem liftZero {O : Sp.{0}} (z : IsInitial O) (i : O ⟶ X)
    (hi : LevelSpec.cof LevelSpec.orth i) : liftsTrivial (atZero X) := by
  intro A B p hp hw b
  let f := z.to (spot A)
  let g := toSpot (X := X) b
  have := hi (spotMap p) (spotTrivial p hp hw)
  have sq : CommSq f i (spotMap p) g := ⟨z.hom_ext _ _⟩
  exact ⟨sq.lift.level 0,congrArg (fun h : X ⟶ spot B => h.level 0) sq.fac_right⟩

theorem freeLiftProperty {O : Sp.{0}} (z : IsInitial O) (i : O ⟶ Enriched.F K 0)
    (hi : LevelSpec.cof LevelSpec.orth i) : liftsTrivial K := by
  intro A B p hp hw b
  let g : Enriched.F K 0 ⟶ spot B := freeLift (X := spot B) b
  have := hi (spotMap p) (spotTrivial p hp hw)
  have sq : CommSq (z.to (spot A)) i (spotMap p) g := ⟨z.hom_ext _ _⟩
  refine ⟨(sq.lift.level 0).comp (generator K 0),?_⟩
  apply BasedMap.ext
  intro x
  exact (congrArg (fun h : Enriched.F K 0 ⟶ spot B =>
    h.level 0 (generator K 0 x)) sq.fac_right).trans ((spot B).property.identity 0 (b x))

theorem freeCof {O : Sp.{0}} (z : IsInitial O) (n : ℕ) (i : O ⟶ Enriched.F K n)
    (h : liftsTrivial K) : LevelSpec.cof LevelSpec.orth i := by
  intro A B p hp
  refine ⟨fun {f g} _ => ?_⟩
  obtain ⟨l,e⟩ := h ⟨_,A.property.convenient n⟩ ⟨_,B.property.convenient n⟩
    (p.level n) (hp.1 n) (hp.2 n) ((g.level n).comp (generator K n))
  refine ⟨⟨⟨freeLift (X := A) l,z.hom_ext _ _,?_⟩⟩⟩
  apply (freeEquiv (a := n) (K := K) (X := B)).injective
  exact (congrArg (p.level n).comp ((freeEquiv (a := n) (K := K) (X := A)).apply_symm_apply l)).trans e


open LevelSpec
local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits

def factorData :
    MorphismProperty.FunctorialFactorizationData (cof orth.{0}) (fib orth ⊓ weak orth) := by
  apply Nonempty.some
  obtain ⟨_,_,h,_⟩ := LevelModel.both.{0}.2.2.2.2.1
  exact ⟨h.2.1.nonempty_functorialFactorizationData.some.ofLE (LevelModel.cellsLift h) le_rfl⟩

private def source (K : Spaces.Objects.{0}) := Arrow.mk (initial.to (spot K))
private def arrow (p : BasedMap K.val N.val) : source K ⟶ source N :=
  Arrow.homMk (𝟙 _) (spotMap p) (initialIsInitial.hom_ext _ _)

/-- Functorial based approximations, extracted from the level model at zero. -/
def approx (K : Spaces.Objects.{0}) := atZero (factorData.Z.obj (source K))

def project (K : Spaces.Objects.{0}) : BasedMap (approx K).val K.val :=
  (factorData.p.app (source K)).level 0

def map (p : BasedMap K.val N.val) : BasedMap (approx K).val (approx N).val :=
  (factorData.Z.map (arrow (K := K) (N := N) p)).level 0

theorem cofibrant (K : Spaces.Objects.{0}) : liftsTrivial (approx K) :=
  liftZero initialIsInitial (factorData.i.app (source K)) (factorData.hi _)

theorem fibration (K : Spaces.Objects.{0}) : serre (project K).hom :=
  (factorData.hp (source K)).1 0

theorem equivalence (K : Spaces.Objects.{0}) : HPi.Spec.weakEquivalence (project K).hom :=
  (factorData.hp (source K)).2 0

theorem natural (p : BasedMap K.val N.val) :
    (project N).comp (map (K := K) (N := N) p) = p.comp (project K) :=
  congrArg (fun f : factorData.Z.obj (source K) ⟶ spot N => f.level 0)
    (factorData.p.naturality (arrow (K := K) (N := N) p))

theorem map_id (K : Spaces.Objects.{0}) :
    map (K := K) (N := K) (BasedMap.id _) = BasedMap.id _ := by
  have h : arrow (K := K) (N := K) (BasedMap.id _) = 𝟙 (source K) := by
    apply Arrow.hom_ext
    · rfl
    · apply Map.ext
      funext n
      cases n with
      | zero => rfl
      | succ n => exact BasedMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _
  unfold map
  rw [h,CategoryTheory.Functor.map_id]
  rfl

theorem map_comp {L : Spaces.Objects.{0}} (p : BasedMap K.val N.val) (q : BasedMap N.val L.val) :
    map (K := K) (N := L) (q.comp p) =
      (map (K := N) (N := L) q).comp (map (K := K) (N := N) p) := by
  have h : arrow (K := K) (N := L) (q.comp p) =
      arrow (K := K) (N := N) p ≫ arrow (K := N) (N := L) q := by
    apply Arrow.hom_ext
    · exact initialIsInitial.hom_ext _ _
    · apply Map.ext
      funext n
      cases n with
      | zero => rfl
      | succ n => exact BasedMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _
  unfold map
  rw [h,CategoryTheory.Functor.map_comp]
  rfl

end Generator

namespace Generator
open OrthogonalComparison

/-- Cofibrancy of the smash of two generator spaces follows from the
pushout product for orthogonal spectra and the free Day formula at zero. -/
theorem smashCofibrant {K N : Spaces.Objects.{0}} (a : liftsTrivial K) (b : liftsTrivial N) :
    liftsTrivial (spaceSmash K N) := by
  obtain ⟨mc,t,s,_,cm,d,_,_,_,_,_,hc,_⟩ := DerivedSmash.result.{0}
  have hf (U : Spaces.Objects.{0}) (u : liftsTrivial U) : IsCofibrant (Enriched.F U 0) := by
    rw [isCofibrant_iff,cofibration_iff,hc]
    exact freeCof initialIsInitial 0 _ u
  have h : IsCofibrant (Enriched.F K 0 ⊗ Enriched.F N 0) := cm.prop_tensor _ _ (hf K a) (hf N b)
  have hm : IsCofibrant (Enriched.F (spaceSmash K N) 0) :=
    isCofibrant_of_cofibration (freeIso (d (Enriched.F K 0) (Enriched.F N 0))).hom
  rw [isCofibrant_iff,cofibration_iff,hc] at hm
  exact freeLiftProperty initialIsInitial _ hm

theorem sameLift {X Y : OrthogonalSpec.Seq.{0}} (c : QuillenSpec.cofibrant X)
    (i j : X ⟶ OrthogonalComparison.replacement.obj Y)
    (h : i ≫ projection.app Y = j ≫ projection.app Y) :
    orthQ.map (prolongFunctor.map i) = orthQ.map (prolongFunctor.map j) := by
  have : IsIso (Sequential.localizeSpectrum.map (projection.app Y)) := Sequential.stableEquivalences.Q_inverts _ (replaced Y).2
  have eq : Sequential.localizeSpectrum.map i = Sequential.localizeSpectrum.map j := by
    apply (cancel_mono (Sequential.localizeSpectrum.map (projection.app Y))).mp
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,h]
  have := comparisonIso c
  apply (cancel_epi (toProlongation.app X)).mp
  change _ ≫ (prolongFunctor ⋙ orthQ).map i = _ ≫ (prolongFunctor ⋙ orthQ).map j
  rw [← toProlongation.naturality,← toProlongation.naturality,
    CategoryTheory.Functor.comp_map,CategoryTheory.Functor.comp_map,eq]

variable {K N : Spaces.Objects.{0}} {n : ℕ} {Y : OrthogonalSpec.Seq.{0}}

def freeMapAt (n : ℕ) (u : BasedMap K.val N.val) : Enriched.F K n ⟶ Enriched.F N n :=
  (freeFunctor n).map (X := K) (Y := N) u

theorem liftUnique (c : liftsTrivial K)
    (i j : Enriched.F K n ⟶ derived.obj Y)
    (u v : BasedMap K.val ((OrthogonalComparison.replacement.obj Y).obj.stage n))
    (hu : ∀ x, (kanAdjunction.unit.app _).hom.level n (u x) = i.level n (gen n K x))
    (hv : ∀ x, (kanAdjunction.unit.app _).hom.level n (v x) = j.level n (gen n K x))
    (h : ∀ x, (projection.app Y).hom.level _ (u x) = (projection.app Y).hom.level _ (v x)) :
    orthQ.map i = orthQ.map j := by
  obtain ⟨X,a,hx⟩ := seqExists n K
  let Z := OrthogonalComparison.replacement.obj Y
  obtain ⟨l,hl⟩ := (hx Z).surjective u
  obtain ⟨m,hm⟩ := (hx Z).surjective v
  have eq : l ≫ projection.app Y = m ≫ projection.app Y := by
    apply (hx Y).injective
    change ((projection.app Y).hom.level n).comp ((l.hom.level n).comp a) =
      ((projection.app Y).hom.level n).comp ((m.hom.level n).comp a)
    dsimp only at hl hm
    rw [hl,hm]
    exact BasedMap.ext h
  have fac (f : Enriched.F K n ⟶ derived.obj Y) (t : X ⟶ Z)
      (ht : ∀ x, (kanAdjunction.unit.app Z).hom.level n (t.hom.level n (a x)) =
        f.level n (gen n K x)) : f = (prolongFreeIso hx).hom ≫ prolongFunctor.map t := by
    apply (freeEquiv (a := n) (K := K) (X := derived.obj Y)).injective
    apply BasedMap.ext
    intro x
    change f.level n (gen n K x) =
      (prolongFunctor.map t).level n ((prolongFreeIso hx).hom.level n (gen n K x))
    rw [prolongFreeIso_gen,← ht]
    exact congrArg (fun b : X ⟶ restriction.obj (prolongFunctor.obj Z) => b.hom.level n (a x))
      (kanAdjunction.unit.naturality t)
  subst u v
  rw [fac i l hu,fac j m hv,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
    sameLift (freeCofibrant hx c) l m eq]


theorem liftNatural {Z : OrthogonalSpec.Seq.{0}} (c : liftsTrivial K)
    (i : Enriched.F K n ⟶ derived.obj Y) (j : Enriched.F N n ⟶ derived.obj Z)
    (u : BasedMap K.val ((OrthogonalComparison.replacement.obj Y).obj.stage n))
    (v : BasedMap N.val ((OrthogonalComparison.replacement.obj Z).obj.stage n))
    (hu : ∀ x, (kanAdjunction.unit.app _).hom.level n (u x) = i.level n (gen n K x))
    (hv : ∀ x, (kanAdjunction.unit.app _).hom.level n (v x) = j.level n (gen n N x))
    (p : BasedMap K.val N.val) (f : Y ⟶ Z)
    (h : ∀ x, f.hom.level n ((projection.app Y).hom.level _ (u x)) =
      (projection.app Z).hom.level _ (v (p x))) :
    orthQ.map i ≫ orthQ.map (derived.map f) =
    orthQ.map (freeMapAt (K := K) (N := N) n p) ≫ orthQ.map j := by
  rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
  let l := OrthogonalComparison.replacement.map f
  refine liftUnique c _ _ ((l.hom.level n).comp u) (v.comp p) ?_ (fun x => hv (p x)) ?_
  · intro x
    have a := congrArg (fun t : OrthogonalComparison.replacement.obj Y ⟶
      restriction.obj (derived.obj Z) => t.hom.level n (u x))
      (kanAdjunction.unit.naturality l)
    exact a.trans (congrArg ((derived.map f).level n) (hu x))
  · intro x
    have a := congrArg (fun t : OrthogonalComparison.replacement.obj Y ⟶ Z =>
      t.hom.level n (u x)) (projection.naturality f)
    exact a.trans (h x)

open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

def smashMap {X X' Y Y' : BasedSpace.{0}} (p : BasedMap X X') (q : BasedMap Y Y') :
    BasedMap (smash X Y) (smash X' Y') :=
  smashDesc (fun x y => SpaceBridge.smashPoint X' Y' (p x) (q y))
    ((smashQ X' Y').continuous.comp (kpMap p q))
    (fun _ => smashBase (.inl p.point_eq)) (fun _ => smashBase (.inr q.point_eq))

/-- Move the free generator of the product to the degree used by the
interleaved sequential spectrum. -/
def dayIn {N : Spaces.Objects.{0}} {a b n : ℕ} {X : Sp.{0}}
    (d : Day (Enriched.F K a) (Enriched.F N b) X) (e : a+b = n) :
    Enriched.F (spaceSmash K N) n ≅ X :=
  eqToIso (congrArg (Enriched.F (spaceSmash K N)) e.symm) ≪≫ (freeIso d).symm

theorem dayIn_gen {a b n : ℕ} {X : Sp.{0}}
    (d : Day (Enriched.F K a) (Enriched.F N b) X) (e : a+b = n)
    (x : K.val) (y : N.val) :
    HEq ((dayIn d e).hom.level n (gen _ (spaceSmash K N) (SpaceBridge.smashPoint _ _ x y)))
      (d.p a b (gen _ K x) (gen _ N y)) := by
  subst n
  exact heq_of_eq ((freeBackCell d (unit _) x y).trans (X.property.identity _ _))

theorem dayIn_natural {K' N' : Spaces.Objects.{0}} {a b n : ℕ} {X Y : Sp.{0}}
    (d : Day (Enriched.F K a) (Enriched.F N b) X)
    (d' : Day (Enriched.F K' a) (Enriched.F N' b) Y)
    (e : a+b = n) (p : BasedMap K.val K'.val) (q : BasedMap N.val N'.val) (f : X ⟶ Y)
    (hf : PushoutProductSpec.induced d d' (freeMapAt _ p) (freeMapAt _ q) f) :
    (dayIn d e).hom ≫ f =
      freeMapAt (K := spaceSmash K N) (N := spaceSmash K' N') n (smashMap p q) ≫
        (dayIn d' e).hom := by
  subst n
  apply (freeEquiv (K := spaceSmash K N) (a := a+b) (X := Y)).injective
  apply BasedMap.ext
  rintro ⟨x,y⟩
  have h := eq_of_heq (dayIn_gen d rfl x y)
  have h' := eq_of_heq (dayIn_gen d' rfl (p x) (q y))
  exact (congrArg (f.level _) h).trans ((hf _ _ (gen a K x) (gen b N y)).trans h'.symm)


/-- A map on generators lifted through the functorial replacement. -/
def liftStage (c : liftsTrivial K) (b : BasedMap K.val (Y.obj.stage n)) :
    BasedMap K.val ((OrthogonalComparison.replacement.obj Y).obj.stage n) :=
  (c ⟨_,(OrthogonalComparison.replacement.obj Y).property n⟩ ⟨_,Y.property n⟩
    ((projection.app Y).hom.level n) ((factor.hp (initialArrows.obj Y)).1 n)
    ((factor.hp (initialArrows.obj Y)).2 n) b).choose

theorem project_liftStage (c : liftsTrivial K) (b : BasedMap K.val (Y.obj.stage n)) (x : K.val) :
    (projection.app Y).hom.level n (liftStage (Y := Y) c b x) = b x :=
  congrArg (fun t : BasedMap K.val (Y.obj.stage n) => t x)
    (c ⟨_,(OrthogonalComparison.replacement.obj Y).property n⟩ ⟨_,Y.property n⟩
    ((projection.app Y).hom.level n) ((factor.hp (initialArrows.obj Y)).1 n)
    ((factor.hp (initialArrows.obj Y)).2 n) b).choose_spec

def stage (c : liftsTrivial K) (b : BasedMap K.val (Y.obj.stage n)) :
    Enriched.F K n ⟶ derived.obj Y :=
  freeLift (X := derived.obj Y) (((kanAdjunction.unit.app
    (OrthogonalComparison.replacement.obj Y)).hom.level n).comp (liftStage (Y := Y) c b))

theorem stage_gen (c : liftsTrivial K) (b : BasedMap K.val (Y.obj.stage n)) (x : K.val) :
    (kanAdjunction.unit.app (OrthogonalComparison.replacement.obj Y)).hom.level n
      (liftStage (Y := Y) c b x) = (stage (Y := Y) c b).level n (gen n K x) :=
  ((derived.obj Y).property.identity n _).symm

theorem stage_natural {Z : OrthogonalSpec.Seq.{0}} (c : liftsTrivial K) (d : liftsTrivial N)
    (a : BasedMap K.val (Y.obj.stage n)) (b : BasedMap N.val (Z.obj.stage n))
    (p : BasedMap K.val N.val) (f : Y ⟶ Z)
    (h : ∀ x, f.hom.level n (a x) = b (p x)) :
    orthQ.map (stage (Y := Y) c a) ≫ orthQ.map (derived.map f) =
      orthQ.map (freeMapAt (K := K) (N := N) n p) ≫ orthQ.map (stage (Y := Z) d b) := by
  refine liftNatural c _ _ _ _ (stage_gen (Y := Y) c a) (stage_gen (Y := Z) d b) p f ?_
  intro x
  rw [project_liftStage,project_liftStage,h]

theorem stage_weak {X : OrthogonalSpec.Seq.{0}} {i : BasedMap K.val (X.obj.stage n)}
    (hx : SeqFree X n K i) (c : liftsTrivial K) (b : BasedMap K.val (Y.obj.stage n))
    (f : X ⟶ Y) (w : Sequential.stableEquivalences f) (h : ∀ x, f.hom.level n (i x) = b x) :
    orthWeak (stage (Y := Y) c b) := by
  let V := OrthogonalComparison.replacement.obj Y
  obtain ⟨l,hl⟩ := (hx V).surjective (liftStage (Y := Y) c b)
  have eq : l ≫ projection.app Y = f := by
    apply (hx Y).injective
    apply BasedMap.ext
    intro x
    change (projection.app Y).hom.level n (l.hom.level n (i x)) = _
    have e := congrArg (fun t : BasedMap K.val (V.obj.stage n) => t x) hl
    exact (congrArg ((projection.app Y).hom.level n) e).trans
      ((project_liftStage (Y := Y) c b x).trans (h x).symm)
  have wl : Sequential.stableEquivalences l := by
    have : Sequential.stableEquivalences.{0}.HasTwoOutOfThreeProperty :=
      StableModel.stableTwo (𝟭 OrthogonalSpec.Seq.{0})
    exact Sequential.stableEquivalences.of_postcomp l _ (replaced Y).2 (eq.symm ▸ w)
  have fac : stage (Y := Y) c b = (prolongFreeIso hx).hom ≫ prolongFunctor.map l := by
    apply (freeEquiv (a := n) (K := K) (X := derived.obj Y)).injective
    apply BasedMap.ext
    intro x
    change (stage (Y := Y) c b).level n (gen n K x) =
      (prolongFunctor.map l).level n ((prolongFreeIso hx).hom.level n (gen n K x))
    rw [prolongFreeIso_gen,← stage_gen]
    have e := congrArg (fun t : BasedMap K.val (V.obj.stage n) => t x) hl
    refine (congrArg ((kanAdjunction.unit.app V).hom.level n) e.symm).trans ?_
    exact congrArg (fun t : X ⟶ restriction.obj (prolongFunctor.obj V) => t.hom.level n (i x))
      (kanAdjunction.unit.naturality l)
  have hw := prolongWeak l (freeCofibrant hx c) (replaced Y).1 wl
  rw [fac]
  intro j
  change IsIso ((Sequential.stableGroupFunctor j).map (restriction.map (_ ≫ _)))
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  have : IsIso ((Sequential.stableGroupFunctor j).map (restriction.map (prolongFunctor.map l))) := hw j
  infer_instance

end Generator

namespace Generator

private def castLevel {U V : BasedSpace.{0}} (e : U = V) : BasedMap U V := by
  subst V
  exact BasedMap.id _

theorem castLevel_heq {U V : BasedSpace.{0}} (e : U = V) (x : U) :
    HEq (castLevel e x) x := by
  subst V
  rfl

private theorem castLevel_nat {U V X Y : BasedSpace.{0}} (e : U = X) (d : V = Y)
    (p : BasedMap X Y) (q : BasedMap U V) (h : HEq p q) (x : U) :
    p (castLevel e x) = castLevel d (q x) := by
  subst X Y
  obtain rfl := eq_of_heq h
  rfl

def rankMap (u : Over P Q) (r : ℕ) := (M.formula u r).choose

abbrev generators (P : Base B) (r : ℕ) := approx (rankSpace M P r)

def changeBase (u : Over P Q) (r : ℕ) :=
  map (K := rankSpace M P r) (N := rankSpace M Q r) (rankMap M u r)

def rankLift (P : Base B) (r : ℕ) :=
  (castLevel ((M.obj P).stages r).1.symm).comp (project (rankSpace M P r))

theorem project_change (u : Over P Q) (r : ℕ) (x : (generators M P r).val) :
    project (rankSpace M Q r) (changeBase M u r x) =
      rankMap M u r (project (rankSpace M P r) x) :=
  congrArg (fun t : BasedMap (generators M P r).val (level Q M.A r) => t x)
    (natural (K := rankSpace M P r) (N := rankSpace M Q r) (rankMap M u r))

def input (P : Base B) (r : ℕ) :=
  stage (Y := (M.obj P).E) (n := 2*r) (cofibrant (rankSpace M P r)) (rankLift M P r)

theorem input_natural (u : Over P Q) (r : ℕ) :
    orthQ.map (input M P r) ≫ orthQ.map (derived.map (M.map u)) =
    orthQ.map (freeMapAt (K := generators M P r) (N := generators M Q r) (2*r)
      (changeBase M u r)) ≫ orthQ.map (input M Q r) := by
  apply stage_natural
  intro x
  exact (castLevel_nat _ _ _ (rankMap M u r) (M.formula u r).choose_spec.1
    (project (rankSpace M P r) x)).trans
      (congrArg (castLevel ((M.obj Q).stages r).1.symm) (project_change M u r x).symm)

variable {M} {R : ThomRingSpec.Ring M.A} {z : C(P.X × Q.X,B.Space)}

def outputLift (h : Compatible R P Q r s z) :=
  (castLevel ((M.obj (target P Q z)).stages (r+s)).1.symm).comp
    ((smashPair h).comp (smashMap (project (rankSpace M P r)) (project (rankSpace M Q s))))

def output (h : Compatible R P Q r s z) :=
  stage (Y := (M.obj (target P Q z)).E) (n := 2*(r+s))
    (smashCofibrant (cofibrant (rankSpace M P r)) (cofibrant (rankSpace M Q s)))
    (outputLift (M := M) h)

variable {P' Q' : Base B} {z' : C(P'.X × Q'.X,B.Space)}

theorem output_natural (h : Compatible R P Q r s z) (h' : Compatible R P' Q' r s z')
    (i : Over P P') (j : Over Q Q') (l : Over (target P Q z) (target P' Q' z'))
    (hl : ∀ x y, l.g (x,y) = (i.g x,j.g y)) :
    orthQ.map (output (M := M) h) ≫ orthQ.map (derived.map (M.map l)) =
    orthQ.map (freeMapAt (K := spaceSmash (generators M P r) (generators M Q s))
      (N := spaceSmash (generators M P' r) (generators M Q' s)) (2*(r+s))
      (smashMap (changeBase M i r) (changeBase M j s))) ≫ orthQ.map (output (M := M) h') := by
  apply stage_natural
  rintro ⟨x,y⟩
  refine (castLevel_nat _ ((M.obj (target P' Q' z')).stages (r+s)).1.symm _ (rankMap M l (r+s)) (M.formula l (r+s)).choose_spec.1
    (Block.pair h (project (rankSpace M P r) x) (project (rankSpace M Q s) y))).trans ?_
  apply congrArg (castLevel ((M.obj (target P' Q' z')).stages (r+s)).1.symm)
  change _ = Block.pair h' (project (rankSpace M P' r) (changeBase M i r x))
    (project (rankSpace M Q' s) (changeBase M j s y))
  rw [project_change,project_change]
  exact Block.natural h h' i j l hl (M.formula i r).choose_spec.2.2
    (M.formula j s).choose_spec.2.2 (M.formula l (r+s)).choose_spec.2.2 _ _

end Generator

namespace Generator
variable {M} {R : ThomRingSpec.Ring M.A} {z : C(P.X × Q.X,B.Space)}

def freeInput (w : orthWeak (input M P r)) : FreeStage (resolved M D P) r where
  K := generators M P r
  a := project _
  weak := equivalence _
  valid := freeSpec _ _
  cof := by
    let _ := D.mc
    rw [isCofibrant_iff,cofibration_iff,D.hc]
    exact freeCof initialIsInitial _ _ (cofibrant _)
  i := input M P r
  hi := w
  lift := liftStage (Y := (M.obj P).E) (n := 2*r) (cofibrant _) (rankLift M P r)
  project x := (heq_of_eq (project_liftStage (Y := (M.obj P).E) (n := 2*r)
    (cofibrant _) (rankLift M P r) x)).trans
      (castLevel_heq ((M.obj P).stages r).1.symm (project (rankSpace M P r) x))
  generator := stage_gen (Y := (M.obj P).E) (n := 2*r) (cofibrant _) (rankLift M P r)

def fixedStage (path : ContinuousMap.Homotopy z (box F P Q).f)
    (f : Block.Family M P Q r s z) (hp : Presented P r) (hq : Presented Q s)
    (hz : Presented (target P Q z) (r+s)) (p : Placed R P Q r s z)
    (o : Ordered M R P Q r s z f)
    (a : orthWeak (input M P r)) (b : orthWeak (input M Q s))
    (w : orthWeak (output (M := M) p.compatible)) : StageData F M D R P Q := by
  let c := smashCofibrant (cofibrant (rankSpace M P r)) (cofibrant (rankSpace M Q s))
  let v := (M.obj (target P Q z)).E
  let m := outputLift (M := M) p.compatible
  refine ⟨r,s,z,path,f,hp,hq,hz,p,o,freeInput D a,freeInput D b,
    liftStage (Y := v) (n := 2*(r+s)) c m,output (M := M) p.compatible,w,?_,
    stage_gen (Y := v) (n := 2*(r+s)) c m⟩
  intro x y
  rw [o.initial p]
  exact (heq_of_eq (project_liftStage (Y := v) (n := 2*(r+s)) c m
    (pairClass (X := (generators M P r).val) (Y := (generators M Q s).val) x y))).trans
      (castLevel_heq ((M.obj (target P Q z)).stages (r+s)).1.symm
        (Block.pair p.compatible (project (rankSpace M P r) x) (project (rankSpace M Q s) y)))

end Generator

namespace Generator

theorem dayIn_ext {K N : Spaces.Objects.{0}} {a b n : ℕ} {X Y : Sp.{0}}
    (d : Day (Enriched.F K a) (Enriched.F N b) X) (e : a+b = n)
    (f : X ⟶ Y) (k : Enriched.F (spaceSmash K N) n ⟶ Y)
    (h : ∀ x y, HEq (k.level n (gen n (spaceSmash K N) (SpaceBridge.smashPoint _ _ x y)))
      (f.level _ (d.p a b (gen _ K x) (gen _ N y)))) :
    (dayIn d e).hom ≫ f = k := by
  subst n
  apply (freeEquiv (a := a+b) (K := spaceSmash K N) (X := Y)).injective
  apply BasedMap.ext
  rintro ⟨x,y⟩
  exact (congrArg (f.level _) (eq_of_heq (dayIn_gen d rfl x y))).trans (eq_of_heq (h x y)).symm

variable {M F D} {R : ThomRingSpec.Ring M.A}

theorem dayMap_eq (A : StageData F M D R P Q) :
    letI := D.tensor
    A.dayMap = (dayIn (D.d (Enriched.F A.a.K (2*A.r)) (Enriched.F A.b.K (2*A.s)))
      (Nat.mul_add 2 A.r A.s).symm).inv ≫ A.k := by
  let _ := D.tensor
  apply (Iso.eq_inv_comp _).mpr
  exact dayIn_ext _ _ _ _ fun x y =>
    (heq_of_eq (A.generator _).symm).trans (A.dayMapExists.choose_spec.2 x y)

variable (D) {z : C(P.X × Q.X,B.Space)} {P' Q' : Base B} {z' : C(P'.X × Q'.X,B.Space)}

abbrev freeAt (M : Realization B) (P : Base B) (r : ℕ) := Enriched.F (generators M P r) (2*r)

def reindex (M : Realization B) (u : Over P P') (r : ℕ) : freeAt M P r ⟶ freeAt M P' r :=
  freeMapAt (K := generators M P r) (N := generators M P' r) (2*r) (changeBase M u r)

def productMap (h : Compatible R P Q r s z) :
    letI := D.tensor
    freeAt M P r ⊗ freeAt M Q s ⟶ derived.obj (M.obj (target P Q z)).E :=
  letI := D.tensor
  (dayIn (D.d (freeAt M P r) (freeAt M Q s)) (Nat.mul_add 2 r s).symm).inv ≫ output (M := M) h

theorem product_natural (h : Compatible R P Q r s z) (h' : Compatible R P' Q' r s z')
    (i : Over P P') (j : Over Q Q') (l : Over (target P Q z) (target P' Q' z'))
    (hl : ∀ x y, l.g (x,y) = (i.g x,j.g y)) :
    letI := D.tensor
    orthQ.map (productMap (M := M) D h) ≫ orthQ.map (derived.map (M.map l)) =
      orthQ.map (reindex M i r ⊗ₘ reindex M j s) ≫ orthQ.map (productMap (M := M) D h') := by
  let _ := D.tensor
  let d := D.d (freeAt M P r) (freeAt M Q s)
  let d' := D.d (freeAt M P' r) (freeAt M Q' s)
  let e := (Nat.mul_add 2 r s).symm
  have eq := dayIn_natural d d' e (changeBase M i r) (changeBase M j s)
    _ (D.maps (reindex M i r) (reindex M j s))
  apply (cancel_epi (orthQ.map (dayIn d e).hom)).mp
  unfold productMap
  rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]
  conv_rhs => rw [← Category.assoc, ← Functor.map_comp,eq,← Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc,Functor.map_comp]
  exact output_natural (M := M) h h' i j l hl

end Generator

namespace Generator

theorem tensorCongr {W X Y Z : Sp.{0}} {f f' : W ⟶ X} {g g' : Y ⟶ Z}
    (hf : orthQ.map f = orthQ.map f') (hg : orthQ.map g = orthQ.map g')
    (c : letI := D.mc
         IsCofibrant W ∧ IsCofibrant X ∧ IsCofibrant Y ∧ IsCofibrant Z) :
    letI := D.tensor
    orthQ.map (f ⊗ₘ g) = orthQ.map (f' ⊗ₘ g') := by
  let _ := D.mc
  let _ := D.tensor
  let _ := D.sym
  let _ := D.cm
  let _ := D.derivedTensor
  let _ := D.derivedSym
  let _ := D.braided
  obtain ⟨a,b,c,d⟩ := c
  let U := CofibrantObject.ι ⋙ orthQ.{0}
  let i := CofibrantObject.homMk f
  let j := CofibrantObject.homMk g
  let i' := CofibrantObject.homMk f'
  let j' := CofibrantObject.homMk g'
  change U.map i = U.map i' at hf
  change U.map j = U.map j' at hg
  change U.map (i ⊗ₘ j) = U.map (i' ⊗ₘ j')
  apply (cancel_epi (Functor.LaxMonoidal.μ U ⟨W,a⟩ ⟨Y,c⟩)).mp
  rw [← Functor.LaxMonoidal.μ_natural,← Functor.LaxMonoidal.μ_natural,hf,hg]

theorem freeAt_cof (P : Base B) (r : ℕ) : letI := D.mc; IsCofibrant (freeAt M P r) := by
  let _ := D.mc
  rw [isCofibrant_iff,cofibration_iff,D.hc]
  exact freeCof initialIsInitial _ _ (cofibrant _)

theorem inputs_natural {P' Q' : Base B} (i : Over P P') (j : Over Q Q') (r s : ℕ) :
    letI := D.tensor
    orthQ.map (input M P r ⊗ₘ input M Q s) ≫
      orthQ.map (derived.map (M.map i) ⊗ₘ derived.map (M.map j)) =
    orthQ.map (reindex M i r ⊗ₘ reindex M j s) ≫
      orthQ.map (input M P' r ⊗ₘ input M Q' s) := by
  let _ := D.tensor
  rw [← Functor.map_comp,← Functor.map_comp,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  apply tensorCongr D _ _ ⟨freeAt_cof M D P r,(resolved M D P').cof,
    freeAt_cof M D Q s,(resolved M D Q').cof⟩
  · rw [Functor.map_comp,Functor.map_comp]
    exact input_natural M i r
  · rw [Functor.map_comp,Functor.map_comp]
    exact input_natural M j s

end Generator

namespace Generator
variable {M F} {R : ThomRingSpec.Ring M.A} {z : C(P.X × Q.X,B.Space)}

def transportedProduct (w : M.Invariance) (p : Placed R P Q r s z)
    (d : ContinuousMap.Homotopy z (box F P Q).f) :
    letI := D.tensor
    orthQ.obj (freeAt M P r ⊗ freeAt M Q s) ⟶ Tobj M D (box F P Q) :=
  letI := D.tensor
  orthQ.map (productMap (M := M) D p.compatible) ≫
    (resolved M D (target P Q z)).iso.hom ≫ D.e.functor.map (sumIso M w d).hom

theorem transported_natural (w : M.Invariance) (p : Placed R P Q r s z)
    (d : ContinuousMap.Homotopy z (box F P Q).f) {S T : Base B}
    (u : Over S P) (v : Over T Q) :
    letI := D.tensor
    orthQ.map (reindex M u r ⊗ₘ reindex M v s) ≫ transportedProduct D w p d =
      transportedProduct D w (Placed.pull u v p) (restrictSum d u v) ≫
        D.e.functor.map (M.arrow (boxMap F u v)) := by
  let _ := D.tensor
  have h := product_natural (M := M) D (Placed.pull u v p).compatible p.compatible
    u v (mapTarget u v z) (fun _ _ => rfl)
  unfold transportedProduct
  rw [← Category.assoc,← h,Category.assoc,← Category.assoc (orthQ.map (derived.map _)),
    resolvedNatural]
  simp only [Category.assoc]
  rw [← Functor.map_comp, sumIso_natural,Functor.map_comp]

end Generator

namespace Generator
variable {F M D} {R : ThomRingSpec.Ring M.A} {z : C(P.X × Q.X,B.Space)}

/-- Recognizing the transported product on the free inputs also proves
stability of the output. No separate comparison on smash spaces is needed
when such an identification is available. -/
theorem recognize (w : M.Invariance) (p : Placed R P Q r s z)
    (d : ContinuousMap.Homotopy z (box F P Q).f)
    (f : Block.Family M P Q r s z) (hp : Presented P r) (hq : Presented Q s)
    (hz : Presented (target P Q z) (r+s)) (o : Ordered M R P Q r s z f)
    (a : orthWeak (input M P r)) (b : orthWeak (input M Q s))
    (e : ModelPairing F M D)
    (h : letI := D.tensor
         orthQ.map (input M P r ⊗ₘ input M Q s) ≫ (e P Q).hom ≫
           (resolved M D (box F P Q)).iso.hom = transportedProduct D w p d) :
    ∃ A : StageData F M D R P Q, e P Q = A.transported (sumIso M w A.path) := by
  let _ := D.tensor
  have hi := invertedTensor D _ _ a b ⟨freeAt_cof M D P r,(resolved M D P).cof,
    freeAt_cof M D Q s,(resolved M D Q).cof⟩
  let t := (resolved M D (target P Q z)).iso ≪≫ D.e.functor.mapIso (sumIso M w d)
  have eq : orthQ.map (productMap (M := M) D p.compatible) =
      (orthQ.map (input M P r ⊗ₘ input M Q s) ≫ (e P Q).hom ≫
        (resolved M D (box F P Q)).iso.hom) ≫ t.inv := by
    apply (Iso.eq_comp_inv t).mpr
    exact h.symm
  have hk : IsIso (orthQ.map (productMap (M := M) D p.compatible)) := by
    rw [eq]
    infer_instance
  have hw : orthWeak (output (M := M) p.compatible) := by
    refine @reflectsOrthWeak _ _ _ ?_
    let j := dayIn (D.d (freeAt M P r) (freeAt M Q s)) (Nat.mul_add 2 r s).symm
    have he : output (M := M) p.compatible = j.hom ≫ productMap (M := M) D p.compatible :=
      (j.hom_inv_id_assoc _).symm
    rw [he,Functor.map_comp]
    infer_instance
  let A := fixedStage F D d f hp hq hz p o a b hw
  refine ⟨A,?_⟩
  have ha : A.dayMap = productMap (M := M) D p.compatible := dayMap_eq A
  apply Iso.ext
  apply (cancel_epi (stageSource M D A.a A.b).hom).mp
  apply (cancel_mono (resolved M D (box F P Q)).iso.hom).mp
  dsimp only [StageData.transported,StageData.beforeTransport,Iso.trans_hom,Iso.symm_hom,
    Functor.mapIso_hom,asIso_hom]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,Category.comp_id,ha]
  exact h

end Generator

namespace Generator

/-- Stability on suspension spectra suffices, even though the approximating
space need not map homeomorphically to the rank space. -/
theorem input_weak (hp : Presented P r)
    (f : Enriched.S (generators M P r) ⟶ Enriched.S (rankSpace M P r))
    (hf : Sequential.stableEquivalences f) (he : f.hom.level 0 = project (rankSpace M P r)) :
    orthWeak (input M P r) := by
  have aux {V W : BasedSpace.{0}} (e : V = W) : Triangles.invertible (castLevel e) := by
    subst W
    exact invertibleOfHomeo (f := BasedMap.id _) ⟨Homeomorph.refl _,fun _ => rfl⟩
  obtain ⟨X,i,g,hx,w,eg⟩ := freeTailComp (K := generators M P r) (N := rankSpace M P r)
    _ f hf he (2*r) (M.obj P).E _ (aux ((M.obj P).stages r).1.symm) (presentedTail M hp)
  exact stage_weak hx (cofibrant _) (rankLift M P r) g w fun x =>
    congrArg (fun t : BasedMap (generators M P r).val ((M.obj P).E.obj.stage (2*r)) => t x) eg

end Generator

open JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open scoped unitInterval

/-- A fixed multiplication determines the base of the output vector. -/
theorem placement_unique {A : Utower} {R : ThomRingSpec.Ring A}
    {z z' : C(P.X × Q.X,B.Space)} (p : Placed R P Q r s z) (q : Placed R P Q r s z') :
    z = z' := by
  apply ContinuousMap.ext
  rintro ⟨x,y⟩
  obtain ⟨N,L,K,a,b,c,i,ha,hb,hc,_,mul⟩ := p x y
  have h := q.compatible x y (A.rep a 0) (A.rep b 0)
    (.inr ⟨N,a,0,ha,rfl⟩) (.inr ⟨L,b,0,hb,rfl⟩)
  rw [mul] at h
  obtain ⟨J,d,v,hd,e⟩ := h.resolve_left (ThomRing.rep_ne A c _)
  have k : extendPlane le_top (spanMap c) = extendPlane le_top (spanMap d) := by
    apply (Plane.mk.injEq ..).mpr
    exact congrArg (fun t : Utotal (r+s) (K+J) => t.base.space) (ThomRing.common A e)
  exact hc.trans ((congrArg (B.tower.inc _) k).trans hd.symm)

/-- Transport depends only on the relative homotopy class of a comparison path. -/
theorem sumIso_square (w : M.Invariance) {z : C(P.X × Q.X,B.Space)}
    (d e : ContinuousMap.Homotopy z (box F P Q).f)
    (H : d.toContinuousMap.Homotopy e.toContinuousMap)
    (l : ∀ t x, H (t,0,x) = z x) (h : ∀ t x, H (t,1,x) = (box F P Q).f x) :
    sumIso M w d = sumIso M w e := by
  let U := pathBase H.toContinuousMap
  let i : Over (pathBase d.toContinuousMap) U := ⟨sectionAt _ 0,H.map_zero_left⟩
  let j : Over (pathBase e.toContinuousMap) U := ⟨sectionAt _ 1,H.map_one_left⟩
  have a : M.arrow (firstFace d) ≫ M.arrow i = M.arrow (firstFace e) ≫ M.arrow j := by
    rw [← arrowThen,← arrowThen]
    exact overHomotopy M ⟨⟨fun t => (t.1,0,t.2),by fun_prop⟩,fun _ => rfl,fun _ => rfl⟩ l
  have b : M.arrow (lastFace d) ≫ M.arrow i = M.arrow (lastFace e) ≫ M.arrow j := by
    rw [← arrowThen,← arrowThen]
    exact overHomotopy M ⟨⟨fun t => (t.1,1,t.2),by fun_prop⟩,fun _ => rfl,fun _ => rfl⟩ h
  haveI : IsIso (M.arrow i) := w _ (sectionWeak _ 0)
  haveI : IsIso (M.arrow (lastFace d)) := w _ (sectionWeak _ 1)
  apply Iso.ext
  apply (cancel_mono (M.arrow (lastFace d) ≫ M.arrow i)).mp
  rw [← Category.assoc,sumIso_face,a,b,← Category.assoc,sumIso_face]

namespace Generator

theorem inputOfStable (hp : Presented P r) (a : StableInputs M P) :
    orthWeak (input M P r) := by
  obtain ⟨f,hf,e⟩ := a r hp (levelCG P M.A r) (generators M P r)
    (cofibrant _) (project (rankSpace M P r)) (equivalence _)
  exact input_weak M hp f hf e

structure Ranks (M : Realization B) (P Q : Base B) where
  r : ℕ
  s : ℕ
  left : Presented P r
  right : Presented Q s
  a : StableInputs M P
  b : StableInputs M Q

namespace Ranks
variable {M} (x : Ranks M P Q)

def inputs : letI := D.tensor
    orthQ.obj (freeAt M P x.r ⊗ freeAt M Q x.s) ≅
      orthQ.obj ((resolved M D P).C ⊗ (resolved M D Q).C) := by
  let _ := D.tensor
  have := invertedTensor D _ _ (inputOfStable M x.left x.a) (inputOfStable M x.right x.b)
    ⟨freeAt_cof M D P _,(resolved M D P).cof,freeAt_cof M D Q _,(resolved M D Q).cof⟩
  exact asIso (orthQ.map (input M P x.r ⊗ₘ input M Q x.s))

def change (y : Ranks M P Q) := x.inputs D ≪≫ (y.inputs D).symm

theorem change_trans (y z : Ranks M P Q) :
    x.change D y ≪≫ y.change D z = x.change D z := by
  simp [change]

variable {S T : Base B}

def pull (u : Over S P) (v : Over T Q) (a : StableInputs M S) (b : StableInputs M T) :
    Ranks M S T := ⟨x.r,x.s,x.left.pull u,x.right.pull v,a,b⟩

theorem change_natural (y : Ranks M P Q) (u : Over S P) (v : Over T Q)
    (a : StableInputs M S) (b : StableInputs M T) :
    letI := D.tensor
    orthQ.map (reindex M u x.r ⊗ₘ reindex M v x.s) ≫ (x.change D y).hom =
      ((x.pull u v a b).change D (y.pull u v a b)).hom ≫
        orthQ.map (reindex M u y.r ⊗ₘ reindex M v y.s) := by
  let _ := D.tensor
  apply (cancel_mono (y.inputs D).hom).mp
  have h (z : Ranks M P Q) :
      orthQ.map (reindex M u z.r ⊗ₘ reindex M v z.s) ≫ (z.inputs D).hom =
        ((z.pull u v a b).inputs D).hom ≫
          orthQ.map (derived.map (M.map u) ⊗ₘ derived.map (M.map v)) :=
    (inputs_natural M D u v _ _).symm
  dsimp only [change,Iso.trans_hom,Iso.symm_hom]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,h x,h y,Iso.inv_hom_id_assoc]

end Ranks

variable {M D F} {R : ThomRingSpec.Ring M.A}

def Matches (w : M.Invariance) (e : ModelPairing F M D) (R : ThomRingSpec.Ring M.A)
    (P Q : Base B) : Prop :=
  letI := D.tensor
  ∃ (r s : ℕ) (z : C(P.X × Q.X,B.Space)) (p : Placed R P Q r s z)
    (d : ContinuousMap.Homotopy z (box F P Q).f),
    Presented P r ∧ Presented Q s ∧ Presented (target P Q z) (r+s) ∧
    orthQ.map (input M P r ⊗ₘ input M Q s) ≫ (e P Q).hom ≫
      (resolved M D (box F P Q)).iso.hom = transportedProduct D w p d

theorem Matches.geometric {w : M.Invariance} {e : ModelPairing F M D}
    (h : Matches w e R P Q) (a : StableInputs M P) (b : StableInputs M Q) :
    Geometric F M D (resolved M D) (descendPair F M D e) R P Q := by
  obtain ⟨r,s,z,p,d,hp,hq,hz,k⟩ := h
  obtain ⟨f,o,_⟩ := familyOfPlacement M hp hq hz p
  obtain ⟨A,hA⟩ := recognize w p d f hp hq hz o
    (inputOfStable M hp a) (inputOfStable M hq b) e k
  exact A.geometric e _ (sumIso_face M w A.path) hA

end Generator

end IndexGeometry.TOP05.ThomFunctor.Exterior
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Generator.Cell
open CategoryTheory HomotopicalAlgebra JointGeometry.Spectra.Specs
open OrthogonalSpec OrthogonalComparison EnrichedSpec Enriched
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n : ℕ} {K N : Spaces.Objects.{0}} {Y Z : Seq.{0}}

def seq (n : ℕ) (K : Spaces.Objects.{0}) := (seqExists n K).choose

def unitAt (n : ℕ) (K : Spaces.Objects.{0}) :
    BasedMap K.val ((seq n K).obj.stage n) := (seqExists n K).choose_spec.choose

theorem free (n : ℕ) (K : Spaces.Objects.{0}) : SeqFree (seq n K) n K (unitAt n K) :=
  (seqExists n K).choose_spec.choose_spec

def extend (b : BasedMap K.val (Y.obj.stage n)) : seq n K ⟶ Y :=
  ((free n K Y).surjective b).choose

theorem extend_apply (b : BasedMap K.val (Y.obj.stage n)) (x : K.val) :
    (extend (Y := Y) b).hom.level n (unitAt n K x) = b x :=
  congrArg (fun u : BasedMap K.val (Y.obj.stage n) => u x)
    ((free n K Y).surjective b).choose_spec

def move (n : ℕ) (u : BasedMap K.val N.val) : seq n K ⟶ seq n N :=
  extend (Y := seq n N) ((unitAt n N).comp u)

theorem move_apply (n : ℕ) (u : BasedMap K.val N.val) (x : K.val) :
    (move (K := K) (N := N) n u).hom.level n (unitAt n K x) = unitAt n N (u x) :=
  extend_apply (Y := seq n N) ((unitAt n N).comp u) x

theorem extend_natural (a : BasedMap K.val (Y.obj.stage n)) (b : BasedMap N.val (Z.obj.stage n))
    (u : BasedMap K.val N.val) (f : Y ⟶ Z) (h : ∀ x, f.hom.level n (a x) = b (u x)) :
    extend (Y := Y) a ≫ f = move (K := K) (N := N) n u ≫ extend (Y := Z) b := by
  apply (free n K Z).injective
  apply BasedMap.ext
  intro x
  change f.hom.level n ((extend (Y := Y) a).hom.level n (unitAt n K x)) =
    (extend (Y := Z) b).hom.level n ((move (K := K) (N := N) n u).hom.level n (unitAt n K x))
  rw [extend_apply,move_apply,extend_apply,h]

def freeIso (n : ℕ) (K : Spaces.Objects.{0}) := prolongFreeIso (free n K)

theorem freeIso_natural (n : ℕ) (u : BasedMap K.val N.val) :
    (freeIso n K).hom ≫ prolongFunctor.map (move (K := K) (N := N) n u) =
      freeMapAt (K := K) (N := N) n u ≫ (freeIso n N).hom := by
  let f := move (K := K) (N := N) n u
  apply (freeEquiv (a := n) (K := K) (X := prolongFunctor.obj (seq n N))).injective
  apply BasedMap.ext
  intro x
  change (prolongFunctor.map f).level n ((prolongFreeIso (free n K)).hom.level n (gen n K x)) =
    (prolongFreeIso (free n N)).hom.level n (gen n N (u x))
  rw [prolongFreeIso_gen,prolongFreeIso_gen]
  have e := congrArg (fun g : seq n K ⟶ restriction.obj (prolongFunctor.obj (seq n N)) =>
    g.hom.level n (unitAt n K x)) (kanAdjunction.unit.naturality f)
  exact e.symm.trans (congrArg ((kanAdjunction.unit.app (seq n N)).hom.level n)
    (move_apply (K := K) (N := N) n u x))

/-- Both legs are actual maps, functorial even before stable localization. -/
def left (n : ℕ) (K : Spaces.Objects.{0}) : derived.obj (seq n K) ⟶ Enriched.F K n :=
  prolongFunctor.map (projection.app (seq n K)) ≫ (freeIso n K).inv

def right (b : BasedMap K.val (Y.obj.stage n)) : derived.obj (seq n K) ⟶ derived.obj Y :=
  derived.map (extend (Y := Y) b)

theorem left_natural (n : ℕ) (u : BasedMap K.val N.val) :
    left n K ≫ freeMapAt (K := K) (N := N) n u =
      derived.map (move (K := K) (N := N) n u) ≫ left n N := by
  let f := move (K := K) (N := N) n u
  change _ = prolongFunctor.map (OrthogonalComparison.replacement.map f) ≫ _
  unfold left
  apply (cancel_mono (freeIso n N).hom).mp
  rw [Category.assoc,Category.assoc,← freeIso_natural,Iso.inv_hom_id_assoc,
    Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    ← Functor.map_comp,← Functor.map_comp,projection.naturality]
  rfl

theorem right_natural (a : BasedMap K.val (Y.obj.stage n)) (b : BasedMap N.val (Z.obj.stage n))
    (u : BasedMap K.val N.val) (f : Y ⟶ Z) (h : ∀ x, f.hom.level n (a x) = b (u x)) :
    right (Y := Y) a ≫ derived.map f = derived.map (move (K := K) (N := N) n u) ≫
      right (Y := Z) b := by
  unfold right
  rw [← Functor.map_comp,← Functor.map_comp,extend_natural a b u f h]

theorem left_weak (n : ℕ) (c : liftsTrivial K) : orthWeak (left n K) := by
  have w := prolongWeak (projection.app (seq n K)) (replaced _).1
    (freeCofibrant (free n K) c) (replaced _).2
  have : IsIso (orthQ.map (prolongFunctor.map (projection.app (seq n K)))) :=
    orthWeak.Q_inverts _ w
  refine @reflectsOrthWeak _ _ _ ?_
  rw [left,Functor.map_comp]
  infer_instance

theorem computes (c : liftsTrivial K) (b : BasedMap K.val (Y.obj.stage n)) :
    orthQ.map (left n K) ≫ orthQ.map (stage (Y := Y) c b) = orthQ.map (right (Y := Y) b) := by
  let A := seq n K
  let V := OrthogonalComparison.replacement.obj Y
  let l := extend (Y := V) (liftStage (Y := Y) c b)
  have e : l ≫ projection.app Y = extend (Y := Y) b := by
    apply (free n K Y).injective
    apply BasedMap.ext
    intro x
    change (projection.app Y).hom.level n (l.hom.level n (unitAt n K x)) =
      (extend (Y := Y) b).hom.level n (unitAt n K x)
    unfold l
    rw [extend_apply,extend_apply,project_liftStage]
  have q : stage (Y := Y) c b = (freeIso n K).hom ≫ prolongFunctor.map l := by
    apply (freeEquiv (a := n) (K := K) (X := derived.obj Y)).injective
    apply BasedMap.ext
    intro x
    change (stage (Y := Y) c b).level n (gen n K x) =
      (prolongFunctor.map l).level n ((prolongFreeIso (free n K)).hom.level n (gen n K x))
    rw [← stage_gen,prolongFreeIso_gen]
    exact (congrArg ((kanAdjunction.unit.app V).hom.level n)
      (extend_apply (Y := V) (liftStage (Y := Y) c b) x).symm).trans
      (congrArg (fun f : A ⟶ restriction.obj (prolongFunctor.obj V) =>
        f.hom.level n (unitAt n K x)) (kanAdjunction.unit.naturality l))
  rw [← Functor.map_comp,left,q,Category.assoc,Iso.inv_hom_id_assoc,← Functor.map_comp]
  apply sameLift (replaced A).1
  rw [Category.assoc,e,projection.naturality]
  rfl


theorem sameCell {X : Seq.{0}} {a : BasedMap K.val (X.obj.stage n)}
    (h : SeqFree X n K a) : IsIso (extend (Y := X) a) := by
  obtain ⟨g,hg⟩ := (h (seq n K)).surjective (unitAt n K)
  have e (x : K.val) : g.hom.level n (a x) = unitAt n K x :=
    congrArg (fun t : BasedMap K.val ((seq n K).obj.stage n) => t x) hg
  refine ⟨g,?_,?_⟩
  · apply (free n K _).injective
    apply BasedMap.ext
    intro x
    change g.hom.level n ((extend (Y := X) a).hom.level n (unitAt n K x)) = unitAt n K x
    rw [extend_apply,e]
  · apply (h _).injective
    apply BasedMap.ext
    intro x
    change (extend (Y := X) a).hom.level n (g.hom.level n (a x)) = a x
    rw [e,extend_apply]

open BottSpaceSpec ThomFunctorSpec Block _root_.IndexGeometry.TOP05.Convolution ThomLevels
variable {B : BU} (M : Realization B) {P Q P' Q' : Base B} {r s : ℕ}

def attach (P : Base B) (r : ℕ) (b : BasedMap K.val (level P M.A r)) :=
  right (Y := (M.obj P).E) (n := 2*r)
    ((castLevel ((M.obj P).stages r).1.symm).comp b)

theorem attach_weak (hp : Presented P r) (b : BasedMap K.val (level P M.A r))
    (hb : ThomRealizationSpec.viaHomeo b) : orthWeak (attach M P r b) := by
  obtain ⟨X,i,f,h,w,e⟩ := rankFree M hp b hb
  let m := (castLevel ((M.obj P).stages r).1.symm).comp b
  have eq : extend (Y := (M.obj P).E) (n := 2*r) m = extend (Y := X) i ≫ f := by
    apply (free (2*r) K _).injective
    apply BasedMap.ext
    intro x
    change (extend (Y := (M.obj P).E) (n := 2*r) m).hom.level _ (unitAt _ K x) =
      f.hom.level _ ((extend (Y := X) i).hom.level _ (unitAt _ K x))
    rw [extend_apply,extend_apply]
    exact eq_of_heq ((castLevel_heq ((M.obj P).stages r).1.symm (b x)).trans (e x).symm)
  have := sameCell h
  apply derivedWeak
  rw [eq]
  apply stableOfIso
  have : IsIso (L.map f) := Sequential.stableEquivalences.Q_inverts _ w
  rw [Functor.map_comp]
  infer_instance

def baseLeg (P : Base B) (r : ℕ) :=
  attach M P r (K := rankSpace M P r) (BasedMap.id _)

theorem baseLeg_weak (hp : Presented P r) : orthWeak (baseLeg M P r) :=
  attach_weak M hp (K := rankSpace M P r) (BasedMap.id _) ⟨Homeomorph.refl _,fun _ => rfl⟩

theorem baseLeg_natural (u : Over P P') (r : ℕ) :
    baseLeg M P r ≫ derived.map (M.map u) =
      derived.map (move (K := rankSpace M P r) (N := rankSpace M P' r) (2*r) (rankMap M u r)) ≫
        baseLeg M P' r := by
  apply right_natural
  exact castLevel_nat _ _ _ (rankMap M u r) (M.formula u r).choose_spec.1

theorem project_attach (b : BasedMap N.val (level P M.A r)) (a : BasedMap K.val N.val)
    (c : liftsTrivial K) :
    orthQ.map (left (2*r) K) ≫
      orthQ.map (stage (Y := (M.obj P).E) (n := 2*r) c
        ((castLevel ((M.obj P).stages r).1.symm).comp (b.comp a))) =
    orthQ.map (derived.map (move (K := K) (N := N) (2*r) a)) ≫
      orthQ.map (attach M P r b) := by
  rw [computes,← Functor.map_comp]
  apply congrArg orthQ.map
  unfold attach right
  rw [← Functor.map_comp]
  apply congrArg derived.map
  apply (free (2*r) K _).injective
  apply BasedMap.ext
  intro x
  let m := castLevel ((M.obj P).stages r).1.symm
  change (extend (Y := (M.obj P).E) (n := 2*r) (m.comp (b.comp a))).hom.level _ (unitAt _ K x) =
    (extend (Y := (M.obj P).E) (n := 2*r) (m.comp b)).hom.level _
      ((move (K := K) (N := N) (2*r) a).hom.level _ (unitAt _ K x))
  rw [extend_apply,move_apply,extend_apply]
  rfl

theorem input_formula (P : Base B) (r : ℕ) :
    orthQ.map (left (2*r) (generators M P r)) ≫ orthQ.map (input M P r) =
    orthQ.map (derived.map (move (K := generators M P r) (N := rankSpace M P r)
      (2*r) (project (rankSpace M P r)))) ≫ orthQ.map (baseLeg M P r) :=
  project_attach M (P := P) (r := r) (N := rankSpace M P r) (BasedMap.id _)
    (project (rankSpace M P r)) (cofibrant _)

abbrev rankSmash (P Q : Base B) (r s : ℕ) :=
  spaceSmash (rankSpace M P r) (rankSpace M Q s)

variable {M} {R : ThomRingSpec.Ring M.A} {z : C(P.X × Q.X,B.Space)}
    {z' : C(P'.X × Q'.X,B.Space)}

def sumLeg (h : Compatible R P Q r s z) :=
  attach M (target P Q z) (r+s) (K := rankSmash M P Q r s) (smashPair h)

theorem sumLeg_weak (hp : Presented P r) (hq : Presented Q s)
    (hz : Presented (target P Q z) (r+s)) (p : Placed R P Q r s z) :
    orthWeak (sumLeg (M := M) p.compatible) := by
  obtain ⟨_,a,ha⟩ := hp
  obtain ⟨_,b,hb⟩ := hq
  exact attach_weak M hz (K := rankSmash M P Q r s) _ (Block.homeo p a b ha hb)

theorem sumLeg_natural (h : Compatible R P Q r s z) (h' : Compatible R P' Q' r s z')
    (i : Over P P') (j : Over Q Q') (l : Over (target P Q z) (target P' Q' z'))
    (hl : ∀ x y, l.g (x,y) = (i.g x,j.g y)) :
    sumLeg (M := M) h ≫ derived.map (M.map l) =
      derived.map (move (K := rankSmash M P Q r s) (N := rankSmash M P' Q' r s)
        (2*(r+s)) (smashMap (rankMap M i r) (rankMap M j s))) ≫ sumLeg (M := M) h' := by
  apply right_natural
  rintro ⟨x,y⟩
  refine (castLevel_nat _ ((M.obj (target P' Q' z')).stages (r+s)).1.symm _
    (rankMap M l (r+s)) (M.formula l (r+s)).choose_spec.1 (Block.pair h x y)).trans ?_
  apply congrArg (castLevel ((M.obj (target P' Q' z')).stages (r+s)).1.symm)
  exact Block.natural h h' i j l hl (M.formula i r).choose_spec.2.2
    (M.formula j s).choose_spec.2.2 (M.formula l (r+s)).choose_spec.2.2 x y

theorem output_formula (h : Compatible R P Q r s z) :
    let K := spaceSmash (generators M P r) (generators M Q s)
    orthQ.map (left (2*(r+s)) K) ≫ orthQ.map (output (M := M) h) =
      orthQ.map (derived.map (move (K := K) (N := rankSmash M P Q r s) (2*(r+s))
        (smashMap (project (rankSpace M P r)) (project (rankSpace M Q s))))) ≫
          orthQ.map (sumLeg (M := M) h) :=
  project_attach M (P := target P Q z) (r := r+s) (N := rankSmash M P Q r s)
    (K := spaceSmash (generators M P r) (generators M Q s)) (smashPair h)
    (smashMap (project (rankSpace M P r)) (project (rankSpace M Q s)))
    (smashCofibrant (cofibrant _) (cofibrant _))

end IndexGeometry.TOP05.ThomFunctor.Exterior.Generator.Cell
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Generator.Cell
open CategoryTheory JointGeometry.Spectra.Specs OrthogonalSpec OrthogonalComparison EnrichedSpec
open BottSpaceSpec ThomFunctorSpec ThomLevels JointGeometry.StableModels
open Block JointGeometry.StableModels.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open private backwardForwardMap from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K N : Spaces.Objects.{0}} {n m : ℕ} {Y : Seq.{0}}

theorem iso_level {X : Seq.{0}} (f : X ⟶ Y) [IsIso f] (m : ℕ) :
    Triangles.invertible (f.hom.level m) := by
  refine ⟨(inv f).hom.level m,fun x => ?_,fun y => ?_⟩
  · exact congrArg (fun t : X ⟶ X => t.hom.level m x) (IsIso.hom_inv_id f)
  · exact congrArg (fun t : Y ⟶ Y => t.hom.level m y) (IsIso.inv_hom_id f)

/-- The free comparison is already an isomorphism on all levels of the presented tail. -/
theorem tailModel (n : ℕ) (Y : Seq.{0}) (a : BasedMap K.val (Y.obj.stage n))
    (ha : Triangles.invertible a)
    (h : ∀ m, n ≤ m → Triangles.invertible (Y.obj.structureMap m)) :
    ∃ (X : Seq.{0}) (i : BasedMap K.val (X.obj.stage n)) (f : X ⟶ Y),
      SeqFree X n K i ∧ (f.hom.level n).comp i = a ∧
      ∀ m, n ≤ m → Triangles.invertible (f.hom.level m) := by
  induction n generalizing Y with
  | zero =>
    let e := Triangles.liftIso (A := Enriched.S K) (B := Y) (suspensionSpectrumExtension a)
      (Triangles.free_iso a ha (fun m => h m (Nat.zero_le m)))
    exact ⟨_,_,e.hom,Enriched.seqZero K,rfl,fun m _ => iso_level e.hom m⟩
  | succ n ih =>
    obtain ⟨X,i,f,hx,e,w⟩ := ih (forwardShiftFunctor.obj Y) a ha
      (fun m hm => h (m+1) (Nat.succ_le_succ hm))
    refine ⟨_,_,backwardShiftFunctor.map f ≫ backwardForwardMap Y,freeAfterShift hx,e,?_⟩
    rintro (_|m) hm
    · omega
    · exact w m (Nat.le_of_succ_le_succ hm)

theorem extend_tail (a : BasedMap K.val (Y.obj.stage n))
    (ha : Triangles.invertible a)
    (h : ∀ m, n ≤ m → Triangles.invertible (Y.obj.structureMap m))
    (hm : n ≤ m) : Triangles.invertible ((extend (Y := Y) a).hom.level m) := by
  obtain ⟨X,i,f,hx,e,w⟩ := tailModel (K := K) n Y a ha h
  have eq : extend (Y := Y) a = extend (Y := X) i ≫ f := by
    apply (free n K _).injective
    apply BasedMap.ext
    intro x
    change (extend (Y := Y) a).hom.level n (unitAt n K x) =
      f.hom.level n ((extend (Y := X) i).hom.level n (unitAt n K x))
    rw [extend_apply,extend_apply]
    exact congrArg (fun b : BasedMap K.val (Y.obj.stage n) => b x) e.symm
  rw [eq]
  have := sameCell hx
  obtain ⟨u,l,r⟩ := iso_level (extend (Y := X) (K := K) i) m
  obtain ⟨v,p,q⟩ := w m hm
  exact ⟨u.comp v,fun x => (congrArg u.hom (p _)).trans (l x),
    fun x => (congrArg (f.hom.level m).hom (r _)).trans (q x)⟩

variable {B : BU} (M : Realization B) {P Q : Base B} {r s t : ℕ}
abbrev cell (P : Base B) (r : ℕ) := seq (2*r) (rankSpace M P r)
def leg (P : Base B) (r : ℕ) : cell M P r ⟶ (M.obj P).E :=
  extend (Y := (M.obj P).E) (K := rankSpace M P r) (n := 2*r)
    (castLevel ((M.obj P).stages r).1.symm)

theorem leg_tail (hp : Presented P r) (h : r ≤ s) :
    Triangles.invertible ((leg M P r).hom.level (2*s)) := by
  apply extend_tail _ _ (presentedTail M hp) (Nat.mul_le_mul_left 2 h)
  have aux {V W : BasedSpace.{0}} (e : V = W) : Triangles.invertible (castLevel e) := by
    subst W
    exact invertibleOfHomeo (f := BasedMap.id _) ⟨Homeomorph.refl _,fun _ => rfl⟩
  exact aux _

theorem cancel_leg (hp : Presented P r) (h : r ≤ s)
    {f g : seq (2*s) K ⟶ cell M P r} (e : f ≫ leg M P r = g ≫ leg M P r) : f = g := by
  obtain ⟨_,l,_⟩ := leg_tail M hp h
  apply (free (2*s) K _).injective
  apply BasedMap.ext
  intro x
  apply l.injective
  exact congrArg (fun t : seq (2*s) K ⟶ (M.obj P).E =>
    t.hom.level (2*s) (unitAt (2*s) K x)) e

def lower (hp : Presented P r) (h : r ≤ s) : cell M P s ⟶ cell M P r :=
  extend (Y := cell M P r) (K := rankSpace M P s) (n := 2*s)
    ((leg_tail M hp h).choose.comp (castLevel ((M.obj P).stages s).1.symm))

theorem lower_leg (hp : Presented P r) (h : r ≤ s) :
    lower M hp h ≫ leg M P r = leg M P s := by
  apply (free (2*s) (rankSpace M P s) _).injective
  apply BasedMap.ext
  intro x
  change (leg M P r).hom.level (2*s) ((lower M hp h).hom.level (2*s) (unitAt _ _ x)) =
    (leg M P s).hom.level (2*s) (unitAt _ _ x)
  unfold lower leg
  rw [extend_apply, extend_apply]
  exact (leg_tail M hp h).choose_spec.2 _

theorem lower_trans (hp : Presented P r) (h : r ≤ s) (k : s ≤ t) :
    lower M (hp.later h) k ≫ lower M hp h = lower M hp (h.trans k) := by
  apply cancel_leg M hp (h.trans k)
  rw [Category.assoc, lower_leg, lower_leg, lower_leg]


def along (u : Over P Q) (r : ℕ) : cell M P r ⟶ cell M Q r :=
  move (K := rankSpace M P r) (N := rankSpace M Q r) (2*r) (rankMap M u r)

theorem along_leg (u : Over P Q) (r : ℕ) :
    along M u r ≫ leg M Q r = leg M P r ≫ M.map u := by
  symm
  apply extend_natural
  exact castLevel_nat _ _ _ (rankMap M u r) (M.formula u r).choose_spec.1

theorem lower_natural (u : Over P Q) (hp : Presented P r) (hq : Presented Q r) (h : r ≤ s) :
    along M u s ≫ lower M hq h = lower M hp h ≫ along M u r := by
  apply cancel_leg M hq h
  rw [Category.assoc,lower_leg,along_leg,Category.assoc,along_leg,← Category.assoc,lower_leg]

theorem lower_weak (hp : Presented P r) (h : r ≤ s) :
    orthWeak (derived.map (lower M hp h)) := by
  have a : IsIso (orthQ.map (derived.map (leg M P r))) :=
    orthWeak.Q_inverts _ (baseLeg_weak M hp)
  have b : IsIso (orthQ.map (derived.map (lower M hp h)) ≫ orthQ.map (derived.map (leg M P r))) := by
    rw [← Functor.map_comp,← Functor.map_comp,lower_leg]
    exact orthWeak.Q_inverts _ (baseLeg_weak M (hp.later h))
  refine @reflectsOrthWeak _ _ _ ?_
  exact IsIso.of_isIso_comp_right _ (orthQ.map (derived.map (leg M P r)))

end IndexGeometry.TOP05.ThomFunctor.Exterior.Generator.Cell

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointTopology.Homotopy
open Block ThomLevels Filtration EnrichedSpec Enriched Generator
open _root_.IndexGeometry.TOP05.Convolution
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def canonical : Models where
  A := OrthogonalComparison.replacement
  p := projection
  cof Y := (replaced Y).1
  triv Y := factor.hp (initialArrows.obj Y)
  T := prolongFunctor
  adj := kanAdjunction
  models := OrthogonalComparison.models
  weak _ _ f hf := derivedWeak f hf

variable {B : BU} (M : Realization B) (D : DayModel)
variable {P Q S U : Base B} {r : ℕ} {Y : Seq.{0}}

def chosenInput (P : Base B) (r : ℕ) : Input M canonical P r where
  K := generators M P r
  cof := Generator.cofibrant _
  proj := project _
  fib := Generator.fibration _
  weak := Generator.equivalence _
  valid := freeSpec _ _
  i := input M P r
  lift := liftStage (Y := (M.obj P).E) (n := 2*r) (Generator.cofibrant _) (rankLift M P r)
  project x := (heq_of_eq (project_liftStage (Y := (M.obj P).E) (n := 2*r)
    (Generator.cofibrant _) (rankLift M P r) x)).trans
      (castLevel_heq ((M.obj P).stages r).1.symm (project (rankSpace M P r) x))
  generator := stage_gen (Y := (M.obj P).E) (n := 2*r) (Generator.cofibrant _) (rankLift M P r)

abbrev genPair (P Q : Base B) (r : ℕ) := spaceSmash (generators M P r) (generators M Q r)

def pairLift (b : OrderedSmash.FreePair M P Q r Y) :=
  b.gen.comp (smashMap (project (rankSpace M P r)) (project (rankSpace M Q r)))

def paired (b : OrderedSmash.FreePair M P Q r Y) :
    letI := D.tensor
    freeAt M P r ⊗ freeAt M Q r ⟶ derived.obj Y :=
  letI := D.tensor
  (dayIn (D.d (freeAt M P r) (freeAt M Q r)) (Nat.mul_add 2 r r).symm).inv ≫
    stage (Y := Y) (n := 2*(r+r))
      (smashCofibrant (Generator.cofibrant (rankSpace M P r))
        (Generator.cofibrant (rankSpace M Q r))) (pairLift M b)

theorem day_apply {K N : Spaces.Objects.{0}} {a b n : ℕ} {X Z : Sp.{0}}
    (d : Day (Enriched.F K a) (Enriched.F N b) X) (e : a+b = n)
    (f : Enriched.F (spaceSmash K N) n ⟶ Z) (x : K.val) (y : N.val) :
    HEq (f.level n (gen _ (spaceSmash K N) (SpaceBridge.smashPoint _ _ x y)))
      (((dayIn d e).inv ≫ f).level _ (d.p a b (gen _ K x) (gen _ N y))) := by
  subst n
  apply heq_of_eq
  rw [← eq_of_heq (dayIn_gen d rfl x y)]
  exact congrArg (fun g : Enriched.F (spaceSmash K N) (a+b) ⟶ Z =>
    g.level _ (gen _ (spaceSmash K N) (SpaceBridge.smashPoint _ _ x y)))
    (Iso.hom_inv_id_assoc (dayIn d rfl) f).symm

theorem formulaOfPaired (b : OrderedSmash.FreePair M P Q r Y)
    (e : letI := D.tensor
         orthQ.obj (derived.obj (M.obj P).E ⊗ derived.obj (M.obj Q).E) ⟶ orthQ.obj (derived.obj Y))
    (h : letI := D.tensor
         orthQ.map (input M P r ⊗ₘ input M Q r) ≫ e = orthQ.map (paired M D b)) :
    Formula M canonical D b (chosenInput M P r) (chosenInput M Q r) e := by
  letI := D.tensor
  let c := smashCofibrant (Generator.cofibrant (rankSpace M P r))
    (Generator.cofibrant (rankSpace M Q r))
  let f := stage (Y := Y) (n := 2*(r+r)) c (pairLift M b)
  refine ⟨liftStage (Y := Y) (n := 2*(r+r)) c (pairLift M b),paired M D b,?_,?_,h⟩
  · intro x y
    exact project_liftStage (Y := Y) (n := 2*(r+r)) c (pairLift M b)
      (SpaceBridge.smashPoint _ _ x y)
  · intro x y
    exact (heq_of_eq (stage_gen (Y := Y) (n := 2*(r+r)) c (pairLift M b)
      (SpaceBridge.smashPoint _ _ x y))).trans
        (day_apply (D.d (freeAt M P r) (freeAt M Q r)) (Nat.mul_add 2 r r).symm f x y)

variable (E : Exhaustion B) {ranks : Index → ℕ} (X : OrderedSmash M E ranks)

structure Concrete where
  iso : ∀ P Q, loc.obj (src M canonical D E P Q) ≅
    loc.obj ((Spans.action derived canonical.weak).obj (X.chain P Q))
  natural : ∀ {P Q S U} (u : Over P S) (v : Over Q U),
    loc.map (srcMap M canonical D E u v) ≫ (iso S U).hom =
      (iso P Q).hom ≫ loc.map ((Spans.action derived canonical.weak).map (X.map u v))
  formula : ∀ P Q n, letI := D.tensor
    orthQ.map (input M (part E P ⟨n⟩) (ranks ⟨n⟩) ⊗ₘ input M (part E Q ⟨n⟩) (ranks ⟨n⟩)) ≫
      (Spans.ev Spans.O n).map (iso P Q).hom = orthQ.map (paired M D (X.node P Q n))

def Concrete.toComparison (c : Concrete M D E X) : Comparison M canonical D E (chosenInput M) X where
  iso := c.iso
  natural := c.natural
  formula P Q n := formulaOfPaired M D (X.node P Q n) _ (c.formula P Q n)

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointTopology.Homotopy
open Block ThomLevels Filtration EnrichedSpec Enriched Generator
open Generator.Cell
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {B : BU} (M : Realization B) (D : DayModel)

theorem derivedCof (Y : Seq.{0}) : letI := D.mc; IsCofibrant (derived.obj Y) := by
  letI := D.mc
  obtain ⟨_,⟨hz⟩,i,hi⟩ := models.1 _ (replaced Y).1
  apply (isCofibrant_iff_of_isInitial i hz).mpr
  rw [cofibration_iff,D.hc]
  exact hi

def tens (Y Z : Seq.{0}) : Sp.{0} :=
  letI := D.tensor
  derived.obj Y ⊗ derived.obj Z

def tm {A B C H : Seq.{0}} (i : A ⟶ B) (j : C ⟶ H) :
    tens D A C ⟶ tens D B H :=
  letI := D.tensor
  derived.map i ⊗ₘ derived.map j

theorem tm_comp {A B C H J K : Seq.{0}} (i : A ⟶ B) (j : C ⟶ H) (k : B ⟶ J) (l : H ⟶ K) :
    tm D i j ≫ tm D k l = tm D (i ≫ k) (j ≫ l) := by
  letI := D.tensor
  unfold tm
  rw [tensorHom_comp_tensorHom,Functor.map_comp,Functor.map_comp]

theorem tm_weak {A B C H : Seq.{0}} {i : A ⟶ B} {j : C ⟶ H}
    (hi : orthWeak (derived.map i)) (hj : orthWeak (derived.map j)) : orthWeak (tm D i j) :=
  @reflectsOrthWeak _ _ _ (invertedTensor D _ _ hi hj
    ⟨derivedCof D A,derivedCof D B,derivedCof D C,derivedCof D H⟩)

variable {P Q S U : Base B}
theorem along_square {T : Base B} (i : Over P Q) (j : Over Q T)
    (k : Over P S) (l : Over S T) (h : i.thenMap j = k.thenMap l)
    {r : ℕ} (p : Presented T r) :
    along M i r ≫ along M j r = along M k r ≫ along M l r := by
  apply cancel_leg M p le_rfl
  rw [Category.assoc,along_leg,← Category.assoc,along_leg,Category.assoc,
    ← M.compose,h,M.compose,Category.assoc,along_leg,← Category.assoc (along M k r),along_leg,Category.assoc]

variable (E : Exhaustion B) {ranks : Index → ℕ} (X : OrderedSmash M E ranks)
abbrev pn (E : Exhaustion B) (P : Base B) (n : ℕ) := part E P ⟨n⟩
abbrev rn (ranks : Index → ℕ) (n : ℕ) := ranks ⟨n⟩

include X in
theorem pres (P : Base B) (n : ℕ) : Presented (pn E P n) (rn ranks n) :=
  (X.pres ⟨n⟩).pull (Reedy.classify E P ⟨n⟩)

include X in
theorem incRank (n : ℕ) : rn ranks n ≤ rn ranks (n+1) :=
  X.increasing.monotone (OrderedSmash.leNext n)

include X in
theorem grow_push (u : Over P S) (n : ℕ) :
    along M (grow E P (OrderedSmash.leNext n)) (rn ranks (n+1)) ≫
      along M (Filtration.push E u ⟨n+1⟩) (rn ranks (n+1)) =
    along M (Filtration.push E u ⟨n⟩) (rn ranks (n+1)) ≫
      along M (grow E S (OrderedSmash.leNext n)) (rn ranks (n+1)) :=
  along_square M (grow E P (OrderedSmash.leNext n)) (Filtration.push E u ⟨n+1⟩) (Filtration.push E u ⟨n⟩) (grow E S (OrderedSmash.leNext n)) rfl (pres M E X S (n+1))

/-- A common diagram before passing from the actual free rank cells to
the rank spectra. Both downward arrows use the inverse to the presented tail. -/
def cells (P Q : Base B) : Spans.Chain Sp.{0} Spans.O where
  node n := tens D (cell M (pn E P n) (rn ranks n)) (cell M (pn E Q n) (rn ranks n))
  edge n := tens D (cell M (pn E P n) (rn ranks (n+1))) (cell M (pn E Q n) (rn ranks (n+1)))
  back n := tm D (lower M (pres M E X P n) (incRank M E X n))
    (lower M (pres M E X Q n) (incRank M E X n))
  forth n := tm D (along M (grow E P (OrderedSmash.leNext n)) _)
    (along M (grow E Q (OrderedSmash.leNext n)) _)
  weak n := tm_weak D (lower_weak M _ _) (lower_weak M _ _)

def cellsMap (u : Over P S) (v : Over Q U) : cells M D E X P Q ⟶ cells M D E X S U where
  node n := tm D (along M (Filtration.push E u ⟨n⟩) _) (along M (Filtration.push E v ⟨n⟩) _)
  edge n := tm D (along M (Filtration.push E u ⟨n⟩) _) (along M (Filtration.push E v ⟨n⟩) _)
  back n := by
    dsimp only [cells]
    rw [tm_comp,tm_comp,lower_natural M _ (pres M E X P n) (pres M E X S n),
      lower_natural M _ (pres M E X Q n) (pres M E X U n)]
  forth n := by
    dsimp only [cells]
    rw [tm_comp,tm_comp,grow_push M E X u,grow_push M E X v]

def legs (P Q : Base B) : cells M D E X P Q ⟶ src M canonical D E P Q where
  node n := tm D (leg M (pn E P n) (rn ranks n)) (leg M (pn E Q n) (rn ranks n))
  edge n := tm D (leg M (pn E P n) (rn ranks (n+1))) (leg M (pn E Q n) (rn ranks (n+1)))
  back n := by
    dsimp only [cells,src]
    rw [Category.comp_id,tm_comp,lower_leg,lower_leg]
  forth n := by
    change tm D _ _ ≫ tm D _ _ = tm D _ _ ≫
      tm D (M.map (grow E P (OrderedSmash.leNext n))) (M.map (grow E Q (OrderedSmash.leNext n)))
    rw [tm_comp,tm_comp,along_leg,along_leg]

theorem legs_weak (P Q : Base B) : Spans.pointwise Spans.O (legs M D E X P Q) :=
  ⟨fun n => tm_weak D (baseLeg_weak M (pres M E X P n)) (baseLeg_weak M (pres M E X Q n)),
   fun n => tm_weak D (baseLeg_weak M ((pres M E X P n).later (incRank M E X n)))
     (baseLeg_weak M ((pres M E X Q n).later (incRank M E X n)))⟩

theorem legs_natural (u : Over P S) (v : Over Q U) :
    cellsMap M D E X u v ≫ legs M D E X S U =
      legs M D E X P Q ≫ srcMap M canonical D E u v := by
  apply Spans.Hom.ext <;> funext n
  · change tm D (along M (Filtration.push E u ⟨n⟩) (rn ranks n)) (along M (Filtration.push E v ⟨n⟩) (rn ranks n)) ≫
      tm D (leg M _ _) (leg M _ _) = tm D (leg M _ _) (leg M _ _) ≫
        tm D (M.map (Filtration.push E u ⟨n⟩)) (M.map (Filtration.push E v ⟨n⟩))
    rw [tm_comp,tm_comp,along_leg,along_leg]
  · change tm D (along M (Filtration.push E u ⟨n⟩) (rn ranks (n+1))) (along M (Filtration.push E v ⟨n⟩) (rn ranks (n+1))) ≫
      tm D (leg M _ _) (leg M _ _) = tm D (leg M _ _) (leg M _ _) ≫
        tm D (M.map (Filtration.push E u ⟨n⟩)) (M.map (Filtration.push E v ⟨n⟩))
    rw [tm_comp,tm_comp,along_leg,along_leg]

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointTopology.Homotopy
open Block ThomLevels Filtration EnrichedSpec Enriched Generator
open _root_.IndexGeometry.TOP05.Convolution
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {B : BU} (M : Realization B) (D : DayModel)
variable {P Q S U : Base B} {r : ℕ} {Y Z : Seq.{0}}

abbrev plain (P : Base B) (r : ℕ) := Enriched.F (rankSpace M P r) (2*r)
abbrev reduce (Y : Seq.{0}) : derived.obj Y ⟶ prolongFunctor.obj Y :=
  prolongFunctor.map (projection.app Y)

def dayCell (b : OrderedSmash.FreePair M P Q r Y) :
    letI := D.tensor
    plain M P r ⊗ plain M Q r ≅ prolongFunctor.obj Y :=
  letI := D.tensor
  (dayIn (D.d (plain M P r) (plain M Q r)) (Nat.mul_add 2 r r).symm).symm ≪≫
    prolongFreeIso b.free

def comparisonAt (b : OrderedSmash.FreePair M P Q r Y) :
    tens D (Cell.cell M P r) (Cell.cell M Q r) ⟶ prolongFunctor.obj Y :=
  letI := D.tensor
  (Cell.left (2*r) (rankSpace M P r) ⊗ₘ Cell.left (2*r) (rankSpace M Q r)) ≫
    (dayCell M D b).hom

abbrev fromApprox (P : Base B) (r : ℕ) := Cell.move (K := generators M P r)
  (N := rankSpace M P r) (2*r) (project (rankSpace M P r))

abbrev onFree (P : Base B) (r : ℕ) := freeMapAt (K := generators M P r)
  (N := rankSpace M P r) (2*r) (project (rankSpace M P r))

theorem stage_reduce {K : Spaces.Objects.{0}} {n : ℕ} (c : liftsTrivial K)
    (a : BasedMap K.val (Y.obj.stage n)) (x : K.val) :
    (stage (Y := Y) c a ≫ reduce Y).level n (gen n K x) =
      (kanAdjunction.unit.app Y).hom.level n (a x) := by
  change (reduce Y).level n ((stage (Y := Y) c a).level n (gen n K x)) = _
  rw [← stage_gen]
  have h := congrArg (fun f : OrthogonalComparison.replacement.obj Y ⟶
      restriction.obj (prolongFunctor.obj Y) =>
    f.hom.level n (liftStage (Y := Y) c a x)) (kanAdjunction.unit.naturality (projection.app Y))
  exact h.symm.trans (congrArg ((kanAdjunction.unit.app Y).hom.level n)
    (project_liftStage (Y := Y) c a x))

theorem paired_reduce (b : OrderedSmash.FreePair M P Q r Y) :
    letI := D.tensor
    paired M D b ≫ reduce Y = (onFree M P r ⊗ₘ onFree M Q r) ≫ (dayCell M D b).hom := by
  letI := D.tensor
  let e := (Nat.mul_add 2 r r).symm
  let d := D.d (freeAt M P r) (freeAt M Q r)
  let d' := D.d (plain M P r) (plain M Q r)
  let c := smashCofibrant (Generator.cofibrant (rankSpace M P r))
    (Generator.cofibrant (rankSpace M Q r))
  let f := stage (Y := Y) (n := 2*(r+r)) c (pairLift M b)
  change ((dayIn d e).inv ≫ f) ≫ reduce Y =
    (onFree M P r ⊗ₘ onFree M Q r) ≫ (dayIn d' e).inv ≫ (prolongFreeIso b.free).hom
  rw [Category.assoc]
  apply (Iso.inv_comp_eq _).mpr
  rw [← Category.assoc,dayIn_natural d d' e (project (rankSpace M P r))
    (project (rankSpace M Q r)) _ (D.maps (onFree M P r) (onFree M Q r)),
    Category.assoc,Iso.hom_inv_id_assoc]
  apply (freeEquiv (a := 2*(r+r)) (K := genPair M P Q r) (X := prolongFunctor.obj Y)).injective
  apply BasedMap.ext
  intro x
  exact (stage_reduce (Y := Y) (n := 2*(r+r)) c (pairLift M b) x).trans
    (prolongFreeIso_gen b.free (smashMap (project (rankSpace M P r))
      (project (rankSpace M Q r)) x)).symm

abbrev liftPair (P Q : Base B) (r : ℕ) :=
  letI := D.tensor
  Cell.left (2*r) (generators M P r) ⊗ₘ Cell.left (2*r) (generators M Q r)

theorem projected (b : OrderedSmash.FreePair M P Q r Y) :
    tm D (fromApprox M P r) (fromApprox M Q r) ≫ comparisonAt M D b =
      liftPair M D P Q r ≫ paired M D b ≫ reduce Y := by
  letI := D.tensor
  rw [paired_reduce]
  unfold comparisonAt liftPair tm
  rw [← Category.assoc,← Category.assoc,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  unfold onFree fromApprox
  rw [Cell.left_natural,Cell.left_natural]

theorem project_inputs (P Q : Base B) (r : ℕ) :
    letI := D.tensor
    orthQ.map (liftPair M D P Q r) ≫ orthQ.map (input M P r ⊗ₘ input M Q r) =
      orthQ.map (tm D (fromApprox M P r) (fromApprox M Q r)) ≫
        orthQ.map (tm D (Cell.leg M P r) (Cell.leg M Q r)) := by
  letI := D.tensor
  unfold liftPair tm
  rw [← Functor.map_comp,← Functor.map_comp,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
  apply tensorCongr D _ _ ⟨derivedCof D _,derivedCof D _,derivedCof D _,derivedCof D _⟩
  · rw [Functor.map_comp,Functor.map_comp]
    exact Cell.input_formula M P r
  · rw [Functor.map_comp,Functor.map_comp]
    exact Cell.input_formula M Q r

theorem evaluateAt (b : OrderedSmash.FreePair M P Q r Y)
    (e : orthQ.obj (tens D (M.obj P).E (M.obj Q).E) ⟶ orthQ.obj (derived.obj Y))
    (w : orthWeak (reduce Y))
    (h : orthQ.map (tm D (Cell.leg M P r) (Cell.leg M Q r)) ≫ e ≫ orthQ.map (reduce Y) =
      orthQ.map (comparisonAt M D b)) :
    letI := D.tensor
    orthQ.map (input M P r ⊗ₘ input M Q r) ≫ e = orthQ.map (paired M D b) := by
  letI := D.tensor
  have : IsIso (orthQ.map (liftPair M D P Q r)) :=
    invertedTensor D _ _ (Cell.left_weak _ (Generator.cofibrant (rankSpace M P r)))
      (Cell.left_weak _ (Generator.cofibrant (rankSpace M Q r)))
      ⟨derivedCof D _,freeAt_cof M D P r,derivedCof D _,freeAt_cof M D Q r⟩
  have : IsIso (orthQ.map (reduce Y)) := orthWeak.Q_inverts _ w
  apply (cancel_mono (orthQ.map (reduce Y))).mp
  apply (cancel_epi (orthQ.map (liftPair M D P Q r))).mp
  rw [Category.assoc,← Category.assoc,project_inputs,Category.assoc,h,
    ← Functor.map_comp,projected,Functor.map_comp,Functor.map_comp]

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open OrthogonalComparison OrthogonalSpec ConvolutionSpec Spans
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev OC := Chain Sp.{0} O

def invert {A B : OC} (f : A ⟶ B) (w : pointwise O f) : loc.obj A ≅ loc.obj B :=
  have : IsIso (loc.map f) := (pointwise O).Q_inverts f w
  asIso (loc.map f)

theorem node_map {A B : OC} (f : A ⟶ B) (n : ℕ) :
    (ev O n).map (loc.map f) = orthQ.map (f.node n) := by
  unfold ev loc
  rw [lift_map]
  rfl

/-- The two legs agree strictly on growth, and a path compares the two
ways to lower. Its evaluations must induce the same map after localization. -/
structure Slide (A B : OC) where
  node : ∀ n, A.node n ⟶ B.node n
  edge : ∀ n, A.edge n ⟶ B.edge n
  wn : ∀ n, O (node n)
  we : ∀ n, O (edge n)
  path : OC
  start : ∀ n, path.node n ⟶ B.node n
  finish : ∀ n, path.node n ⟶ B.node n
  same : ∀ n, orthQ.map (start n) = orthQ.map (finish n)
  ws : ∀ n, O (start n)
  wf : ∀ n, O (finish n)
  leg : ∀ n, path.edge n ⟶ A.edge n
  wl : ∀ n, O (leg n)
  lower : ∀ n, path.back n ≫ start n = leg n ≫ A.back n ≫ node n
  upper : ∀ n, path.forth n ≫ start (n+1) = leg n ≫ A.forth n ≫ node (n+1)
  lower' : ∀ n, path.back n ≫ finish n = (leg n ≫ edge n) ≫ B.back n
  upper' : ∀ n, path.forth n ≫ finish (n+1) = (leg n ≫ edge n) ≫ B.forth n

namespace Slide
variable {A B A' B' : OC} (C : Slide A B) (D : Slide A' B')

theorem compO {X Y Z : Sp.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} (h : O f) (k : O g) : O (f ≫ g) := by
  intro j
  let F := restriction ⋙ Sequential.stableGroupFunctor j
  have : IsIso (F.map f) := h j
  have : IsIso (F.map g) := k j
  change IsIso (F.map (f ≫ g))
  rw [Functor.map_comp]
  infer_instance

def middle : OC where
  node := B.node
  edge := A.edge
  back n := A.back n ≫ C.node n
  forth n := A.forth n ≫ C.node (n+1)
  weak n := compO (A.weak n) (C.wn n)

def enter : A ⟶ C.middle :=
  ⟨C.node,fun _ => 𝟙 _,fun _ => (Category.id_comp _).symm,fun _ => (Category.id_comp _).symm⟩

def left : C.path ⟶ C.middle := ⟨C.start,C.leg,C.lower,C.upper⟩
def right : C.path ⟶ B := ⟨C.finish,fun n => C.leg n ≫ C.edge n,C.lower',C.upper'⟩

def midIso := invert C.left ⟨C.ws,C.wl⟩

def iso : loc.obj A ≅ loc.obj B :=
  invert C.enter ⟨C.wn,fun _ => oid _⟩ ≪≫ C.midIso.symm ≪≫
    invert C.right ⟨C.wf,fun n => compO (C.wl n) (C.we n)⟩

theorem evaluates (n : ℕ) : (ev O n).map C.iso.hom = orthQ.map (C.node n) := by
  have e : (ev O n).map (loc.map C.right) = (ev O n).map C.midIso.hom := by
    change _ = (ev O n).map (loc.map C.left)
    rw [node_map,node_map]
    exact (C.same n).symm
  change (ev O n).map (loc.map C.enter ≫ C.midIso.inv ≫ loc.map C.right) = _
  rw [Functor.map_comp,Functor.map_comp,e,← Functor.map_comp,Iso.inv_hom_id,
    CategoryTheory.Functor.map_id,Category.comp_id,node_map]
  rfl

theorem natural (f : A ⟶ A') (g : B ⟶ B') (p : C.path ⟶ D.path)
    (h : ∀ n, f.node n ≫ D.node n = C.node n ≫ g.node n)
    (l : ∀ n, p.node n ≫ D.start n = C.start n ≫ g.node n)
    (m : ∀ n, p.edge n ≫ D.leg n = C.leg n ≫ f.edge n)
    (k : p ≫ D.right = C.right ≫ g) :
    loc.map f ≫ D.iso.hom = C.iso.hom ≫ loc.map g := by
  let t : C.middle ⟶ D.middle := {
    node := g.node
    edge := f.edge
    back := fun n => by
      dsimp only [middle]
      rw [Category.assoc,← h,← Category.assoc,f.back,Category.assoc]
    forth := fun n => by
      dsimp only [middle]
      rw [Category.assoc,← h,← Category.assoc,f.forth,Category.assoc] }
  have a : f ≫ D.enter = C.enter ≫ t := by
    apply Hom.ext
    · exact funext h
    · exact funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
  have b : p ≫ D.left = C.left ≫ t := Hom.ext (funext l) (funext m)
  have eq : loc.map t ≫ D.midIso.inv = C.midIso.inv ≫ loc.map p := by
    apply (cancel_epi C.midIso.hom).mp
    rw [Iso.hom_inv_id_assoc,← Category.assoc]
    change (loc.map C.left ≫ _) ≫ _ = _
    rw [← Functor.map_comp,← b,Functor.map_comp,Category.assoc]
    exact (congrArg (loc.map p ≫ ·) D.midIso.hom_inv_id).trans (Category.comp_id _)
  change loc.map f ≫ loc.map D.enter ≫ D.midIso.inv ≫ loc.map D.right =
    (loc.map C.enter ≫ C.midIso.inv ≫ loc.map C.right) ≫ loc.map g
  rw [← Category.assoc,← Functor.map_comp,a,Functor.map_comp,Category.assoc,← Category.assoc
    (loc.map t),eq,Category.assoc,← Functor.map_comp,k,Functor.map_comp]
  simp only [Category.assoc]
end Slide
end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open OrthogonalComparison OrthogonalSpec ConvolutionSpec Spans
open JointGeometry.Spectra.Specs JointTopology.Homotopy LevelModel
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Paths
variable {X Y : Sp.{0}}
abbrev path (X : Sp.{0}) := orthPower X I
abbrev eval (X : Sp.{0}) (t : I) : path X ⟶ X := (orthPowers X I).ev t

def constant (X : Sp.{0}) : X ⟶ path X :=
  ⟨fun n => liftBased (X.property.convenient n) (fun _ : I => BasedMap.id (X.val.level n))
    continuous_fst,fun _ _ => ContinuousMap.ext fun _ => rfl⟩

theorem constant_eval (X : Sp.{0}) (t : I) : constant X ≫ eval X t = 𝟙 X := by
  apply Map.ext
  funext
  rfl

theorem weak (X : Sp.{0}) : O (constant X) := by
  apply JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
  intro n
  apply HWeakLaws.ofHomotopyInverse
  let A := X.val.level n
  let _ := (powerCG (K := I) (X.property.convenient n)).1
  let _ := compactLeft I (powerSpace I A)
  let H : C(I × powerSpace I A,powerSpace I A) :=
    curryK (fun z t => value z.2 (z.1*t))
      ((valueContinuous.comp continuous_fst.snd).eval (continuous_fst.fst.mul continuous_snd))
  refine ⟨(evalBased (A := A) (0 : I)).hom,ContinuousMap.Homotopic.refl _,⟨H,?_,?_⟩⟩
  · intro x
    exact ContinuousMap.ext fun t => congrArg (value x) (zero_mul t)
  · intro x
    exact ContinuousMap.ext fun t => congrArg (value x) (one_mul t)

theorem cancel {Z : Sp.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (w : O g) (v : O (f ≫ g)) : O f := by
  intro j
  let F := restriction ⋙ Sequential.stableGroupFunctor j
  have : IsIso (F.map g) := w j
  have : IsIso (F.map f ≫ F.map g) := by rw [← Functor.map_comp]; exact v j
  exact IsIso.of_isIso_comp_right (F.map f) (F.map g)

theorem eval_weak (X : Sp.{0}) (t : I) : O (eval X t) := by
  intro j
  let F := restriction ⋙ Sequential.stableGroupFunctor j
  have : IsIso (F.map (constant X)) := weak X j
  have : IsIso (F.map (constant X) ≫ F.map (eval X t)) := by
    rw [← Functor.map_comp,constant_eval,CategoryTheory.Functor.map_id]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map (constant X)) (F.map (eval X t))

theorem eq (X : Sp.{0}) : orthQ.map (eval X 0) = orthQ.map (eval X 1) := by
  have : IsIso (orthQ.map (constant X)) := O.Q_inverts _ (weak X)
  apply (cancel_epi (orthQ.map (constant X))).mp
  rw [← Functor.map_comp,← Functor.map_comp,constant_eval,constant_eval]

def post (f : X ⟶ Y) : path X ⟶ path Y :=
  (powerTransition orthConcrete (orthPowers X I) (orthPowers Y I) f (.id I)).choose

theorem post_eval (f : X ⟶ Y) (t : I) : post f ≫ eval Y t = eval X t ≫ f :=
  (powerTransition orthConcrete (orthPowers X I) (orthPowers Y I) f (.id I)).choose_spec t

theorem post_constant (f : X ⟶ Y) : constant X ≫ post f = f ≫ constant Y := by
  apply powerUnique orthConcrete (orthPowers Y I)
  intro t
  change _ ≫ eval Y t = _ ≫ eval Y t
  rw [Category.assoc,post_eval,← Category.assoc,constant_eval,Category.id_comp,
    Category.assoc,constant_eval,Category.comp_id]
end Paths

open Paths
structure Motion (A B : OC) where
  a : ∀ n, A.node n ⟶ B.node n
  b : ∀ n, A.edge n ⟶ B.edge n
  wa : ∀ n, O (a n)
  wb : ∀ n, O (b n)
  h : ∀ n, A.edge n ⟶ path (B.node n)
  zero : ∀ n, h n ≫ eval _ 0 = A.back n ≫ a n
  one : ∀ n, h n ≫ eval _ 1 = b n ≫ B.back n
  forth : ∀ n, A.forth n ≫ a (n+1) = b n ≫ B.forth n

namespace Motion
variable {A B A' B' : OC} (C : Motion A B) (D : Motion A' B')
def track : OC where
  node n := path (B.node n)
  edge := A.edge
  back := C.h
  forth n := A.forth n ≫ C.a (n+1) ≫ constant _
  weak n := Paths.cancel _ (eval _ 0) (eval_weak _ _) (by
    rw [C.zero]
    exact Slide.compO (A.weak n) (C.wa n))

def slide : Slide A B where
  node := C.a
  edge := C.b
  wn := C.wa
  we := C.wb
  path := C.track
  start n := eval _ 0
  finish n := eval _ 1
  same _ := Paths.eq _
  ws _ := eval_weak _ _
  wf _ := eval_weak _ _
  leg _ := 𝟙 _
  wl _ := oid _
  lower n := by rw [Category.id_comp]; exact C.zero n
  upper n := by simp only [track,Category.assoc,constant_eval,Category.comp_id,Category.id_comp]
  lower' n := by rw [Category.id_comp]; exact C.one n
  upper' n := by
    simp only [track,Category.assoc,constant_eval,Category.comp_id,Category.id_comp]
    exact C.forth n

theorem natural (f : A ⟶ A') (g : B ⟶ B')
    (ha : ∀ n, f.node n ≫ D.a n = C.a n ≫ g.node n)
    (hb : ∀ n, f.edge n ≫ D.b n = C.b n ≫ g.edge n)
    (hh : ∀ n, f.edge n ≫ D.h n = C.h n ≫ post (g.node n)) :
    loc.map f ≫ D.slide.iso.hom = C.slide.iso.hom ≫ loc.map g := by
  let p : C.track ⟶ D.track := {
    node n := post (g.node n)
    edge := f.edge
    back n := (hh n).symm
    forth n := by
      dsimp only [track]
      rw [Category.assoc,Category.assoc,post_constant,← Category.assoc (C.a _),← ha,
        Category.assoc,← Category.assoc,f.forth,Category.assoc] }
  apply Slide.natural C.slide D.slide f g p ha (fun n => post_eval (g.node n) 0)
    (fun n => (Category.comp_id _).trans (Category.id_comp _).symm)
  apply Hom.ext
  · exact funext fun n => post_eval (g.node n) 1
  · funext n
    change f.edge n ≫ 𝟙 _ ≫ D.b n = (𝟙 _ ≫ C.b n) ≫ g.edge n
    rw [Category.id_comp,Category.id_comp,hb]
end Motion
end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointTopology.Homotopy
open Block ThomLevels Filtration EnrichedSpec Enriched Generator
open _root_.IndexGeometry.TOP05.Convolution
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {B : BU} (M : Realization B) (D : DayModel)
variable {P Q S U : Base B} {r : ℕ} {Y Z : Seq.{0}}

theorem reduce_natural (f : Y ⟶ Z) :
    derived.map f ≫ reduce Z = reduce Y ≫ prolongFunctor.map f := by
  change prolongFunctor.map (OrthogonalComparison.replacement.map f) ≫ _ = _
  unfold reduce
  rw [← Functor.map_comp,← Functor.map_comp,projection.naturality]
  rfl

abbrev onRank (u : Over P S) (r : ℕ) :=
  freeMapAt (K := rankSpace M P r) (N := rankSpace M S r) (2*r) (rankMap M u r)

theorem dayCell_natural (b : OrderedSmash.FreePair M P Q r Y)
    (b' : OrderedSmash.FreePair M S U r Z) (u : Over P S) (v : Over Q U)
    (f : Y ⟶ Z) (h : OrderedSmash.Acts M b b' u v f) :
    letI := D.tensor
    (onRank M u r ⊗ₘ onRank M v r) ≫ (dayCell M D b').hom =
      (dayCell M D b).hom ≫ prolongFunctor.map f := by
  letI := D.tensor
  let e := (Nat.mul_add 2 r r).symm
  let d := D.d (plain M P r) (plain M Q r)
  let d' := D.d (plain M S r) (plain M U r)
  change (onRank M u r ⊗ₘ onRank M v r) ≫ (dayIn d' e).inv ≫ (prolongFreeIso b'.free).hom =
    ((dayIn d e).inv ≫ (prolongFreeIso b.free).hom) ≫ prolongFunctor.map f
  rw [Category.assoc (dayIn d e).inv]
  symm
  apply (Iso.inv_comp_eq _).mpr
  rw [← Category.assoc,dayIn_natural d d' e (rankMap M u r) (rankMap M v r) _
    (D.maps (onRank M u r) (onRank M v r)),Category.assoc,Iso.hom_inv_id_assoc]
  apply (freeEquiv (a := 2*(r+r)) (K := Cell.rankSmash M P Q r r)
    (X := prolongFunctor.obj Z)).injective
  apply BasedMap.ext
  rintro ⟨x,y⟩
  let z := OrderedSmash.pair M P Q r x y
  change (prolongFunctor.map f).level _ ((prolongFreeIso b.free).hom.level _ (gen _ _ z)) =
    (prolongFreeIso b'.free).hom.level _ (gen _ _
      (OrderedSmash.pair M S U r (OrderedSmash.evenMap M u r x) (OrderedSmash.evenMap M v r y)))
  rw [prolongFreeIso_gen,prolongFreeIso_gen]
  exact (congrArg (fun g : Y ⟶ restriction.obj (prolongFunctor.obj Z) =>
    g.hom.level _ (b.gen z)) (kanAdjunction.unit.naturality f)).symm.trans
      (congrArg ((kanAdjunction.unit.app Z).hom.level _) (h x y))

theorem comparison_natural (b : OrderedSmash.FreePair M P Q r Y)
    (b' : OrderedSmash.FreePair M S U r Z) (u : Over P S) (v : Over Q U)
    (f : Y ⟶ Z) (h : OrderedSmash.Acts M b b' u v f) :
    tm D (Cell.along M u r) (Cell.along M v r) ≫ comparisonAt M D b' =
      comparisonAt M D b ≫ prolongFunctor.map f := by
  letI := D.tensor
  unfold comparisonAt tm Cell.along
  rw [← Category.assoc,tensorHom_comp_tensorHom,← Cell.left_natural,← Cell.left_natural,
    ← tensorHom_comp_tensorHom,Category.assoc,dayCell_natural M D b b' u v f h,Category.assoc]

variable (E : Exhaustion B) {ranks : Index → ℕ} (X : OrderedSmash M E ranks)

def StableOnPairs : Prop :=
  ∀ P Q n, orthWeak (reduce ((X.chain P Q).node n)) ∧ orthWeak (reduce ((X.chain P Q).edge n))

def FlatOnPairs : Prop :=
  ∀ P Q n, orthWeak (comparisonAt M D (X.node P Q n)) ∧
    orthWeak (comparisonAt M D (X.edge P Q n))

variable (w : StableOnPairs M E X)
include w in
theorem stableBack (P Q : Base B) (n : ℕ) : orthWeak (prolongFunctor.map ((X.chain P Q).back n)) := by
  let f := (X.chain P Q).back n
  intro j
  let G := restriction ⋙ Sequential.stableGroupFunctor j
  have : IsIso (G.map (reduce ((X.chain P Q).edge n))) := (w P Q n).2 j
  have : IsIso (G.map (reduce ((X.chain P Q).edge n)) ≫ G.map (prolongFunctor.map f)) := by
    rw [← Functor.map_comp,← reduce_natural]
    exact Slide.compO (derivedWeak f ((X.chain P Q).weak n)) (w P Q n).1 j
  exact IsIso.of_isIso_comp_left (G.map (reduce ((X.chain P Q).edge n))) (G.map (prolongFunctor.map f))

def actual (w : StableOnPairs M E X) (P Q : Base B) : OC where
  node n := prolongFunctor.obj ((X.chain P Q).node n)
  edge n := prolongFunctor.obj ((X.chain P Q).edge n)
  back n := prolongFunctor.map ((X.chain P Q).back n)
  forth n := prolongFunctor.map ((X.chain P Q).forth n)
  weak := stableBack M E X w P Q

def actualMap (u : Over P S) (v : Over Q U) : actual M E X w P Q ⟶ actual M E X w S U where
  node n := prolongFunctor.map ((X.map u v).node n)
  edge n := prolongFunctor.map ((X.map u v).edge n)
  back n := by dsimp only [actual]; rw [← Functor.map_comp,← Functor.map_comp,(X.map u v).back]
  forth n := by dsimp only [actual]; rw [← Functor.map_comp,← Functor.map_comp,(X.map u v).forth]

def reduction (P Q : Base B) :
    (Spans.action derived canonical.weak).obj (X.chain P Q) ⟶ actual M E X w P Q :=
  ⟨fun _ => reduce _,fun _ => reduce _,fun _ => reduce_natural _,fun _ => reduce_natural _⟩

theorem reduction_natural (u : Over P S) (v : Over Q U) :
    (Spans.action derived canonical.weak).map (X.map u v) ≫ reduction M E X w S U =
      reduction M E X w P Q ≫ actualMap M E X w u v :=
  Spans.Hom.ext (funext fun n => reduce_natural ((X.map u v).node n))
    (funext fun n => reduce_natural ((X.map u v).edge n))

structure Lowering where
  path : ∀ P Q n, (cells M D E X P Q).edge n ⟶ Paths.path (prolongFunctor.obj ((X.chain P Q).node n))
  zero : ∀ P Q n, path P Q n ≫ Paths.eval _ 0 =
    (cells M D E X P Q).back n ≫ comparisonAt M D (X.node P Q n)
  one : ∀ P Q n, path P Q n ≫ Paths.eval _ 1 =
    comparisonAt M D (X.edge P Q n) ≫ prolongFunctor.map ((X.chain P Q).back n)
  natural : ∀ {P Q S U} (u : Over P S) (v : Over Q U) n,
    (cellsMap M D E X u v).edge n ≫ path S U n =
      path P Q n ≫ Paths.post (prolongFunctor.map ((X.map u v).node n))

variable (a : FlatOnPairs M D E X) (l : Lowering M D E X)
include a l in
def motion (P Q : Base B) : Motion (cells M D E X P Q) (actual M E X w P Q) where
  a n := comparisonAt M D (X.node P Q n)
  b n := comparisonAt M D (X.edge P Q n)
  wa n := (a P Q n).1
  wb n := (a P Q n).2
  h := l.path P Q
  zero := l.zero P Q
  one := l.one P Q
  forth n := comparison_natural M D _ _ _ _ _ (X.forth P Q n)

def inIso (P Q : Base B) := invert (legs M D E X P Q) (legs_weak M D E X P Q)
def outIso (P Q : Base B) := invert (reduction M E X w P Q)
  ⟨fun n => (w P Q n).1,fun n => (w P Q n).2⟩

def spanIso (P Q : Base B) :=
  (inIso M D E X P Q).symm ≪≫ (motion M D E X w a l P Q).slide.iso ≪≫
    (outIso M E X w P Q).symm

theorem span_square (P Q : Base B) :
    loc.map (legs M D E X P Q) ≫ (spanIso M D E X w a l P Q).hom ≫
      loc.map (reduction M E X w P Q) = (motion M D E X w a l P Q).slide.iso.hom := by
  change (inIso M D E X P Q).hom ≫ ((inIso M D E X P Q).inv ≫ _ ≫
    (outIso M E X w P Q).inv) ≫ (outIso M E X w P Q).hom = _
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,Iso.hom_inv_id_assoc]

theorem span_natural (u : Over P S) (v : Over Q U) :
    loc.map (srcMap M canonical D E u v) ≫ (spanIso M D E X w a l S U).hom =
      (spanIso M D E X w a l P Q).hom ≫ loc.map ((Spans.action derived canonical.weak).map
        (X.map u v)) := by
  have : IsIso (loc.map (legs M D E X P Q)) := (Spans.pointwise Spans.O).Q_inverts _
    (legs_weak M D E X P Q)
  have : IsIso (loc.map (reduction M E X w S U)) := (Spans.pointwise Spans.O).Q_inverts _
    ⟨fun n => (w S U n).1,fun n => (w S U n).2⟩
  apply (cancel_epi (loc.map (legs M D E X P Q))).mp
  apply (cancel_mono (loc.map (reduction M E X w S U))).mp
  have eq := Motion.natural (motion M D E X w a l P Q) (motion M D E X w a l S U)
    (cellsMap M D E X u v) (actualMap M E X w u v)
    (fun n => comparison_natural M D _ _ _ _ _ (X.onNode u v n))
    (fun n => comparison_natural M D _ _ _ _ _ (X.onEdge u v n))
    (fun n => l.natural u v n)
  rw [← Category.assoc,← Functor.map_comp,← legs_natural,Functor.map_comp]
  simp only [Category.assoc]
  rw [span_square,← Functor.map_comp,reduction_natural,Functor.map_comp,
    ← Category.assoc (spanIso M D E X w a l P Q).hom,← Category.assoc,span_square,eq]

def ofLowering : Concrete M D E X where
  iso := spanIso M D E X w a l
  natural := span_natural M D E X w a l
  formula P Q n := by
    apply evaluateAt M D (X.node P Q n) _ (w P Q n).1
    have h := congrArg (Spans.ev Spans.O n).map (span_square M D E X w a l P Q)
    rw [Functor.map_comp,Functor.map_comp,node_map,node_map,Slide.evaluates] at h
    exact h

theorem ofModels
    (h : ∀ {B : BU} (_ : BottSystem B) (M : Realization B), M.Invariance →
      ∀ D : DayModel, (letI := D.tensor; MonoidalClosed Sp.{0}) →
      ∀ (E : Exhaustion B) (r : Index → ℕ) (X : OrderedSmash M E r),
        StableOnPairs M E X ∧ FlatOnPairs M D E X ∧ Nonempty (Lowering M D E X)) :
    result := by
  refine ⟨canonical,?_⟩
  intro B F M w
  refine ⟨chosenInput M,?_⟩
  intro D closed E r X
  obtain ⟨p,q,⟨l⟩⟩ := h F M w D closed E r X
  exact ⟨Concrete.toComparison M D E X (ofLowering M D E X p q l)⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open OrthogonalComparison OrthogonalSpec ConvolutionSpec Enriched EnrichedSpec
open JointGeometry.Spectra.Specs JointTopology.Homotopy LevelModel
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K N : Spaces.Objects.{0}} {m : ℕ} {A B : Sp.{0}}

def rotate (p : C(I,OrthogonalSpec.J m m)) (f : Enriched.F K m ⟶ A) : Enriched.F K m ⟶ Paths.path A :=
  let a := (f.level m).comp (generator K m)
  let b := fun t => (⟨⟨fun x => A.val.act (p t) (a x),
    (A.property.continuous m m).comp (continuous_const.prodMk a.hom.continuous)⟩,by
      change A.val.act (p t) (a K.val.point) = _
      rw [a.point_eq,A.property.based]⟩ : BasedMap K.val (A.val.level m))
  freeLift (X := Paths.path A) (liftBased K.property b
    ((A.property.continuous m m).comp ((p.continuous.comp continuous_snd).prodMk
      (a.hom.continuous.comp continuous_fst))))

theorem rotate_eval (p : C(I,OrthogonalSpec.J m m)) (f : Enriched.F K m ⟶ A) (t : I) (x : K.val) :
    (rotate p f ≫ Paths.eval A t).level m (gen m K x) =
      A.val.act (p t) (f.level m (gen m K x)) := by
  change (Paths.eval A t).level m ((Paths.path A).val.act (unit m) _) = _
  rw [(Paths.path A).property.identity]
  rfl

theorem rotate_start (p : C(I,OrthogonalSpec.J m m)) (hp : p 0 = unit m) (f : Enriched.F K m ⟶ A) :
    rotate p f ≫ Paths.eval A 0 = f := by
  apply (freeEquiv (K := K) (a := m) (X := A)).injective
  apply BasedMap.ext
  intro x
  exact (rotate_eval p f 0 x).trans (by rw [hp,A.property.identity]; rfl)

theorem rotate_natural (p : C(I,OrthogonalSpec.J m m)) (f : Enriched.F K m ⟶ A)
    (g : Enriched.F N m ⟶ B) (u : BasedMap K.val N.val) (v : A ⟶ B)
    (h : (freeFunctor m).map (X := K) (Y := N) u ≫ g = f ≫ v) :
    (freeFunctor m).map (X := K) (Y := N) u ≫ rotate p g = rotate p f ≫ Paths.post v := by
  apply powerUnique orthConcrete (orthPowers B I)
  intro t
  change _ ≫ Paths.eval B t = _ ≫ Paths.eval B t
  rw [Category.assoc,Category.assoc,Paths.post_eval,← Category.assoc (rotate p f)]
  apply (freeEquiv (K := K) (a := m) (X := B)).injective
  apply BasedMap.ext
  intro x
  change (rotate p g ≫ Paths.eval B t).level m (gen m N (u x)) =
    v.level m ((rotate p f ≫ Paths.eval A t).level m (gen m K x))
  rw [rotate_eval,rotate_eval,v.natural]
  exact congrArg (B.val.act (p t)) (congrArg (fun k : Enriched.F K m ⟶ B =>
    k.level m (gen m K x)) h)
end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Generator.Cell
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Block ThomLevels
open JointGeometry.Spectra.Specs JointTopology.Homotopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {B : BU} (M : Realization B) {P : Base B} {r : ℕ}

theorem leg_unit (P : Base B) (r : ℕ) (x : level P M.A r) :
    (leg M P r).hom.level _ (unitAt _ (rankSpace M P r) x) =
      OrderedSmash.castSpace ((M.obj P).stages r).1.symm x := by
  unfold leg
  rw [extend_apply]
  rfl

theorem lower_raised (hp : Presented P r) (k : ℕ) (t : Times) (x : level P M.A r) :
    (lower M hp (Nat.le_add_right r k)).hom.level _
      (unitAt _ (rankSpace M P (r+k)) (raiseBy (M.obj P) r t x k)) =
    OrderedSmash.up (cell M P r) r t (unitAt _ (rankSpace M P r) x) k := by
  obtain ⟨_,h,_⟩ := leg_tail M hp (Nat.le_add_right r k)
  apply h.injective
  have e := congrArg (fun f : cell M P (r+k) ⟶ (M.obj P).E =>
    f.hom.level _ (unitAt _ (rankSpace M P (r+k)) (raiseBy (M.obj P) r t x k)))
    (lower_leg M hp (Nat.le_add_right r k))
  refine e.trans ?_
  rw [leg_unit,OrderedSmash.map_up,leg_unit,OrderedSmash.up_stage]
end IndexGeometry.TOP05.ThomFunctor.Exterior.Generator.Cell

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointTopology.Homotopy
open Block ThomLevels Filtration EnrichedSpec Enriched Generator
open _root_.IndexGeometry.TOP05.Convolution
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {B : BU} (M : Realization B) (D : DayModel)
variable {P Q S U : Base B} {r s : ℕ} {Y Z : Seq.{0}}

abbrev raw (P Q : Base B) (r : ℕ) := Enriched.F (Cell.rankSmash M P Q r r) (2*(r+r))

def entry (P Q : Base B) (r : ℕ) : letI := D.tensor
    raw M P Q r ≅ plain M P r ⊗ plain M Q r :=
  letI := D.tensor
  dayIn (D.d (plain M P r) (plain M Q r)) (Nat.mul_add 2 r r).symm

def top (P Q : Base B) (r : ℕ) : tens D (Cell.cell M P r) (Cell.cell M Q r) ⟶ raw M P Q r :=
  letI := D.tensor
  (Cell.left (2*r) (rankSpace M P r) ⊗ₘ Cell.left (2*r) (rankSpace M Q r)) ≫
    (entry M D P Q r).inv

def act (u : Over P S) (v : Over Q U) (r : ℕ) : raw M P Q r ⟶ raw M S U r :=
  freeMapAt (K := Cell.rankSmash M P Q r r) (N := Cell.rankSmash M S U r r)
    (2*(r+r)) (smashMap (rankMap M u r) (rankMap M v r))

theorem entry_nat (u : Over P S) (v : Over Q U) (r : ℕ) :
    letI := D.tensor
    (entry M D P Q r).hom ≫ (onRank M u r ⊗ₘ onRank M v r) =
      act M u v r ≫ (entry M D S U r).hom :=
  by
    letI := D.tensor
    exact dayIn_natural (D.d (plain M P r) (plain M Q r)) (D.d (plain M S r) (plain M U r))
      (Nat.mul_add 2 r r).symm (rankMap M u r) (rankMap M v r)
      (onRank M u r ⊗ₘ onRank M v r) (D.maps (onRank M u r) (onRank M v r))

theorem top_nat (u : Over P S) (v : Over Q U) (r : ℕ) :
    tm D (Cell.along M u r) (Cell.along M v r) ≫ top M D S U r =
      top M D P Q r ≫ act M u v r := by
  letI := D.tensor
  unfold top tm Cell.along
  rw [← Category.assoc,tensorHom_comp_tensorHom,← Cell.left_natural,← Cell.left_natural,
    ← tensorHom_comp_tensorHom,Category.assoc,Category.assoc]
  congr 1
  apply (Iso.eq_inv_comp _).mpr
  rw [← Category.assoc,entry_nat M D u v,Category.assoc,Iso.hom_inv_id,Category.comp_id]

def down (hp : Presented P r) (h : r ≤ s) : plain M P s ⟶ plain M P r :=
  (Cell.freeIso (2*s) (rankSpace M P s)).hom ≫ prolongFunctor.map (Cell.lower M hp h) ≫
    (Cell.freeIso (2*r) (rankSpace M P r)).inv

theorem down_nat (hp : Presented P r) (hs : Presented S r) (u : Over P S) (h : r ≤ s) :
    onRank M u s ≫ down M hs h = down M hp h ≫ onRank M u r := by
  have e (k : ℕ) : onRank M u k ≫ (Cell.freeIso (2*k) (rankSpace M S k)).hom =
      (Cell.freeIso (2*k) (rankSpace M P k)).hom ≫ prolongFunctor.map (Cell.along M u k) :=
    (Cell.freeIso_natural (K := rankSpace M P k) (N := rankSpace M S k) (2*k)
      (rankMap M u k)).symm
  apply (cancel_mono (Cell.freeIso (2*r) (rankSpace M S r)).hom).mp
  unfold down
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,e,Iso.inv_hom_id_assoc]
  rw [← Category.assoc,e,Category.assoc,← Functor.map_comp,← Functor.map_comp,Cell.lower_natural M u hp hs]

theorem down_left (hp : Presented P r) (h : r ≤ s) :
    derived.map (Cell.lower M hp h) ≫ Cell.left (2*r) (rankSpace M P r) =
      Cell.left (2*s) (rankSpace M P s) ≫ down M hp h := by
  unfold Cell.left down
  rw [Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,reduce_natural,Category.assoc]

def moveDown (hp : Presented P r) (hq : Presented Q r) (h : r ≤ s)
    (b : OrderedSmash.FreePair M P Q r Y) : raw M P Q s ⟶ prolongFunctor.obj Y :=
  letI := D.tensor
  (entry M D P Q s).hom ≫ (down M hp h ⊗ₘ down M hq h) ≫ (dayCell M D b).hom

theorem moveDown_nat (hp : Presented P r) (hq : Presented Q r)
    (hs : Presented S r) (hu : Presented U r) (h : r ≤ s)
    (b : OrderedSmash.FreePair M P Q r Y) (b' : OrderedSmash.FreePair M S U r Z)
    (u : Over P S) (v : Over Q U) (f : Y ⟶ Z) (hf : OrderedSmash.Acts M b b' u v f) :
    act M u v s ≫ moveDown M D hs hu h b' =
      moveDown M D hp hq h b ≫ prolongFunctor.map f := by
  letI := D.tensor
  unfold moveDown
  rw [← Category.assoc,← entry_nat,Category.assoc,← Category.assoc (onRank M u s ⊗ₘ _),
    tensorHom_comp_tensorHom,down_nat M hp hs,down_nat M hq hu,← tensorHom_comp_tensorHom,
    Category.assoc,dayCell_natural M D b b' u v f hf]
  simp only [Category.assoc]

theorem top_moveDown (hp : Presented P r) (hq : Presented Q r) (h : r ≤ s)
    (b : OrderedSmash.FreePair M P Q r Y) :
    top M D P Q s ≫ moveDown M D hp hq h b =
      tm D (Cell.lower M hp h) (Cell.lower M hq h) ≫ comparisonAt M D b := by
  letI := D.tensor
  unfold top moveDown tm comparisonAt
  rw [Category.assoc,Iso.inv_hom_id_assoc,← Category.assoc,← Category.assoc,
    tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,down_left,down_left]

theorem top_free (b : OrderedSmash.FreePair M P Q r Y) :
    top M D P Q r ≫ (prolongFreeIso b.free).hom = comparisonAt M D b := by
  letI := D.tensor
  unfold top
  rw [Category.assoc]
  rfl
end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointTopology.Homotopy
open Block ThomLevels Filtration EnrichedSpec Enriched Generator
open _root_.IndexGeometry.TOP05.Convolution
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {B : BU} (M : Realization B) (D : DayModel)
variable {P Q S U : Base B} {r s : ℕ} {Y Z : Seq.{0}}

abbrev rise (A : Sp.{0}) (r : ℕ) (t : Times) (x : A.val.level (2*r)) (k : ℕ) :=
  OrderedSmash.up (restriction.obj A) r t x k

theorem down_gen (hp : Presented P r) (k : ℕ) (t : Times) (x : level P M.A r) :
    (down M hp (Nat.le_add_right r k)).level _ (gen _ (rankSpace M P (r+k))
      (raiseBy (M.obj P) r t x k)) =
    rise (plain M P r) r t (gen _ (rankSpace M P r) x) k := by
  let i := Cell.freeIso (2*r) (rankSpace M P r)
  let j := Cell.freeIso (2*(r+k)) (rankSpace M P (r+k))
  let l := Cell.lower M hp (Nat.le_add_right r k)
  let z := raiseBy (M.obj P) r t x k
  let y := gen (2*r) (rankSpace M P r) x
  let w := gen (2*(r+k)) (rankSpace M P (r+k)) z
  have inj : Function.Injective (i.hom.level (2*(r+k))) := by
    intro a b h
    have e (c : (plain M P r).val.level (2*(r+k))) :
        i.inv.level _ (i.hom.level _ c) = c :=
      congrArg (fun f : plain M P r ⟶ plain M P r => f.level _ c) i.hom_inv_id
    exact (e a).symm.trans ((congrArg (i.inv.level _) h).trans (e b))
  apply inj
  have e : down M hp (Nat.le_add_right r k) ≫ i.hom = j.hom ≫ prolongFunctor.map l := by
    unfold down
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  refine (congrArg (fun f : plain M P (r+k) ⟶ prolongFunctor.obj (Cell.cell M P r) =>
    f.level _ w) e).trans ?_
  change (prolongFunctor.map l).level _ (j.hom.level _ w) =
    (restriction.map i.hom).hom.level _
      (OrderedSmash.up (restriction.obj (plain M P r)) r t y k)
  rw [OrderedSmash.map_up]
  have a := congrArg (fun f : Cell.cell M P (r+k) ⟶ restriction.obj
    (prolongFunctor.obj (Cell.cell M P r)) => f.hom.level _
      (Cell.unitAt _ (rankSpace M P (r+k)) z)) (kanAdjunction.unit.naturality l)
  rw [show j.hom.level _ w = _ from prolongFreeIso_gen (Cell.free (2*(r+k)) (rankSpace M P (r+k))) z]
  refine a.symm.trans ?_
  change (kanAdjunction.unit.app (Cell.cell M P r)).hom.level _
    (l.hom.level _ (Cell.unitAt _ (rankSpace M P (r+k)) z)) =
    OrderedSmash.up _ _ _ (i.hom.level _ y) _
  unfold l z
  rw [Cell.lower_raised]
  refine (OrderedSmash.map_up (kanAdjunction.unit.app (Cell.cell M P r)) r t (Cell.unitAt (2*r) (rankSpace M P r) x) k).trans ?_
  exact congrArg (fun a => OrderedSmash.up (restriction.obj (prolongFunctor.obj (Cell.cell M P r))) r t a k)
    (prolongFreeIso_gen (Cell.free (2*r) (rankSpace M P r)) x).symm

def asPair {A B T : Sp.{0}} (d : Day A B T) (r : ℕ) (x : A.val.level (2*r)) (y : B.val.level (2*r)) :
    T.val.level (2*(r+r)) :=
  OrderedSmash.castSpace (congrArg T.val.level (Nat.mul_add 2 r r).symm) (d.p _ _ x y)

theorem entry_gen (P Q : Base B) (r : ℕ) (x : level P M.A r) (y : level Q M.A r) :
    (entry M D P Q r).hom.level _ (gen _ (Cell.rankSmash M P Q r r)
      (OrderedSmash.pair M P Q r x y)) =
    asPair (D.d (plain M P r) (plain M Q r)) r (gen _ _ x) (gen _ _ y) := by
  have aux {A : Sp.{0}} {a b : ℕ} (e : a = b) (x : A.val.level a) :
      HEq (OrderedSmash.castSpace (congrArg A.val.level e) x) x := by subst b; rfl
  exact eq_of_heq ((dayIn_gen (D.d (plain M P r) (plain M Q r)) (Nat.mul_add 2 r r).symm x y).trans
    (aux (A := _) (Nat.mul_add 2 r r).symm _).symm)

theorem asPair_nat {A B T A' B' T' : Sp.{0}} (d : Day A B T) (d' : Day A' B' T')
    (f : A ⟶ A') (g : B ⟶ B') (h : T ⟶ T') (w : PushoutProductSpec.induced d d' f g h)
    (r : ℕ) (x : A.val.level (2*r)) (y : B.val.level (2*r)) :
    h.level _ (asPair d r x y) = asPair d' r (f.level _ x) (g.level _ y) := by
  unfold asPair
  exact (OrderedSmash.map_cast (restriction.map h) (Nat.mul_add 2 r r).symm _).trans
    (congrArg (OrderedSmash.castSpace (congrArg T'.val.level (Nat.mul_add 2 r r).symm)) (w _ _ x y))

abbrev degree (s : ℕ) := 2*(s+s)
def ordered (A : Sp.{0}) (r k : ℕ) (t u : Times) (x : A.val.level (degree r)) :
    A.val.level (degree (r+k)) :=
  OrderedSmash.castSpace (congrArg A.val.level (show 2*(r+r+k+k) = degree (r+k) by
    unfold degree; omega)) (rise A (r+r+k) t (rise A (r+r) u x k) k)

theorem ordered_nat (f : Y ⟶ Z) (r k : ℕ) (t u : Times) (x : Y.obj.stage (degree r)) :
    f.hom.level _ (OrderedSmash.castSpace (congrArg Y.obj.stage
      (show 2*(r+r+k+k) = degree (r+k) by unfold degree; omega))
      (OrderedSmash.up Y (r+r+k) t (OrderedSmash.up Y (r+r) u x k) k)) =
    OrderedSmash.castSpace (congrArg Z.obj.stage
      (show 2*(r+r+k+k) = degree (r+k) by unfold degree; omega))
      (OrderedSmash.up Z (r+r+k) t (OrderedSmash.up Z (r+r) u (f.hom.level _ x) k) k) := by
  rw [OrderedSmash.map_cast,OrderedSmash.map_up,OrderedSmash.map_up]
  unfold degree; omega

structure Shuffle (r s : ℕ) where
  path : C(I,OrthogonalSpec.J (degree s) (degree s))
  start : path 0 = unit _
  finish : ∀ k (e : r+k = s) (A B T : Sp.{0}) (d : Day A B T) (t u : Times)
    (x : A.val.level (2*r)) (y : B.val.level (2*r)),
    T.val.act (path 1) (OrderedSmash.castSpace (congrArg (fun i => T.val.level (degree i)) e)
      (asPair d (r+k) (rise A r t x k) (rise B r u y k))) =
    OrderedSmash.castSpace (congrArg (fun i => T.val.level (degree i)) e)
      (ordered T r k t u (asPair d r x y))

theorem dayCell_gen (b : OrderedSmash.FreePair M P Q r Y)
    (x : level P M.A r) (y : level Q M.A r) :
    (dayCell M D b).hom.level _ (asPair (D.d (plain M P r) (plain M Q r)) r (gen _ _ x) (gen _ _ y)) =
      (kanAdjunction.unit.app Y).hom.level _ (b.gen (OrderedSmash.pair M P Q r x y)) := by
  rw [← entry_gen]
  have e : (entry M D P Q r).hom ≫ (dayCell M D b).hom = (prolongFreeIso b.free).hom :=
    Iso.hom_inv_id_assoc _ _
  exact (congrArg (fun f : raw M P Q r ⟶ prolongFunctor.obj Y =>
    f.level _ (gen _ (Cell.rankSmash M P Q r r) (OrderedSmash.pair M P Q r x y))) e).trans
    (prolongFreeIso_gen b.free _)

theorem turn_end (hp : Presented P r) (hq : Presented Q r) (h : r ≤ s) (p : Shuffle r s)
    (b : OrderedSmash.FreePair M P Q r Y) (c : OrderedSmash.FreePair M P Q s Z)
    (f : Z ⟶ Y) (hf : OrderedSmash.Back M b c f) :
    rotate p.path (moveDown M D hp hq h b) ≫ Paths.eval _ 1 =
      (prolongFreeIso c.free).hom ≫ prolongFunctor.map f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  apply (freeEquiv (K := Cell.rankSmash M P Q (r+k) (r+k)) (a := degree (r+k))
    (X := prolongFunctor.obj Y)).injective
  apply BasedMap.ext
  rintro ⟨x,y⟩
  obtain ⟨t,x,rfl⟩ := raiseOnto (M.obj P) hp k x
  obtain ⟨u,y,rfl⟩ := raiseOnto (M.obj Q) hq k y
  letI := D.tensor
  let z := OrderedSmash.pair M P Q (r+k) (raiseBy (M.obj P) r t x k) (raiseBy (M.obj Q) r u y k)
  let d := D.d (plain M P r) (plain M Q r)
  let g := (dayCell M D b).hom
  let a := gen (2*r) (rankSpace M P r) x
  let a' := gen (2*r) (rankSpace M Q r) y
  refine (rotate_eval p.path (moveDown M D hp hq h b) 1 z).trans ?_
  have e : (moveDown M D hp hq h b).level _ (gen _ _ z) =
      g.level _ (asPair d (r+k) (rise (plain M P r) r t a k) (rise (plain M Q r) r u a' k)) := by
    change g.level _ ((down M hp h ⊗ₘ down M hq h).level _
      ((entry M D P Q (r+k)).hom.level _ (gen _ _ z))) = _
    unfold z
    rw [entry_gen,asPair_nat _ d _ _ _ (D.maps _ _),down_gen,down_gen]
  have w : (plain M P r ⊗ plain M Q r).val.act (p.path 1)
      (asPair d (r+k) (rise (plain M P r) r t a k) (rise (plain M Q r) r u a' k)) =
      ordered (plain M P r ⊗ plain M Q r) r k t u (asPair d r a a') := p.finish k rfl _ _ _ d t u a a'
  rw [e,← g.natural,w]
  refine (ordered_nat (restriction.map g) r k t u (asPair d r a a')).trans ?_
  have l : (restriction.map g).hom.level _ (asPair d r a a') =
      (kanAdjunction.unit.app Y).hom.level _ (b.gen (OrderedSmash.pair M P Q r x y)) :=
    dayCell_gen M D b x y
  rw [l]
  refine (ordered_nat (kanAdjunction.unit.app Y) r k t u (b.gen (OrderedSmash.pair M P Q r x y))).symm.trans ?_
  have v := hf k rfl t u x y
  change f.hom.level _ (c.gen z) = _ at v
  refine (congrArg ((kanAdjunction.unit.app Y).hom.level _) v.symm).trans ?_
  refine (congrArg (fun j : Z ⟶ restriction.obj (prolongFunctor.obj Y) =>
    j.hom.level _ (c.gen z)) (kanAdjunction.unit.naturality f)).trans ?_
  exact congrArg ((prolongFunctor.map f).level _) (prolongFreeIso_gen c.free z).symm

variable (E : Exhaustion B) {ranks : Index → ℕ} (X : OrderedSmash M E ranks)
variable (p : ∀ n, Shuffle (rn ranks n) (rn ranks (n+1)))

def faceMove (P Q : Base B) (n : ℕ) :=
  moveDown M D (pres M E X P n) (pres M E X Q n) (incRank M E X n) (X.node P Q n)

def lowerPath (P Q : Base B) (n : ℕ) :=
  top M D (pn E P n) (pn E Q n) (rn ranks (n+1)) ≫
    rotate (p n).path (faceMove M D E X P Q n)

def lowering : Lowering M D E X where
  path := lowerPath M D E X p
  zero P Q n := by
    unfold lowerPath
    rw [Category.assoc,rotate_start _ (p n).start]
    exact top_moveDown M D (pres M E X P n) (pres M E X Q n) (incRank M E X n) (X.node P Q n)
  one P Q n := by
    unfold lowerPath faceMove
    rw [Category.assoc,turn_end M D _ _ _ (p n) _ _ _ (X.back P Q n),
      ← Category.assoc,top_free]
  natural := by
    intro P Q S U u v n
    let i := Filtration.push E u ⟨n⟩
    let j := Filtration.push E v ⟨n⟩
    let h := incRank M E X n
    have w := moveDown_nat M D (pres M E X P n) (pres M E X Q n) (pres M E X S n)
      (pres M E X U n) h (X.node P Q n) (X.node S U n) i j _ (X.onNode u v n)
    have eq := rotate_natural (p n).path (faceMove M D E X P Q n) (faceMove M D E X S U n)
      (smashMap (rankMap M i (rn ranks (n+1))) (rankMap M j (rn ranks (n+1))))
      (prolongFunctor.map ((X.map u v).node n)) w
    change tm D (Cell.along M i _) (Cell.along M j _) ≫ _ = _
    unfold lowerPath
    rw [← Category.assoc,top_nat,Category.assoc,Category.assoc]
    exact congrArg (top M D (pn E P n) (pn E Q n) (rn ranks (n+1)) ≫ ·) eq
end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange.Coordinates
open OrthogonalSpec ConvolutionSpec JointTopology.Bundles JointTopology.Bundles.Grass
open _root_.IndexGeometry.TOP05.Convolution
open scoped JointTopology.Bundles.Frames unitInterval OnePoint RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open private rot detO pair coordinates from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BStablePrincipal
variable {m n : ℕ}

def matrix (a : rotationGroup n) : V n ≃ₗᵢ[ℝ] V n :=
  let b := ((coordinates n).trans a.val.val).trans (coordinates n).symm
  b.isometryOfInner fun x y => (pair (b x) (b y)).symm.trans
    ((a.val.property x.ofLp y.ofLp).trans (pair x y))

def point (a : rotationGroup n) : Total n n :=
  ⟨(matrix a).toLinearIsometry,0,by simp⟩

theorem point_cont : Continuous (point (n := n)) := by
  apply continuous_induced_rng.mpr
  refine Continuous.prodMk (continuous_pi fun x => ?_) continuous_const
  have h : Continuous fun g : Frames.GeneralLinear ℝ n => LinearMap.toMatrix' g.toLinearMap :=
    continuous_induced_dom
  have c : Continuous fun g : rotationGroup n => LinearMap.toMatrix' g.val.val.toLinearMap :=
    h.comp (continuous_subtype_val.comp continuous_subtype_val)
  have t := c.matrix_mulVec (continuous_const (y := x.ofLp))
  simp only [LinearMap.toMatrix'_mulVec] at t
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp t

def permute (p : Equiv.Perm (Fin n)) : V n ≃ₗᵢ[ℝ] V n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p.symm

theorem det (p : Equiv.Perm (Fin n)) (h : p.sign = 1) : detO (permute p) = 1 := by
  change LinearEquiv.det (permute p).toLinearEquiv = _
  rw [← LinearEquiv.det_conj _ (coordinates n)]
  apply Units.ext
  rw [LinearEquiv.coe_det,← LinearMap.det_toMatrix']
  have e : LinearMap.toMatrix' ((((coordinates n).symm.trans
      (permute p).toLinearEquiv).trans (coordinates n)).toLinearMap) =
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix p id := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change (Pi.single j 1 : Fin n → ℝ) (p i) = (1 : Matrix (Fin n) (Fin n) ℝ) (p i) j
    simp [Matrix.one_apply,Pi.single_apply]
  rw [e,Matrix.det_permute,h,Matrix.det_one]
  simp

theorem path_perm (p : Equiv.Perm (Fin n)) (h : p.sign = 1) :
    ∃ c : C(I,OrthogonalSpec.J n n), c 0 = unit n ∧ ∀ x, sends (c 1) x (permute p x) := by
  by_cases hn : 1 < n
  · letI := StablePrincipal.rotationConnected hn
    obtain ⟨q⟩ := PathConnectedSpace.joined (1 : rotationGroup n) (rot _ (det p h))
    refine ⟨⟨fun t => OnePoint.some (point (q t)),
      OnePoint.continuous_coe.comp (point_cont.comp q.continuous)⟩,?_,?_⟩
    · change OnePoint.some (point (q 0)) = _
      rw [q.source]
      rfl
    · intro x
      change sends (OnePoint.some (point (q 1))) x _
      rw [q.target]
      exact ⟨_,rfl,zero_add _⟩
  · refine ⟨.const _ (unit n),rfl,fun x => ?_⟩
    have e : permute p x = x := by
      ext i
      change x (p i) = x i
      exact congrArg x (Fin.ext (by omega))
    rw [e]
    exact sUnit _

def twice (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (2*n)) :=
  let e := (finProdFinEquiv (m := n) (n := 2)).trans (finCongr (Nat.mul_comm n 2))
  e.permCongr (Equiv.prodCongrLeft (fun _ : Fin 2 => p))

theorem twice_sign (p : Equiv.Perm (Fin n)) : (twice p).sign = 1 := by
  unfold twice
  rw [Equiv.Perm.sign_permCongr,Equiv.Perm.sign_prodCongrLeft]
  simp [sq,Int.units_mul_self]

theorem twice_val (p : Equiv.Perm (Fin n)) (i : Fin (2*n)) :
    (twice p i).val = 2*(p ⟨i.val/2,by omega⟩).val + i.val%2 := by
  change i.val % 2 + 2 * (p ⟨i.val/2,_⟩).val = _
  omega
end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange.Coordinates
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange.Coordinates
open OrthogonalSpec ConvolutionSpec Block
open _root_.IndexGeometry.TOP05.Convolution
open scoped unitInterval OnePoint RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {m n : ℕ}
local notation "Arr" => OrthogonalSpec.J
abbrev Stream := ℕ → ℝ
def vec (n : ℕ) (x : Stream) : V n := WithLp.toLp 2 fun i => x i.val
def cat (n : ℕ) (x y : Stream) : Stream := fun i => if i < n then x i else y (i-n)
theorem exists_stream (v : V n) : ∃ x, vec n x = v := by
  refine ⟨fun i => if h : i < n then v ⟨i,h⟩ else 0,?_⟩
  ext i
  simp [vec]

theorem vec_join (x y : Stream) :
    joinV (vec m x) (vec n y) = vec (m+n) (cat m x y) := by
  apply (split m n).injective
  rw [joinV,LinearIsometryEquiv.apply_symm_apply]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · ext i
    change x i.val = cat m x y (i.castAdd n).val
    simp [cat,i.isLt]
  · ext i
    change y i.val = cat m x y (Fin.natAdd m i).val
    simp [cat]

def castJ (e : m = n) : Arr m n := by subst n; exact unit _
theorem castJ_sends (e : m = n) (x : Stream) : sends (castJ e) (vec m x) (vec n x) := by
  subst n
  exact sUnit _
theorem castJ_act (e : m = n) (A : Sp.{0}) (x : A.val.level m) :
    A.val.act (castJ e) x = OrderedSmash.castSpace (congrArg A.val.level e) x := by
  subst n
  exact A.property.identity _ _

def push (x : Stream) (a b : ℝ) : Stream :=
  fun i => if i = 0 then a else if i = 1 then b else x (i-2)

theorem vec_push (x : Stream) (a b : ℝ) :
    PushoutProduct.consV a (PushoutProduct.consV b (vec n x)) = vec (n+1+1) (push x a b) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [PushoutProduct.consV,vec,push]
  | succ j =>
    cases j using Fin.cases <;> simp [PushoutProduct.consV,vec,push]

def ramp (r : ℕ) (t : Times) : ∀ k : ℕ, Arr (2*r) (2*(r+k))
  | 0 => unit _
  | k+1 =>
    let n := 2*(r+k)
    compose (castJ (show n+1+1 = 2*(r+(k+1)) by unfold n; omega))
      (compose (circle (n+1) (t k).1) (compose (circle n (t k).2) (ramp r t k)))

theorem ramp_act (A : Sp.{0}) (r : ℕ) (t : Times) (k : ℕ) (x : A.val.level (2*r)) :
    A.val.act (ramp r t k) x = rise A r t x k := by
  induction k with
  | zero => exact A.property.identity _ _
  | succ k ih =>
    rw [ramp,A.property.composition,A.property.composition,A.property.composition,ih,castJ_act]
    rfl

theorem circle_cases (t : I) :
    (∀ n, circle n t = ∞) ∨ ∃ a, ∀ n, circle n t = OnePoint.some (standard n a) := by
  unfold circle
  split
  · exact .inr ⟨_,fun _ => rfl⟩
  · exact .inl fun _ => rfl

theorem ramp_cases (t : Times) (k : ℕ) :
    (∀ r, ramp r t k = ∞) ∨ ∃ z : Stream, ∀ r x,
      sends (ramp r t k) (vec (2*r) x) (vec (2*(r+k)) (cat (2*k) z x)) := by
  induction k with
  | zero =>
    right
    refine ⟨0,fun r x => ?_⟩
    have e : cat (2*0) 0 x = x := by ext; simp [cat]
    rw [e]; exact sUnit _
  | succ k ih =>
    rcases ih with h|⟨z,h⟩
    · left; intro r; simp [ramp,h]
    rcases circle_cases (t k).1 with a|⟨a,ha⟩
    · left; intro r; simp [ramp,a]
    rcases circle_cases (t k).2 with b|⟨b,hb⟩
    · left; intro r; simp [ramp,b]
    right
    refine ⟨push z a b,?_⟩
    intro r x
    have e : cat (2*(k+1)) (push z a b) x = push (cat (2*k) z x) a b := by
      funext i
      simp only [cat,push]
      split_ifs <;> try omega
      all_goals first | rfl | congr 1 <;> omega
    rw [ramp,ha,hb,e]
    have q := ((h r x).comp (PushoutProduct.consStd b _)).comp (PushoutProduct.consStd a _)
    rw [vec_push] at q
    exact q.comp (castJ_sends _ _)


def swap (r k : ℕ) : Equiv.Perm (Fin (r+k+(r+k))) where
  toFun i := ⟨if i.val < k then i.val else if i.val < k+k then i.val+r else
    if i.val < k+k+r then i.val-k else i.val,by split_ifs <;> omega⟩
  invFun i := ⟨if i.val < k then i.val else if i.val < k+r then i.val+k else
    if i.val < k+r+k then i.val-r else i.val,by split_ifs <;> omega⟩
  left_inv i := by apply Fin.ext; simp only; split_ifs <;> omega
  right_inv i := by apply Fin.ext; simp only; split_ifs <;> omega

theorem swap_index (r k : ℕ) (i : Fin (degree (r+k))) :
    (twice (swap r k) i).val =
      if i.val < 2*k then i.val else if i.val < 2*(k+k) then i.val+2*r else
        if i.val < 2*(k+k+r) then i.val-2*k else i.val := by
  rw [twice_val]
  simp only [swap,Equiv.coe_fn_mk]
  split_ifs <;> omega

theorem swap_vec (r k : ℕ) (x y a b : Stream) :
    permute (twice (swap r k))
      (vec (degree (r+k)) (cat (2*(r+k)) (cat (2*k) a x) (cat (2*k) b y))) =
    vec (degree (r+k)) (cat (2*k) a (cat (2*k) b (cat (2*r) x y))) := by
  ext i
  change cat _ _ _ (twice (swap r k) i).val = cat _ _ _ i.val
  rw [swap_index]
  split_ifs <;> simp only [cat] <;> split_ifs <;> try omega
  all_goals first | rfl | congr 1 <;> omega

theorem interchange (r k : ℕ) (j : Arr (degree (r+k)) (degree (r+k)))
    (hj : ∀ x, sends j x (permute (twice (swap r k)) x)) (t u : Times) :
    compose j (compose (castJ (Nat.mul_add 2 (r+k) (r+k)).symm)
      (directSum (ramp r t k) (ramp r u k))) =
    compose (castJ (show 2*(r+r+k+k) = degree (r+k) by unfold degree; omega))
      (compose (ramp (r+r+k) t k) (compose (ramp (r+r) u k) (castJ (Nat.mul_add 2 r r).symm))) := by
  rcases ramp_cases t k with ht|⟨a,ha⟩
  · simp [ht]
  rcases ramp_cases u k with hu|⟨b,hb⟩
  · simp [hu]
  apply jext
  intro z
  obtain ⟨x,y,rfl⟩ := decomp z
  obtain ⟨x,rfl⟩ := exists_stream x
  obtain ⟨y,rfl⟩ := exists_stream y
  have l := (ha r x).ds (hb r y)
  rw [vec_join,vec_join] at l
  rw [vec_join]
  let Z := cat (2*(r+k)) (cat (2*k) a x) (cat (2*k) b y)
  have e := hj (vec (degree (r+k)) Z)
  unfold Z at e
  rw [swap_vec] at e
  refine ⟨_,(l.comp (castJ_sends (Nat.mul_add 2 (r+k) (r+k)).symm _)).comp e,?_⟩
  exact (((castJ_sends (Nat.mul_add 2 r r).symm _).comp (hb (r+r) _)).comp
    (ha (r+r+k) _)).comp (castJ_sends _ _)

theorem finish (r k : ℕ) (j : Arr (degree (r+k)) (degree (r+k)))
    (hj : ∀ x, sends j x (permute (twice (swap r k)) x))
    (A B T : Sp.{0}) (d : Day A B T) (t u : Times)
    (x : A.val.level (2*r)) (y : B.val.level (2*r)) :
    T.val.act j (asPair d (r+k) (rise A r t x k) (rise B r u y k)) =
      ordered T r k t u (asPair d r x y) := by
  have e := congrArg (fun i => T.val.act i (d.p (2*r) (2*r) x y)) (interchange r k j hj t u)
  simp only [T.property.composition,castJ_act,ramp_act] at e
  rw [← ramp_act,← ramp_act]
  unfold asPair
  rw [show d.p _ _ (A.val.act (ramp r t k) x) (B.val.act (ramp r u k) y) = _ from
    (pairing d).nat (ramp r t k) (ramp r u k) x y]
  exact e

theorem shuffle (r s : ℕ) (h : r ≤ s) : Nonempty (Shuffle r s) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨c,hc,hj⟩ := path_perm _ (twice_sign (swap r k))
  refine ⟨c,hc,?_⟩
  intro i e A B T d t u x y
  obtain rfl := Nat.add_left_cancel e
  exact finish r _ _ hj A B T d t u x y

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange.Coordinates

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open JointGeometry.Spectra.Specs JointTopology.Homotopy
open Block ThomLevels Filtration EnrichedSpec Enriched Generator
open _root_.IndexGeometry.TOP05.Convolution
open JointGeometry.StableModels JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K N : Spaces.Objects.{0}} {n : ℕ} {Y Z : Seq.{0}}

theorem free_change {a : BasedMap K.val (Y.obj.stage n)}
    {b : BasedMap K.val (Z.obj.stage n)} (ha : SeqFree Y n K a) (hb : SeqFree Z n K b)
    :
    ∃ f : Y ⟶ Z, IsIso f ∧ ∀ x, f.hom.level n (a x) = b x := by
  obtain ⟨f,hf⟩ := (ha Z).surjective b
  obtain ⟨g,hg⟩ := (hb Y).surjective a
  refine ⟨f,⟨g,?_,?_⟩,?_⟩
  · apply (ha Y).injective
    exact (congrArg (g.hom.level n).comp hf).trans hg
  · apply (hb Z).injective
    exact (congrArg (f.hom.level n).comp hg).trans hf
  · intro x
    exact congrArg (fun f : BasedMap K.val (Z.obj.stage n) => f x) hf

theorem at_zero (u : BasedMap K.val N.val)
    (w : orthWeak (freeMapAt (K := K) (N := N) 0 u)) :
    ∃ f : Enriched.S K ⟶ Enriched.S N, Sequential.stableEquivalences f ∧ f.hom.level 0 = u := by
  obtain ⟨i,hi,ei⟩ := free_change (seqZero K) (restrictedFree K)
  obtain ⟨j,hj,ej⟩ := free_change (restrictedFree N) (seqZero N)
  let g := freeMapAt (K := K) (N := N) 0 u
  refine ⟨i ≫ restriction.map g ≫ j,stableOfIso _ ?_,?_⟩
  · have : IsIso (L.map (restriction.map g)) := Sequential.stableEquivalences.Q_inverts _ w
    rw [Functor.map_comp,Functor.map_comp]
    infer_instance
  · apply BasedMap.ext
    intro x
    exact (congrArg (fun y => j.hom.level 0 (g.level 0 y)) (ei x)).trans (ej (u x))

theorem shifted (u : BasedMap K.val N.val)
    (w : orthWeak (freeMapAt (K := K) (N := N) 0 u)) (n : ℕ) :
    ∃ (A B : Seq.{0}) (a : BasedMap K.val (A.obj.stage n))
      (b : BasedMap N.val (B.obj.stage n)) (f : A ⟶ B),
      SeqFree A n K a ∧ SeqFree B n N b ∧ Sequential.stableEquivalences f ∧
      ∀ x, f.hom.level n (a x) = b (u x) := by
  induction n with
  | zero =>
    obtain ⟨f,h,e⟩ := at_zero (K := K) (N := N) u w
    refine ⟨_,_,_,_,f,seqZero K,seqZero N,h,?_⟩
    intro x
    rw [e]
    rfl
  | succ n ih =>
    obtain ⟨A,B,a,b,f,i,j,v,e⟩ := ih
    refine ⟨_,_,_,_,backwardShiftFunctor.map f,freeAfterShift i,freeAfterShift j,?_,e⟩
    apply (forwardShift_stableEquivalence_iff _).mp
    exact v

theorem stage_of_zero (u : BasedMap K.val N.val) (c : liftsTrivial K)
    (w : orthWeak (freeMapAt (K := K) (N := N) 0 u))
    (b : BasedMap N.val (Y.obj.stage n)) (hb : SeqFree Y n N b) :
    orthWeak (stage (Y := Y) (n := n) c (b.comp u)) := by
  obtain ⟨A,B,a,b',f,i,j,v,e⟩ := shifted (K := K) (N := N) u w n
  obtain ⟨g,hg,k⟩ := free_change j hb
  refine stage_weak i c _ (f ≫ g) (stableOfIso _ ?_) ?_
  · have : IsIso (L.map f) := Sequential.stableEquivalences.Q_inverts _ v
    rw [Functor.map_comp]
    infer_instance
  · intro x
    change g.hom.level _ (f.hom.level _ (a x)) = _
    rw [e,k]
    rfl

variable {B : BU} (M : Realization B) (D : DayModel)
variable {P Q : Base B} {r : ℕ}

abbrev projectPair (P Q : Base B) (r : ℕ) :=
  smashMap (project (rankSpace M P r)) (project (rankSpace M Q r))

def Tests (P Q : Base B) (r : ℕ) : Prop :=
  orthWeak (freeMapAt (K := generators M P r) (N := rankSpace M P r) 0 (project _)) ∧
  orthWeak (freeMapAt (K := generators M Q r) (N := rankSpace M Q r) 0 (project _)) ∧
  orthWeak (freeMapAt (K := genPair M P Q r) (N := Cell.rankSmash M P Q r r) 0
    (projectPair M P Q r)) ∧
  orthWeak (freeMapAt (K := genPair M P Q r) (N := Cell.rankSmash M P Q r r) (degree r)
    (projectPair M P Q r))

theorem weak_comp_left {A B C : Sp.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (h : orthWeak f) (w : orthWeak (f ≫ g)) : orthWeak g := by
  have : IsIso (orthQ.map f) := orthWeak.Q_inverts _ h
  have : IsIso (orthQ.map f ≫ orthQ.map g) := by
    rw [← Functor.map_comp]
    exact orthWeak.Q_inverts _ w
  exact @reflectsOrthWeak _ _ _ (IsIso.of_isIso_comp_left (orthQ.map f) (orthQ.map g))

theorem stableFromTests (hp : Presented P r) (hq : Presented Q r)
    (b : OrderedSmash.FreePair M P Q r Y) (h : Tests M P Q r) :
    orthWeak (reduce Y) ∧ orthWeak (comparisonAt M D b) := by
  letI := D.tensor
  obtain ⟨wp,wq,wa,wb⟩ := h
  let c := smashCofibrant (Generator.cofibrant (rankSpace M P r))
    (Generator.cofibrant (rankSpace M Q r))
  let a := stage (Y := Y) (n := degree r) c (pairLift M b)
  have ha : orthWeak a := stage_of_zero (K := genPair M P Q r)
    (N := Cell.rankSmash M P Q r r) (Y := Y) (n := degree r)
    (projectPair M P Q r) c wa b.gen b.free
  have eq : a ≫ reduce Y = freeMapAt (K := genPair M P Q r) (N := Cell.rankSmash M P Q r r)
      (degree r) (projectPair M P Q r) ≫ (prolongFreeIso b.free).hom := by
    apply (freeEquiv (K := genPair M P Q r) (a := degree r) (X := prolongFunctor.obj Y)).injective
    apply BasedMap.ext
    intro x
    exact (stage_reduce (Y := Y) (n := degree r) c (pairLift M b) x).trans
      (prolongFreeIso_gen b.free (projectPair M P Q r x)).symm
  have w : orthWeak (reduce Y) := by
    apply weak_comp_left a _ ha
    rw [eq]
    exact Slide.compO wb (@reflectsOrthWeak _ _ _ (by infer_instance))
  refine ⟨w,?_⟩
  have one (T : Base B) (p : Presented T r)
      (v : orthWeak (freeMapAt (K := generators M T r) (N := rankSpace M T r) 0 (project _))) :
      orthWeak (derived.map (fromApprox M T r)) := by
    obtain ⟨f,wf,e⟩ := at_zero (K := generators M T r) (N := rankSpace M T r) (project _) v
    have t := orthWeak.Q_inverts _ (input_weak M p f wf e)
    have i := orthWeak.Q_inverts _ (Cell.left_weak (2*r) (Generator.cofibrant (rankSpace M T r)))
    have j := orthWeak.Q_inverts _ (Cell.baseLeg_weak M p)
    have k : IsIso (orthQ.map (derived.map (fromApprox M T r)) ≫ orthQ.map (Cell.baseLeg M T r)) := by
      rw [← Cell.input_formula]
      infer_instance
    exact @reflectsOrthWeak _ _ _ (IsIso.of_isIso_comp_right _ (orthQ.map (Cell.baseLeg M T r)))
  apply weak_comp_left _ _ (tm_weak D (one P hp wp) (one Q hq wq))
  rw [projected]
  have k : orthWeak (liftPair M D P Q r) :=
    @reflectsOrthWeak _ _ _ (invertedTensor D _ _
      (Cell.left_weak _ (Generator.cofibrant (rankSpace M P r)))
      (Cell.left_weak _ (Generator.cofibrant (rankSpace M Q r)))
      ⟨derivedCof D _,freeAt_cof M D P r,derivedCof D _,freeAt_cof M D Q r⟩)
  refine Slide.compO k (Slide.compO ?_ w)
  unfold paired
  exact Slide.compO (@reflectsOrthWeak _ _ _ (by infer_instance)) ha

def SpaceTest (K N : Spaces.Objects.{0}) (u : BasedMap K.val N.val) : Prop :=
  ∀ a n : ℕ, HPi.Spec.weakEquivalence
    (smashMap (BasedMap.id (homSpace.{0} a n)) u).hom

theorem spaceTest_weak (u : BasedMap K.val N.val) (h : SpaceTest K N u) (a : ℕ) :
    orthWeak (freeMapAt (K := K) (N := N) a u) := by
  apply JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
  exact h a

def RankTests : Prop :=
  ∀ (P Q : Base B) (r : ℕ), Presented P r → Presented Q r →
    SpaceTest (generators M P r) (rankSpace M P r) (project _) ∧
    SpaceTest (genPair M P Q r) (Cell.rankSmash M P Q r r) (projectPair M P Q r)

theorem stablePairs (t : RankTests M) (E : Exhaustion B)
    {ranks : Index → ℕ} (X : OrderedSmash M E ranks) :
    StableOnPairs M E X ∧ FlatOnPairs M D E X := by
  have aux {P Q : Base B} {r : ℕ} {Y : Seq.{0}} (b : OrderedSmash.FreePair M P Q r Y)
      (hp : Presented P r) (hq : Presented Q r) :
      orthWeak (reduce Y) ∧ orthWeak (comparisonAt M D b) :=
    stableFromTests M D hp hq b
      ⟨spaceTest_weak _ (t P Q r hp hq).1 0,spaceTest_weak _ (t Q P r hq hp).1 0,
        spaceTest_weak _ (t P Q r hp hq).2 0,spaceTest_weak _ (t P Q r hp hq).2 (degree r)⟩
  have hn := fun P Q n => aux (X.node P Q n) (pres M E X P n) (pres M E X Q n)
  have he := fun P Q n => aux (X.edge P Q n) ((pres M E X P n).later (incRank M E X n))
    ((pres M E X Q n).later (incRank M E X n))
  exact ⟨fun P Q n => ⟨(hn P Q n).1,(he P Q n).1⟩,
    fun P Q n => ⟨(hn P Q n).2,(he P Q n).2⟩⟩

def orderedLowering (E : Exhaustion B) {ranks : Index → ℕ} (X : OrderedSmash M E ranks) :
    Lowering M D E X :=
  lowering M D E X (fun n => (Coordinates.shuffle _ _ (incRank M E X n)).some)

def ofRankTests (t : RankTests M) (E : Exhaustion B) {ranks : Index → ℕ} (X : OrderedSmash M E ranks) :
    Concrete M D E X :=
  ofLowering M D E X (stablePairs M D t E X).1 (stablePairs M D t E X).2 (orderedLowering M D E X)

theorem resultOfRankTests
    (h : ∀ {B : BU} (_ : BottSystem B) (M : Realization B), M.Invariance → RankTests M) :
    result := by
  refine ⟨canonical,?_⟩
  intro B F M w
  refine ⟨chosenInput M,?_⟩
  intro D _ E r X
  exact ⟨Concrete.toComparison M D E X (ofRankTests M D (h F M w) E X)⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open JointGeometry.Spectra.Specs JointTopology.Homotopy
open LevelModel LevelSpec Topology TopologicalSpace
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private weakHausdorff_kification compactlyGenerated_kification
  continuous_from_kification_id weakHausdorff_prod from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem pointExtension {K : Spaces.Objects.{0}} (c : liftsTrivial K)
    {Z : Type} [TopologicalSpace Z] (w : WeakHausdorff.{0} Z)
    (g : C(K.val,Z)) (h : C(I,Z)) (e : h 0 = g K.val.point) :
    ∃ F : C(K.val × I,Z), (∀ x, F (x,0) = g x) ∧ ∀ t, F (K.val.point,t) = h t := by
  let τ : TopologicalSpace Z := inferInstance
  let Y := @based Z (compactlyGenerated.{0} Z) (g K.val.point)
  have y : IsCGWH Y := ⟨@compactlyGenerated_kification.{0} Z τ,@weakHausdorff_kification.{0} Z τ w⟩
  let a : C(I,Y) := ⟨h,intoK h.continuous⟩
  let P := powerSpace I Y
  let A := based P (show P from a)
  have x : IsCGWH A := powerCG y
  let p : BasedMap A Y := ⟨(evalBased (A := Y) (0 : I)).hom,e⟩
  have l : ∀ n, lifts (bd n) p.hom := by
    intro n f b k
    let H : C(↥(Cube.boundary (Fin n)) × I,Y) :=
      ⟨fun z => value (A := Y) (K := I) (f z.1) z.2,
        (valueContinuous.comp (f.continuous.comp continuous_fst)).eval continuous_snd⟩
    obtain ⟨G,m,d⟩ := cubeHEP (n := n) (U := Y) b H (DFunLike.congr_fun k)
    let r := curryK (T := Disk n) (A := Y) (fun x t => G (x,t)) G.continuous
    refine ⟨r,ContinuousMap.ext fun z => ?_,ContinuousMap.ext m⟩
    exact ContinuousMap.ext (d z)
  let _ := K.property.1
  let b : BasedMap K.val Y := ⟨⟨g,intoK g.continuous⟩,rfl⟩
  obtain ⟨r,hr⟩ := c ⟨A,x⟩ ⟨Y,y⟩ p (serreOfBoundary l) (weakOfBoundary l) b
  let F : C(K.val × I,Y) := ⟨fun z => value (A := Y) (K := I) (r z.1) z.2,
    (valueContinuous.comp (r.hom.continuous.comp continuous_fst)).eval continuous_snd⟩
  have H : @Continuous (K.val × I) Z _ τ (fun x => F x) :=
    @Continuous.comp (K.val × I) Z Z _ (compactlyGenerated.{0} Z) τ _ _ (@continuous_from_kification_id.{0} Z τ) F.continuous
  refine ⟨⟨_,H⟩,
    fun x => congrArg (fun b : BasedMap K.val Y => b x) hr,?_⟩
  intro t
  exact congrArg (fun f : A => value (A := Y) (K := I) f t) r.point_eq

abbrev WellPointed := ThomGluing.pointRetraction

theorem wellPointed_of_lifts {K : Spaces.Objects.{0}} (c : liftsTrivial K) : WellPointed K.val := by
  let S : Set (K.val × I) := {x | x.1 = K.val.point ∨ x.2 = 0}
  have w : WeakHausdorff.{0} S := by
    have v := weakHausdorff_prod K.property.2 (weakHausdorff_of_t2 (A := I))
    intro T a b
    convert v T ⟨_,continuous_subtype_val.comp a.continuous⟩
      ⟨_,continuous_subtype_val.comp b.continuous⟩ using 1
    ext x
    exact Subtype.ext_iff
  let g : C(K.val,S) := ⟨fun x => ⟨(x,0),.inr rfl⟩,(continuous_id.prodMk continuous_const).subtype_mk _⟩
  let h : C(I,S) := ⟨fun t => ⟨(K.val.point,t),.inl rfl⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩
  obtain ⟨F,a,b⟩ := pointExtension c w g h rfl
  exact ⟨⟨_,continuous_subtype_val.comp F.continuous⟩,fun x => congrArg Subtype.val (a x),
    fun t => congrArg Subtype.val (b t),fun x => (F x).property⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open JointGeometry.Spectra.Specs JointTopology.Homotopy OrthogonalSpec
open Topology TopologicalSpace Filter
open scoped unitInterval OnePoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

structure Radial (X : Type) [TopologicalSpace X] where
  r : X → ℝ
  nn : ∀ x, 0 ≤ r x
  cont : Continuous r
  disk : ∀ R, IsCompact {x | r x ≤ R}
  scale : ℝ → X → X
  sc : Continuous (fun p : ℝ × X => scale p.1 p.2)
  mul : ∀ a b x, scale a (scale b x) = scale (a*b) x
  one : ∀ x, scale 1 x = x
  norm : ∀ a x, 0 ≤ a → r (scale a x) = a * r x

namespace Radial
variable {X : Type} [TopologicalSpace X] (D : Radial X)
def push : OnePoint X → I → OnePoint X
  | ∞, _ => ∞
  | .some x, t => if 0 < 1 - t.val * D.r x then
    OnePoint.some (D.scale (1 - t.val * D.r x)⁻¹ x) else ∞

def pull (x : X) (t : I) := D.scale (1 + t.val * D.r x)⁻¹ x

theorem finite (x y : X) (t : I) :
    D.push (.some x) t = .some y ↔ D.pull y t = x := by
  have ht := t.property.1
  have hx := D.nn x
  have hy := D.nn y
  constructor
  · simp only [push]
    split
    · next h =>
      intro e
      obtain rfl := OnePoint.coe_injective e
      unfold pull
      rw [D.norm _ _ (by positivity),D.mul,show (1 + t.val * ((1 - t.val * D.r x)⁻¹ * D.r x))⁻¹ *
        (1 - t.val * D.r x)⁻¹ = 1 by
          rw [← mul_inv,show (1 + t.val * ((1 - t.val * D.r x)⁻¹ * D.r x)) *
            (1 - t.val * D.r x) = 1 by field_simp; ring,inv_one],D.one]
    · simp
  · rintro rfl
    have e : 1 - t.val * D.r (D.pull y t) = (1 + t.val * D.r y)⁻¹ := by
      unfold pull
      rw [D.norm _ _ (by positivity)]
      field_simp
      ring
    simp only [push]
    rw [e,ite_eq_left (by positivity),inv_inv,pull,D.mul,mul_inv_cancel₀ (by positivity),D.one]

theorem continuous_push [T2Space (OnePoint X)] : Continuous (fun z : OnePoint X × I => D.push z.1 z.2) := by
  let i : X × I → OnePoint X × I := Prod.map OnePoint.some id
  have hi : IsOpenEmbedding i := OnePoint.isOpenEmbedding_coe.prodMap .id
  apply continuous_def.mpr
  intro s hs
  by_cases h : ∞ ∈ s
  · have hc : Continuous (fun z : X × I => (OnePoint.some (D.pull z.1 z.2),z.2)) :=
      (OnePoint.continuous_coe.comp (D.sc.comp ((continuous_const.add
        ((continuous_subtype_val.comp continuous_snd).mul (D.cont.comp continuous_fst))).inv₀
          (fun x => by exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg x.2.property.1 (D.nn x.1)))) |>.prodMk continuous_fst))).prodMk continuous_snd
    apply isClosed_compl_iff.mp
    convert (((hs.1 h).prod (isCompact_univ (X := I))).image hc).isClosed using 1
    ext ⟨x,t⟩
    cases x using OnePoint.rec <;>
      simp [Set.mem_image, and_comm]
    · exact h
    · rename_i x
      simp_rw [← D.finite]
      cases D.push (↑x) t using OnePoint.rec <;> simp [h]
  · let U := {z : X × I | 0 < 1 - z.2.val * D.r z.1}
    have ho : IsOpen U := isOpen_lt continuous_const
      (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).mul (D.cont.comp continuous_fst)))
    let f := fun z : X × I => D.scale (1 - z.2.val * D.r z.1)⁻¹ z.1
    have hf : ContinuousOn f U := D.sc.comp_continuousOn
      (((continuous_const.sub ((continuous_subtype_val.comp continuous_snd).mul
        (D.cont.comp continuous_fst))).continuousOn.inv₀ (fun _ hz => ne_of_gt hz)).prodMk
          continuous_fst.continuousOn)
    convert hi.isOpenMap _ (hf.isOpen_inter_preimage ho hs.2) using 1
    ext ⟨x,t⟩
    cases x using OnePoint.rec <;> simp [push,i,U,f,Set.mem_image,Prod.map,h]
    split <;> simp_all

def delay : OnePoint X → ℝ
  | ∞ => 0
  | .some x => 2 / (1 + D.r x)

theorem continuous_delay : Continuous D.delay := by
  apply (OnePoint.continuous_iff _).mpr
  constructor
  · suffices Tendsto (fun x => 1 + D.r x) (coclosedCompact X) atTop from this.const_div_atTop 2
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(D.disk b).compl_mem_coclosedCompact_of_isClosed
      (isClosed_le D.cont continuous_const)] with x h
    change ¬ D.r x ≤ b at h
    linarith
  · exact continuous_const.div (continuous_const.add D.cont) (fun x => by have := D.nn x; positivity)

theorem delay_nn (x : OnePoint X) : 0 ≤ D.delay x := by
  cases x using OnePoint.rec
  · exact le_rfl
  · rename_i y
    have := D.nn y
    simp only [delay]
    positivity

def rem (x : OnePoint X) (t : I) : I :=
  ⟨max 0 (t.val - D.delay x),le_max_left _ _,max_le zero_le_one
     ((sub_le_self _ (D.delay_nn x)).trans t.property.2)⟩

theorem continuous_rem : Continuous (fun z : OnePoint X × I => D.rem z.1 z.2) :=
  (continuous_const.max ((continuous_subtype_val.comp continuous_snd).sub
    (D.continuous_delay.comp continuous_fst))).subtype_mk _

theorem lands (x : OnePoint X) (t : I) : D.push x t = ∞ ∨ D.rem x t = 0 := by
  cases x using OnePoint.rec
  · exact .inl rfl
  · rename_i y
    simp only [push]
    split
    · next h =>
      right
      apply Subtype.ext
      apply max_eq_left
      apply sub_nonpos.mpr
      change t.val ≤ 2 / (1 + D.r y)
      have := D.nn y
      apply (le_div_iff₀ (by positivity)).mpr
      linarith [t.property.2]
    · exact .inl rfl

theorem push_zero (x : OnePoint X) : D.push x 0 = x := by
  cases x using OnePoint.rec <;> simp [push,D.one]

theorem rem_zero (x : OnePoint X) : D.rem x 0 = 0 :=
  Subtype.ext (max_eq_left (sub_nonpos.mpr (D.delay_nn x)))

theorem rem_infty (t : I) : D.rem ∞ t = t :=
  Subtype.ext (by change max 0 (t.val - 0) = t.val; rw [sub_zero,max_eq_right t.property.1])

end Radial

def totalRadial (a n : ℕ) : Radial (Total a n) where
  r p := ‖p.vec‖
  nn _ := norm_nonneg _
  cont := closed_coords.continuous.snd.norm
  disk := compact_disk
  scale c p := ⟨p.emb,c • p.vec,fun x => by rw [real_inner_smul_left,p.perp,mul_zero]⟩
  sc := by
    apply continuous_induced_rng.mpr
    exact (closed_coords.continuous.fst.comp continuous_snd).prodMk
      (continuous_fst.smul (closed_coords.continuous.snd.comp continuous_snd))
  mul c d p := by apply closed_coords.injective; exact Prod.ext rfl (smul_smul c d p.vec)
  one p := by apply closed_coords.injective; exact Prod.ext rfl (one_smul ℝ p.vec)
  norm c p h := by
    change ‖c • p.vec‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h]

theorem homWellPointed (a n : ℕ) : WellPointed (homSpace.{0} a n) := by
  let D := totalRadial a n
  let u : homSpace.{0} a n × I → OrthogonalSpec.J a n × I := fun z => (z.1.down,z.2)
  have hu : Continuous u := (continuous_uliftDown.comp continuous_fst).prodMk continuous_snd
  refine ⟨⟨fun z => (ULift.up (D.push z.1.down z.2), D.rem z.1.down z.2),
    (continuous_uliftUp.comp (D.continuous_push.comp hu)).prodMk (D.continuous_rem.comp hu)⟩,?_,?_,?_⟩
  · intro x
    exact Prod.ext (congrArg ULift.up (D.push_zero x.down)) (D.rem_zero x.down)
  · intro t
    exact Prod.ext rfl (D.rem_infty t)
  · intro z
    exact (D.lands z.1.down z.2).imp_left (congrArg ULift.up)

open BottSpaceSpec ThomFunctorSpec OrthogonalComparison ConvolutionSpec
open Block ThomLevels Filtration EnrichedSpec Enriched Generator

def SmashPreservation : Prop :=
  ∀ {A B C D : Spaces.Objects.{0}} (f : BasedMap A.val B.val) (g : BasedMap C.val D.val),
    WellPointed A.val → WellPointed B.val → WellPointed C.val → WellPointed D.val →
    HPi.Spec.weakEquivalence f.hom → HPi.Spec.weakEquivalence g.hom →
    WellPointed (smash B.val D.val) ∧ HPi.Spec.weakEquivalence (smashMap f g).hom

theorem spaceTest_of_preservation (h : SmashPreservation) {A B : Spaces.Objects.{0}}
    (f : BasedMap A.val B.val) (a : WellPointed A.val) (b : WellPointed B.val)
    (w : HPi.Spec.weakEquivalence f.hom) : SpaceTest A B f := by
  intro m n
  let K : Spaces.Objects.{0} := ⟨homSpace m n,
    ⟨inferInstanceAs (UCompactlyGeneratedSpace.{0} (ULift.{0} (OrthogonalSpec.J m n))),
      weakHausdorff_of_t2 (A := ULift.{0} (OrthogonalSpec.J m n))⟩⟩
  have i : HPi.Spec.weakEquivalence (BasedMap.id K.val).hom :=
    LevelModel.weakOfBoundary (fun _ _ g e => ⟨g,e.symm,rfl⟩)
  exact (h (A := K) (B := K) (C := A) (D := B) _ _ (homWellPointed m n)
    (homWellPointed m n) a b i w).2

theorem rankTests_of_preservation (h : SmashPreservation) {B : BU} (M : Realization B)
    (t : ∀ P r, Presented P r → WellPointed (rankSpace M P r).val) : RankTests M := by
  intro P Q r hp hq
  have c := Generator.cofibrant (rankSpace M P r)
  have d := Generator.cofibrant (rankSpace M Q r)
  have p := wellPointed_of_lifts c
  have q := wellPointed_of_lifts d
  have w := Generator.equivalence (rankSpace M P r)
  have v := Generator.equivalence (rankSpace M Q r)
  have z := h (A := generators M P r) (B := rankSpace M P r) (C := generators M Q r)
    (D := rankSpace M Q r) _ _ p (t P r hp) q (t Q r hq) w v
  exact ⟨spaceTest_of_preservation h _ p (t P r hp) w,
    spaceTest_of_preservation h _ (wellPointed_of_lifts (smashCofibrant c d)) z.1 z.2⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange.Rank
open JointGeometry.Spectra.Specs JointTopology.Bundles JointTopology.Bundles.Frames JointTopology.Bundles.Grass
open BottSpaceSpec ThomFunctorSpec ThomLevels Charts Models Topology
open scoped unitInterval OnePoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {r N M : ℕ}

def rawRadial (r N : ℕ) : Radial (ThomLevels.Raw ℂ r N) where
  r z := ‖eu z.2‖
  nn _ := norm_nonneg _
  cont := (eu.continuous.comp continuous_snd).norm
  disk R := by
    let : CompactSpace (Frame ℂ r N) := frameCompact
    have k := (isCompact_closedBall (0 : Euc ℂ r) R).image eu.symm.continuous
    convert (isCompact_univ (X := Frame ℂ r N)).prod k using 1
    ext z
    simp [Set.mem_image,Metric.mem_closedBall,eu.symm_apply_eq]
  scale c z := (z.1,(c : ℂ) • z.2)
  sc := continuous_snd.fst.prodMk ((Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd.snd)
  mul c d z := Prod.ext rfl (by rw [smul_smul,Complex.ofReal_mul])
  one z := Prod.ext rfl (by simp)
  norm c z h := by
    change ‖eu ((c : ℂ) • z.2)‖ = _
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]

open ThomRing OrderedSmash.Transition.AmbientAction
variable {A : Utower}

theorem same {a : Frame ℂ r N} {b : Frame ℂ r M} {v w} (e : A.rep a v = A.rep b w) :
    ‖eu v‖ = ‖eu w‖ ∧ ∀ c : ℂ, A.rep a (c • v) = A.rep b (c • w) := by
  have he := common A e
  have hr : LinearMap.range a.eval = LinearMap.range b.eval :=
    congrArg (fun z => z.base.space) he
  have hv : a.eval v = b.eval w := congrArg (fun z => z.vector.val) he
  let i := WithTop.coe_le_coe.mpr (Nat.le_add_right N M)
  let j := WithTop.coe_le_coe.mpr (Nat.le_add_left M N)
  constructor
  · have h : inner ℂ (eu v) (eu v) = inner ℂ (eu w) (eu w) := by
      rw [eu_pair,eu_pair,← Schubert.finite_inner (extend i a),← Schubert.finite_inner (extend j b)]
      exact congrArg (fun z => inner ℂ (Schubert.clip (N+M) z) (Schubert.clip (N+M) z)) hv
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
    have hh : ‖eu v‖ ^ 2 = ‖eu w‖ ^ 2 := by exact_mod_cast h
    nlinarith [norm_nonneg (eu v),norm_nonneg (eu w)]
  · intro c
    rw [← extend_rep A (Nat.le_add_right N M) a,← extend_rep A (Nat.le_add_left M N) b]
    apply equalComplex hr
    change a.eval (c • v) = b.eval (c • w)
    rw [map_smul,map_smul,hv]

def π (r N : ℕ) := OnePoint.map (@evaluate ℂ _ r ↑N)
theorem quotient (A : Utower) (r N : ℕ) : IsQuotientMap (π r N) := by
  let : T2Space (OnePoint (Utotal r N)) := A.haus r N
  let : T2Space (Utotal r N) := OnePoint.isOpenEmbedding_coe.isEmbedding.t2Space
  let : LocallyCompactSpace (Utotal r N) := OnePoint.isOpenEmbedding_coe.locallyCompactSpace
  let : T2Space (Frame ℂ r N) := frameHausdorff
  have hf := properEvaluation (Models.standard ℂ r N) (A.haus r N)
  have hc : Continuous (π r N) := OnePoint.continuous_map hf.continuous (by
    rw [Filter.coclosedCompact_eq_cocompact,Filter.coclosedCompact_eq_cocompact]
    exact (isProperMap_iff_tendsto_cocompact.mp hf).2)
  apply hc.isClosedMap.isQuotientMap hc
  intro z
  cases z using OnePoint.rec
  · exact ⟨∞,rfl⟩
  · rename_i p
    obtain ⟨y,rfl⟩ := onto r N p
    exact ⟨OnePoint.some y,rfl⟩

def motion (A : Utower) (r N : ℕ) :
    C(OnePoint (ThomLevels.Raw ℂ r N),C(I,A.level r × I)) := by
  let : T2Space (Frame ℂ r N) := frameHausdorff
  let : CompactSpace (Frame ℂ r N) := frameCompact
  let D := rawRadial r N
  exact ContinuousMap.curry ⟨_,(((A.U r).emb N).continuous.comp
    ((quotient A r N).continuous.comp D.continuous_push)).prodMk D.continuous_rem⟩

theorem respects {a : Frame ℂ r N} {b : Frame ℂ r M} {v w} (e : A.rep a v = A.rep b w) :
    motion A r N (OnePoint.some (a,v)) = motion A r M (OnePoint.some (b,w)) := by
  obtain ⟨h,k⟩ := same e
  apply ContinuousMap.ext
  intro t
  apply Prod.ext
  · change (A.U r).inc N (π r N ((rawRadial r N).push (.some (a,v)) t)) =
      (A.U r).inc M (π r M ((rawRadial r M).push (.some (b,w)) t))
    simp only [Radial.push,rawRadial,h]
    split
    · exact k _
    · exact (A.basedInc r N).trans (A.basedInc r M).symm
  · change (rawRadial r N).rem (.some (a,v)) t = (rawRadial r M).rem (.some (b,w)) t
    apply Subtype.ext
    simp only [Radial.rem,Radial.delay,rawRadial,h]

structure Sweep (A : Utower) (r : ℕ) where
  f : C(A.level r × I,A.level r × I)
  pt : ∀ t, f (A.pt r,t) = (A.pt r,t)
  rep : ∀ {N} (a : Frame ℂ r N) v t, f (A.rep a v,t) = motion A r N (.some (a,v)) t

theorem sweep (A : Utower) (r : ℕ) : Nonempty (Sweep A r) := by
  have ex (x : A.level r) : ∃ y : C(I,A.level r × I), (x = A.pt r → ∀ t, y t = (A.pt r,t)) ∧
      ∀ N (a : Frame ℂ r N) v, x = A.rep a v → y = motion A r N (.some (a,v)) := by
    rcases level_cases A onto x with hx|⟨N,a,v,rfl⟩
    · exact ⟨⟨_,continuous_const.prodMk continuous_id⟩,fun _ _ => rfl,fun N a v h =>
        (rep_ne A a v (h.symm.trans hx)).elim⟩
    exact ⟨_,fun h => (rep_ne A a v h).elim,fun _ b w h => respects h⟩
  choose f pt hf using ex
  have eq (N) : (f ∘ (A.U r).inc N) ∘ π r N = motion A r N := by
    funext x
    cases x using OnePoint.rec
    · apply ContinuousMap.ext
      intro t
      exact (pt _ (A.basedInc r N) t).trans
        (Prod.ext (A.basedInc r N).symm ((rawRadial r N).rem_infty t).symm)
    · rename_i p
      exact hf _ N p.1 p.2 rfl
  have cf : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro S hS
    apply ((A.U r).finalTopology _).mpr
    intro N
    apply hS.preimage (f := f ∘ (A.U r).inc N)
    rw [(quotient A r N).continuous_iff,eq]
    exact (motion A r N).continuous
  exact ⟨⟨⟨fun z => f z.1 z.2,(cf.comp continuous_fst).eval continuous_snd⟩,pt _ rfl,
    fun {_} a v t => DFunLike.congr_fun (hf _ _ a v rfl) t⟩⟩

variable {B : BU} (P : Base B) (H : Sweep A r)
theorem Sweep.zero (x : A.level r) : H.f (x,0) = (x,0) := by
  rcases level_cases A onto x with h|⟨N,a,v,rfl⟩
  · rw [h,H.pt]
  rw [H.rep]
  exact Prod.ext (congrArg ((A.U r).inc N ∘ π r N) ((rawRadial r N).push_zero (.some (a,v))))
    ((rawRadial r N).rem_zero (.some (a,v)))

theorem Sweep.lands (x : A.level r) (t : I) : (H.f (x,t)).1 = A.pt r ∨ (H.f (x,t)).2 = 0 := by
  rcases level_cases A onto x with h|⟨N,a,v,rfl⟩
  · rw [h,H.pt]; exact .inl rfl
  rw [H.rep]
  rcases (rawRadial r N).lands (.some (a,v)) t with e|e
  · left
    change (A.U r).inc N (π r N ((rawRadial r N).push (.some (a,v)) t)) = _
    rw [e]
    exact A.basedInc r N
  · exact .inr e

theorem Sweep.support {p x} (h : Supports P A r p x) (t : I) : Supports P A r p (H.f (x,t)).1 := by
  rcases h with h|⟨N,a,v,k,rfl⟩
  · rw [h,H.pt]; exact .inl rfl
  rw [H.rep]
  change Supports P A r p ((A.U r).inc N (π r N ((rawRadial r N).push (.some (a,v)) t)))
  simp only [Radial.push]
  split
  · exact .inr ⟨N,a,_,k,show _ = A.rep a (((rawRadial r N).scale _ (a,v)).2) from rfl⟩
  · exact .inl (A.basedInc r N)

theorem wellPointed (A : Utower) (r : ℕ) : WellPointed (level P A r) := by
  obtain ⟨H⟩ := sweep A r
  let g : C(I × A.level r,A.level r) :=
    ⟨fun z => (H.f (z.2,z.1)).1,(H.f.continuous.comp continuous_swap).fst⟩
  obtain ⟨m,pt,rep⟩ := liftLevel (P := P) (Q := P) (A := A) (r := r) (s := r)
    .snd g (fun t => congrArg Prod.fst (H.pt t)) (fun t _ _ h => H.support P h t)
  let v := vector P A r
  have proj (x : level P A r) (t : I) : v (m (t,x)) = (H.f (v x,t)).1 := by
    rcases levelCases x with rfl|⟨p,y,h,rfl⟩
    · rw [pt]; exact (congrArg Prod.fst (H.pt t)).symm
    rw [rep]
    rfl
  refine ⟨⟨fun z => (m (z.2,z.1),(H.f (v z.1,z.2)).2),
    (m.continuous.comp continuous_swap).prodMk
      (H.f.continuous.comp ((v.hom.continuous.comp continuous_fst).prodMk continuous_snd)).snd⟩,?_,?_,?_⟩
  · intro x
    refine Prod.ext ?_ ?_
    rotate_left
    · change (H.f (v x,0)).2 = 0; rw [H.zero]
    change m (0,x) = x
    rcases levelCases x with rfl|⟨p,y,h,rfl⟩
    · exact pt _
    rw [rep]
    have e : g (0,y) = y := congrArg Prod.fst (H.zero y)
    exact congrArg (fun z => q P A r (.inl z))
      (Subtype.ext (Prod.ext rfl e))
  · intro t
    refine Prod.ext (pt t) ?_
    change (H.f (A.pt r,t)).2 = t; rw [H.pt]
  · rintro ⟨x,t⟩
    rcases H.lands (v x) t with e|e
    · left
      have k := (proj x t).trans e
      change m (t,x) = _
      generalize m (t,x) = y at *
      rcases levelCases y with h|⟨p,b,c,rfl⟩
      · exact h
      exact q_pt (z := .inl ⟨(p,b),c⟩) k
    · exact .inr e

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange.Rank

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

theorem resultOfSmashPreservation (h : SmashPreservation) : result := by
  apply resultOfRankTests
  intro B F M w
  exact rankTests_of_preservation h M (fun P r _ => Rank.wellPointed P M.A r)

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
open JointGeometry.Spectra.Specs JointTopology.Homotopy Topology TopologicalSpace
open Generator
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open private compactlyGenerated_prod_compact from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem smashWellPointed {X Y : BasedSpace.{0}} (h : WellPointed X) (k : WellPointed Y) :
    WellPointed (smash X Y) := by
  obtain ⟨F,f0,fp,fl⟩ := h
  obtain ⟨G,g0,gp,gl⟩ := k
  let Q : KSpace (X × Y) → smash X Y := Quot.mk _
  have hQ : IsQuotientMap Q := isQuotientMap_quot_mk
  let b := (smash X Y).point
  have base (p : X × Y) (hp : p.1 = X.point ∨ p.2 = Y.point) : Q p = b :=
    Quot.sound ⟨hp,.inl rfl⟩
  let R (p : X × Y) (t : I) : smash X Y × I :=
    (Q ((F (p.1,t)).1,(G (p.2,t)).1),min t (max (F (p.1,t)).2 (G (p.2,t)).2))
  have fixed (p : X × Y) (t : I) (hp : p.1 = X.point ∨ p.2 = Y.point) : R p t = (b,t) := by
    unfold R
    rcases hp with e|e
    · rw [e,fp]
      exact Prod.ext (base _ (.inl rfl)) (min_eq_left (le_max_left _ _))
    · rw [e,gp]
      exact Prod.ext (base _ (.inr rfl)) (min_eq_left (le_max_right _ _))
  let L : smash X Y × I → smash X Y × I := fun z =>
    Quot.lift (fun p => R p z.2) (fun p q e =>
      (fixed _ _ e.1).trans (fixed _ _ e.2).symm) z.1
  have c : Continuous L := by
    apply hQ.continuous_lift_prod_left
    let : UCompactlyGeneratedSpace.{0} (KSpace (X × Y) × I) :=
      compactlyGenerated_prod_compact I
    have a : Continuous (fun z : KSpace (X × Y) × I => F ((outK z.1).1,z.2)) :=
      F.continuous.comp ((forget.comp continuous_fst).fst.prodMk continuous_snd)
    have d : Continuous (fun z : KSpace (X × Y) × I => G ((outK z.1).2,z.2)) :=
      G.continuous.comp ((forget.comp continuous_fst).snd.prodMk continuous_snd)
    exact (hQ.continuous.comp (ThomFunctor.intoK (a.fst.prodMk d.fst))).prodMk
      (continuous_snd.min (a.snd.max d.snd))
  refine ⟨⟨_,c⟩,?_,fun t => fixed (X.point,Y.point) t (.inl rfl),?_⟩
  · intro x
    obtain ⟨p,rfl⟩ := hQ.surjective x
    change R p 0 = (Q p,0)
    unfold R
    rw [f0,g0]
    simp
  · rintro ⟨x,t⟩
    obtain ⟨p,rfl⟩ := hQ.surjective x
    change (R p t).1 = b ∨ (R p t).2 = 0
    rcases fl ((outK p).1,t) with e|e
    · exact .inl (base _ (.inl e))
    rcases gl ((outK p).2,t) with l|l
    · exact .inl (base _ (.inr l))
    right
    change min t (max (F ((outK p).1,t)).2 (G ((outK p).2,t)).2) = 0
    rw [e,l,max_self,min_eq_right (show (0 : I) ≤ t from t.property.1)]

def SmashWeak : Prop :=
  ∀ {A B C D : Spaces.Objects.{0}} (f : BasedMap A.val B.val) (g : BasedMap C.val D.val),
    WellPointed A.val → WellPointed B.val → WellPointed C.val → WellPointed D.val →
    HPi.Spec.weakEquivalence f.hom → HPi.Spec.weakEquivalence g.hom →
    HPi.Spec.weakEquivalence (smashMap f g).hom

theorem preservationOfSmashWeak (h : SmashWeak) : SmashPreservation :=
  fun {A B C D} f g a b c d u v =>
    ⟨smashWellPointed b d,h (A := A) (B := B) (C := C) (D := D) f g a b c d u v⟩

theorem resultOfSmashWeak (h : SmashWeak) : result :=
  resultOfSmashPreservation (preservationOfSmashWeak h)

/-- On quotient representatives the map used by the Day identification is the
map of smashes induced by the two based maps. -/
theorem smashWeak : SmashWeak := by
  intro A B C D f g a b c d u v
  exact ThomGluing.smashWeak (A := A) (B := B) (C := C) (D := D)
    f g (smashMap f g) (fun _ _ => rfl) a b c d u v

open BottSpaceSpec ThomFunctorSpec Filtration

theorem rankTests {B : BU} (M : Realization B) : RankTests M :=
  rankTests_of_preservation (preservationOfSmashWeak smashWeak) M
    (fun P r _ => Rank.wellPointed P M.A r)

/-- The natural comparison on the canonical derived functor. Its formula uses
the two generator inputs and the inverse free Day isomorphism followed by the
stage map for the given ordered smash. -/
theorem concreteComparison {B : BU} (M : Realization B) (D : DayModel)
    (E : Exhaustion B) {r : Index → ℕ} (X : OrderedSmash M E r) :
    Nonempty (Concrete M D E X) :=
  ⟨ofRankTests M D (rankTests M) E X⟩

theorem dayInterchange : result := by
  refine ⟨canonical,?_⟩
  intro B F M w
  refine ⟨chosenInput M,?_⟩
  intro D closed E r X
  obtain ⟨c⟩ := concreteComparison M D E X
  exact ⟨c.toComparison M D E X⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior.Interchange
