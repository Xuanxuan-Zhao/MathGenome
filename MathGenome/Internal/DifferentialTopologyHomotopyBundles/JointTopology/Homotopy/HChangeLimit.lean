import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HChangeLimit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTower
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HConnectedHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTrunc
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HChangeStep
noncomputable section
universe u v
open P202.Cellular P202Specs.Topology P202.Topology Function
open CategoryTheory HomologicalComplex P202Specs.SingularChains
open P202Specs.UniversalCoefficientsHomology
open scoped unitInterval
namespace JointTopology.Homotopy.HChangeLimit
open HPi.Spec HLocalData.Spec HStageData.Spec HTrunc.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

lemma trivialPi [SimplyConnectedSpace X] (x : X) : Subsingleton (positivePi 0 X x) :=
  (oneEquiv x).injective.subsingleton

lemma simple [PathConnectedSpace X] (h : Subsingleton (positivePi 0 X x)) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,fun a p => ?_⟩
  obtain ⟨E,_⟩ := (C1_3.existence.1 X x a (PathConnectedSpace.somePath x a) 0).1
  have : Subsingleton (Pi1 X a) := (E.trans (oneEquiv a)).surjective.subsingleton
  exact Path.Homotopic.Quotient.exact (congrArg pathClass
    (Subsingleton.elim (loopClass p) (loopClass (Path.refl a))))

lemma weakBij (f : PointedMap X Y x y) (h : weakEquivalence f.map) (i : ℕ) :
    Bijective (induced i f) := by
  rcases f with ⟨f,rfl⟩
  exact h.2 i x

lemma compBij (i : ℕ) (g : PointedMap Y Z y z) (f : PointedMap X Y x y)
    (hg : Bijective (induced i g)) (hf : Bijective (induced i f)) :
    Bijective (induced i (g.comp f)) := by
  rw [induced,higherInduced_comp,MonoidHom.coe_comp]
  exact hg.comp hf

lemma cancel (i : ℕ) (g : PointedMap Y Z y z) (f : PointedMap X Y x y)
    (hf : Bijective (induced i f)) (h : Bijective (induced i (g.comp f))) :
    Bijective (induced i g) := by
  rw [induced,higherInduced_comp,MonoidHom.coe_comp] at h
  exact (hf.of_comp_iff _).mp h

open private moveBij from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLaws

abbrev HB (B : Type v) [CommRing B] (n : ℕ) :=
  chainFunctor.{v,v,u} B B ⋙ HomologicalComplex.homologyFunctor _ _ n

/-- Compare the tensor complex directly to singular B-chains after
forgetting scalars. Both differentials are the alternating face sum. -/
def tensorToRestricted (B : Type v) [CommRing B] (U : TopCat.{u}) :
    ((tensorFunctor ℤ B).mapHomologicalComplex _).obj (complex ℤ ℤ U) ≅
    ((ModuleCat.restrictScalars (Int.castRingHom B)).mapHomologicalComplex _).obj
      (complex B B U) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n => (tensorEquiv ℤ B U n).toAddEquiv.toIntLinearEquiv.toModuleIso) ?_
  intro i j h
  obtain rfl : j+1 = i := h
  have same (a : Simplex U (j+1) →₀ B) : boundary ℤ B U j a = boundary B B U j a := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | single s b => rw [P202.SingularChains.boundary_single,P202.SingularChains.boundary_single]
  exact ModuleCat.hom_ext (LinearMap.ext fun a =>
    ((P202.SingularChains.tensorEquiv_boundary ℤ B U j a).trans (same _)).symm)

lemma tensorDetect (B : Type v) [CommRing B] {U V : TopCat.{u}} (F : U ⟶ V) (n : ℕ)
    (hi : IsIso (homologyMap (((tensorFunctor ℤ B).mapHomologicalComplex _).map
      (chainMap ℤ ℤ F)) n)) : IsIso ((HB B n).map F) := by
  let t := ((tensorFunctor ℤ B).mapHomologicalComplex _).map (chainMap ℤ ℤ F)
  let r := ModuleCat.restrictScalars (Int.castRingHom B)
  let b := (r.mapHomologicalComplex _).map (chainMap B B F)
  have eq : (tensorToRestricted B U).hom ≫ b = t ≫ (tensorToRestricted B V).hom :=
    HomologicalComplex.Hom.ext (funext fun m => ModuleCat.hom_ext (LinearMap.ext
      fun a => (P202.SingularChains.tensorEquiv_natural ℤ B F m a).symm))
  have aux : IsIso (homologyMap (tensorToRestricted B U).hom n ≫ homologyMap b n) := by
    rw [← homologyMap_comp,eq,homologyMap_comp]
    infer_instance
  apply (quasiIsoAt_iff_isIso_homologyMap (chainMap B B F) n).mp
  apply (quasiIsoAt_map_iff_of_preservesHomology _ r n).mp
  exact (quasiIsoAt_iff_isIso_homologyMap b n).mpr
    (IsIso.of_isIso_comp_left (homologyMap (tensorToRestricted B U).hom n) _)

lemma lowHomology (B : Type v) [CommRing B] [CWStructure X] [CWStructure Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (f : PointedMap X Y x y)
    (k : ℕ) (hk : 2 ≤ k) (ht : Truncated y k)
    (hb : ∀ i, i+1 ≤ k → Bijective (induced i f)) (n : ℕ) (hn : n ≤ k) :
    IsIso ((HB B n).map (TopCat.ofHom f.map)) := by
  let := C1_6.cwGenerated X
  let := C1_6.cwGenerated Y
  rcases f with ⟨f,rfl⟩
  let F := TopCat.ofHom f
  let t := ((tensorFunctor ℤ B).mapHomologicalComplex _).map (chainMap ℤ ℤ F)
  have hi : IsIso (homologyMap t n) :=
    (HConnectedHomology.comparison f k hk ⟨x⟩ PathConnectedSpace.joined
      PathConnectedSpace.joined trivialPi trivialPi (fun i hi b => HTrunc.move ht b i hi)
      (fun i hi a => moveBij f i (PathConnectedSpace.somePath x a) (hb i hi)) B n hn).1
  exact tensorDetect B F n hi

lemma allHomology (B : Type v) [CommRing B] [CWStructure X] [CWStructure Y]
    (f : PointedMap X Y x y) :
    homologyEquivalence B f ↔ ∀ n, IsIso ((HB B n).map (TopCat.ofHom f.map)) := by
  let F := chainMap B B (TopCat.ofHom f.map)
  refine Iff.trans (b := QuasiIso F) ?_ ?_
  · rw [← quasiIso_extendMap_iff F (degreeEmbedding 0),quasiIso_iff]
    exact forall_congr' fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).symm
  · rw [quasiIso_iff]
    exact forall_congr' fun n => quasiIsoAt_iff_isIso_homologyMap _ n

lemma homSquare (B : Type v) [CommRing B] (n : ℕ) (f : PointedMap X Y x y)
    (g : PointedMap Y Z y z) (h : PointedMap X Z x z)
    (eq : (g.comp f).map.HomotopicRel h.map {x})
    (hg : IsIso ((HB B n).map (TopCat.ofHom g.map)))
    (hh : IsIso ((HB B n).map (TopCat.ofHom h.map))) :
    IsIso ((HB B n).map (TopCat.ofHom f.map)) := by
  obtain ⟨H⟩ := eq
  have ht : TopCat.Homotopy (TopCat.ofHom f.map ≫ TopCat.ofHom g.map)
      (TopCat.ofHom h.map) := H.toHomotopy
  obtain ⟨p⟩ := P202.PrismHomotopy.nonnegative B B ht
  have e := p.homologyMap_eq n
  change (HB B n).map _ = (HB B n).map (_ ≫ _) at e
  rw [Functor.map_comp] at e
  have hi : IsIso ((HB B n).map (TopCat.ofHom f.map) ≫ (HB B n).map (TopCat.ofHom g.map)) := by
    rw [← e]
    exact hh
  exact IsIso.of_isIso_comp_right _ ((HB B n).map (TopCat.ofHom g.map))

open HCG
open Topology

/-- Transport a lifting problem to a universe-u copy of the parameter space. -/
lemma lowerFib [CompactlyGeneratedSpace X] [CompactlyGeneratedSpace Y] (p : C(X,Y))
    (hp : C1_5.Spec.IsHurewiczFibration.{u,u,u} p) :
    C1_5.Spec.IsHurewiczFibration.{u,u,0} p := by
  intro A t c h f e
  let U := ULift.{u} A
  let := HCGMaps.raiseProbes.{0,u} A
  let i : A ≃ₜ U := Homeomorph.ulift.symm
  let : CompactlyGeneratedSpace U :=
    uCompactlyGeneratedSpace_of_coinduced i.continuous i.coinduced_eq.symm
  let down : C(kProd U I,kProd A I) :=
    ⟨fun a => forgetK.symm (i.symm (forgetK a).1,(forgetK a).2),
      (HCGMaps.product A I).comp ((i.symm.continuous.prodMap continuous_id).comp
        HCGMaps.forgetContinuous)⟩
  let up : C(kProd A I,kProd U I) :=
    ⟨fun a => forgetK.symm (i (forgetK a).1,(forgetK a).2),
      (HCGMaps.product U I).comp ((i.continuous.prodMap continuous_id).comp
        HCGMaps.forgetContinuous)⟩
  obtain ⟨H,a,b⟩ := hp U (h.comp down) (f.comp ⟨i.symm,i.symm.continuous⟩) (fun z => e z.down)
  exact ⟨H.comp up,fun z => a (i z),fun z => b (i z)⟩

/-- A thread is determined by its coordinate at r once the tail maps are bijections. -/
lemma evalBij (A : ℕ → Type u) (p : ∀ j, A (j+1) → A j)
    (r : ℕ) (hp : ∀ j ≥ r, Bijective (p j)) :
    Bijective (fun a : {a : ∀ j, A j // ∀ j, p j (a (j+1)) = a j} => a.val r) := by
  induction r generalizing A with
  | zero =>
    constructor
    · intro a b e
      apply Subtype.ext
      funext n
      induction n with
      | zero => exact e
      | succ n ih =>
          exact (hp n (Nat.zero_le _)).1
            ((a.property n).trans (ih.trans (b.property n).symm))
    · intro a
      choose s hs using fun j => (hp j (Nat.zero_le _)).2
      exact ⟨⟨Nat.rec (motive := A) a s,fun j => hs j _⟩,rfl⟩
  | succ r ih =>
    have h := ih (fun j => A (j+1)) (fun j => p (j+1))
      (fun j hj => hp _ (Nat.succ_le_succ hj))
    constructor
    · intro a b e
      have eq := @h.1 (⟨fun j => a.val (j+1),fun j => a.property (j+1)⟩)
        (⟨fun j => b.val (j+1),fun j => b.property (j+1)⟩) e
      have he (j) := congrFun (congrArg Subtype.val eq) j
      apply Subtype.ext
      funext j
      cases j with
      | zero => exact (a.property 0).symm.trans ((congrArg (p 0) (he 0)).trans (b.property 0))
      | succ j => exact he j
    · intro a
      obtain ⟨b,hb⟩ := h.2 a
      refine ⟨⟨fun j => Nat.casesOn (motive := A) j (p 0 (b.val 0)) b.val,?_⟩,hb⟩
      rintro (_|j)
      · rfl
      · exact b.property j

lemma stableProj (T : C3_13.Spec.Tower.{u})
    (hp : ∀ j i, i ≤ j → Bijective (induced i (T.p j))) (j i : ℕ) (hi : i ≤ j) :
    Bijective (induced i (T.proj j)) := by
  have st (r) : T.stable r := ⟨r,fun k hk => (hp k r hk).2⟩
  obtain ⟨e,he⟩ := C3_13.iso T i (st i) (st (i+1))
  have h : Bijective (fun a : T.groups i => a.val j) :=
    evalBij (fun k => positivePi i (T.E k) (T.x k)) (fun k => induced i (T.p k))
      j (fun k hk => hp k i (hi.trans hk))
  exact (show (fun a => (e a).val j) = ⇑(induced i (T.proj j)) from
    funext fun a => he a j) ▸ (show Bijective (fun a => (e a).val j) from h.comp e.bijective)

lemma ptExt {f g : PointedMap X Y x y} (h : ∀ a, f.map a = g.map a) : f = g := by
  cases f
  cases g
  congr
  exact ContinuousMap.ext h

section
variable [CWStructure X] [SimplyConnectedSpace X]
variable (B : Type v) [CommRing B] (P : ∀ n, Stage x 1 n)

abbrev inc (j : ℕ) : PointedMap X _ x ((P (j+1)).i x) := ⟨(P (j+1)).i,rfl⟩

lemma stageSimple (j : ℕ) : SimplyConnectedSpace (P (j+1)).space := by
  let := trivialPi x
  exact simple (((P (j+1)).low 0 (by omega)).2.subsingleton)

/-- The CW comparison in degree j+1, before replacing the bonding maps. -/
structure Node (j : ℕ) where
  space : Type u
  [top : TopologicalSpace space]
  [cw : CWStructure space]
  [sc : SimplyConnectedSpace space]
  y : space
  vertex : y ∈ skeleton space 0
  high : Truncated y (j+1)
  F : PointedMap _ _ ((P (j+1)).i x) y
  good : homologyEquivalence B F

attribute [instance] Node.top Node.cw Node.sc
variable {B P}

abbrev Node.out {j : ℕ} (N : Node B P j) := N.F.comp (inc P j)

def ArrowTo {j : ℕ} (M : Node B P (j+1)) (N : Node B P j)
    (g : PointedMap _ _ M.y N.y) : Prop :=
  (∀ i, i ≤ j → Bijective (induced i g)) ∧
    (g.comp M.out).map.HomotopicRel N.out.map {x}

def Label {j : ℕ} (M : Node B P (j+1)) {D : Type u} [AddCommGroup D]
    (φ : additivePi (j+1) X x →+ D) : Prop :=
  ∃ l : positivePi (j+1) M.space M.y ≃* Multiplicative D,
    ∀ a, (l (induced (j+1) M.out a)).toAdd = φ (Additive.ofMul a)

open private pre from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTower

/-- Use the inverse of truncation on the new group as its source label. -/
lemma nextNode (step : HChangeStep.Spec.step.{u,v}) (j : ℕ)
    (N : Node B P j) (q : C((P (j+2)).space,(P (j+1)).space))
    (hc : Cellular q) (he : q.comp (P (j+2)).i = (P (j+1)).i)
    {D : Type u} [AddCommGroup D] (φ : additivePi (j+1) X x →+ D)
    (hem : emComparison B j φ) (hd : comparison B D) :
    ∃ M : Node B P (j+1), Label M φ ∧ ∃ g, ArrowTo M N g := by
  let := stageSimple P j
  let := stageSimple P (j+1)
  let Q : PointedMap _ _ ((P (j+2)).i x) ((P (j+1)).i x) := ⟨q,DFunLike.congr_fun he x⟩
  have hq (i : ℕ) (hi : i < j+1) : Bijective (induced i Q) := by
    apply cancel i Q (inc P (j+1)) ((P (j+2)).low i (by omega))
    rw [show Q.comp (inc P (j+1)) = inc P j from ptExt fun a => DFunLike.congr_fun he a]
    exact (P (j+1)).low i hi
  let l := MulEquiv.ofBijective (induced (j+1) (inc P (j+1))) ((P (j+2)).low (j+1) le_rfl)
  have applyStep (b : (P (j+1)).space) (eq : q ((P (j+2)).i x) = b)
      (tr : Truncated b (j+1))
      (lo : ∀ i, i < j+1 → Bijective (induced i (⟨q,eq⟩ :
        PointedMap _ _ ((P (j+2)).i x) b)))
      (f : PointedMap _ _ b N.y) (hf : homologyEquivalence B f) :
      ∃ M : Node B P (j+1), Label M φ ∧ ∃ g : PointedMap _ _ M.y N.y,
        (∀ i, i ≤ j → Bijective (induced i g)) ∧
        (g.comp M.F).map.HomotopicRel (f.map.comp q) {((P (j+2)).i x)} := by
    subst b
    obtain ⟨V,tv,cv,K,k,W,tw,cw,w,p,g,F,m,vw,sw,hw,_,_,bg,hF,H,hm⟩ :=
      step B j φ hem hd q _ (P (j+2)).vertex N.vertex hc (P (j+2)).high tr N.high lo l.symm f hf
    let M : Node B P (j+1) := ⟨W,w,vw,hw,F,hF⟩
    refine ⟨M,⟨m,fun a => ?_⟩,g,fun i hi => bg i (by omega),H⟩
    change (m (higherInduced (j+1) (F.comp (inc P (j+1))) a)).toAdd = _
    rw [higherInduced_comp,MonoidHom.comp_apply]
    exact (hm (l a)).trans (congrArg (fun t => φ (Additive.ofMul t)) (l.symm_apply_apply a))
  obtain ⟨M,hM,g,bg,H⟩ := applyStep _ Q.point (P (j+1)).high hq N.F N.good
  refine ⟨M,hM,g,bg,?_⟩
  have h := pre (a := x) H (P (j+2)).i rfl
  change (g.comp M.out).map.HomotopicRel (N.F.map.comp (q.comp (P (j+2)).i)) {x} at h
  rw [he] at h
  exact h

lemma buildNodes (start : HChangeStep.Spec.start.{u,v}) (step : HChangeStep.Spec.step.{u,v})
    (B : Type v) [CommRing B] (x : X) (hx : x ∈ skeleton X 0)
    (D : ℕ → Type u) [∀ r, AddCommGroup (D r)]
    (φ : ∀ r, additivePi (r+1) X x →+ D r) (h : stageHypotheses B x hx D φ) :
    ∃ (P : ∀ n, Stage x 1 n) (N : ∀ j, Node B P j),
      Subsingleton (N 0).space ∧ (∀ j, Label (N (j+1)) (φ j)) ∧
      ∀ j, ∃ g, ArrowTo (N (j+1)) (N j) g := by
  obtain ⟨P,q,hq,h₀⟩ := start X x hx
  let := stageSimple P 0
  let N₀ : Node B P 0 := ⟨(P 1).space,(P 1).i x,(P 1).vertex,(P 1).high,PointedMap.id _,h₀ B⟩
  choose next hn using fun j (N : Node B P j) =>
    nextNode step j N (q (j+1)) (hq (j+1)).1 (hq (j+1)).2 (φ j) (h j).1 (h j).2
  let N := Nat.rec (motive := Node B P) N₀ next
  exact ⟨P,N,(P 1).point le_rfl,fun j => (hn j (N j)).1,fun j => (hn j (N j)).2⟩
end

abbrev pointed (f : HCG.Spec.basedMap x y) : PointedMap _ _ x y := ⟨f.val,f.property⟩

section
open HTower.Spec
variable {A B A' B' : Space.{u}} {f : HCG.Spec.basedMap A.pt B.pt}
  {f' : HCG.Spec.basedMap A'.pt B'.pt}

lemma retractBij (S : HTower.Spec.Stage A B f) (i : ℕ) :
    Bijective (induced i (pointed S.r)) ∧ Bijective (induced i (pointed S.j)) := by
  have e : (pointed S.r).comp (pointed S.j) = PointedMap.id B.pt := ptExt S.retract
  have e' := C1_1.maps.{u,u,u}.2.2 i _ _ _ _ ((pointed S.j).comp (pointed S.r))
    (PointedMap.id S.E.pt) S.deform
  have h := congrArg (higherInduced i) e
  rw [higherInduced_comp,higherInduced_id] at h e'
  have l : LeftInverse (induced i (pointed S.r)) (induced i (pointed S.j)) :=
    fun a => DFunLike.congr_fun h a
  have r : LeftInverse (induced i (pointed S.j)) (induced i (pointed S.r)) :=
    fun a => DFunLike.congr_fun e' a
  exact ⟨⟨r.injective,l.surjective⟩,⟨l.injective,r.surjective⟩⟩

lemma linkBij (S : HTower.Spec.Stage A B f) (R : HTower.Spec.Stage A' B' f')
    (g : HCG.Spec.basedMap B'.pt B.pt) (p : HCG.Spec.basedMap R.E.pt S.E.pt)
    (he : ∀ a, p.val (R.j.val a) = S.j.val (g.val a)) (i : ℕ)
    (hg : Bijective (induced i (pointed g))) : Bijective (induced i (pointed p)) := by
  apply cancel i _ (pointed R.j) (retractBij R i).2
  rw [show (pointed p).comp (pointed R.j) = (pointed S.j).comp (pointed g) from ptExt he]
  exact compBij i _ _ (retractBij S i).2 hg

lemma stagePaths (S : HTower.Spec.Stage A B f) [PathConnectedSpace B.carrier] :
    PathConnectedSpace S.E.carrier := by
  have join (a : S.E.carrier) : Joined S.E.pt a := by
    have h := (PathConnectedSpace.joined B.pt (S.r.val a)).map S.j.val.continuous
    rw [S.j.property] at h
    obtain ⟨H⟩ := S.deform
    exact h.trans ⟨H.toHomotopy.evalAt a⟩
  exact ⟨⟨S.E.pt⟩,fun a b => (join a).symm.trans (join b)⟩
end

section
variable [CWStructure X] [SimplyConnectedSpace X] {B : Type v} [CommRing B]
  {P : ∀ n, Stage x 1 n} (N : ∀ j, Node B P j)

structure Realization where
  T : C3_13.Spec.Tower.{u}
  h : PointedMap X T.Limit x T.base
  R : ∀ j, PointedMap _ _ (T.x j) (N j).y
  first : ∀ j a, (R j).map ((T.proj j).map (h.map a)) = (N j).out.map a
  bij : ∀ j i, Bijective (induced i (R j))
  paths : ∀ j, PathConnectedSpace (T.E j)
  zero : Subsingleton (T.E 0)
  bonds : ∀ j i, i ≤ j → Bijective (induced i (T.p j))

omit [SimplyConnectedSpace X] in
/-- Apply strict replacement with constant source tower X. Retraction recovers the original comparisons pointwise. -/
lemma realize (hz : Subsingleton (N 0).space)
    (ha : ∀ j, ∃ g, ArrowTo (N (j+1)) (N j) g) : Nonempty (Realization N) := by
  choose g hg using ha
  let A : HTower.Spec.Tower.{u} :=
    { obj := fun _ => { carrier := X, gen := C1_6.cwGenerated X, pt := x }
      down := fun _ => ⟨ContinuousMap.id _,rfl⟩ }
  let C : HTower.Spec.Tower.{u} :=
    { obj := fun j => { carrier := (N j).space, gen := C1_6.cwGenerated _, pt := (N j).y }
      down := fun j => ⟨(g j).map,(g j).point⟩ }
  let F : HTower.Spec.Maps A C := fun j => ⟨(N j).out.map,(N j).out.point⟩
  obtain ⟨S,⟨e,_,_⟩,links,_⟩ :=
    HTower.replace A C F (fun j => Classical.choice (hg j).2)
  choose p hp using links
  let T : C3_13.Spec.Tower.{u} :=
    { E := fun j => (S j).E.carrier
      x := fun j => (S j).E.pt
      p := fun j => pointed (p j)
      fib := fun j => lowerFib _ (hp j).1 }
  let := C1_6.cwGenerated X
  let a : X → T.Threads := fun b => ⟨fun j => (S j).lift.val b,fun j => (hp j).2.1 b⟩
  have ca : Continuous a :=
    (continuous_pi fun j => (S j).lift.val.continuous).subtype_mk _
  let h : PointedMap X _ x T.base := ⟨⟨_,HCGMaps.liftContinuous ca⟩,
    C3_13.project_ext T (fun j => (S j).lift.property)⟩
  refine ⟨⟨T,h,fun j => pointed (S j).r,fun j => (S j).first,
    fun j i => (retractBij (S j) i).1,?_,?_,?_⟩⟩
  · intro j
    let : PathConnectedSpace (C.obj j).carrier :=
      inferInstanceAs (PathConnectedSpace (N j).space)
    exact stagePaths (S j)
  · exact e.surjective.subsingleton
  · intro j i hi
    exact linkBij (S j) (S (j+1)) (C.down j) (p j) (hp j).2.2.1 i ((hg j).1 i hi)
end

open private vertices start from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
open private preserves from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HKill

/-- Start relative approximation with one vertex over the prescribed basepoint. -/
lemma approximate [CompactlyGeneratedSpace Z] [PathConnectedSpace Z] (z : Z) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y) (y : Y)
      (p : PointedMap Y Z y z), y ∈ skeleton Y 0 ∧ PathConnectedSpace Y ∧ cwApproximation p := by
  let A := PUnit.{u+1}
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨c,hc⟩ := vertices A
  let a : A := PUnit.unit
  let k := ContinuousMap.const A z
  have b : Bijective (fun v => ZerothHomotopy.mk (k v)) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨a,Subsingleton.elim _ _⟩⟩
  obtain ⟨Y,t,w,i,g,sub,_,e,hg⟩ := C2_2.relative A Z k 1 le_rfl (start k b 1 (.inl rfl))
  refine ⟨Y,t,w,i a,⟨g,DFunLike.congr_fun e a⟩,?_,?_,hg⟩
  · exact (skeletonIndexing 0).ge (preserves sub 1 ((skeletonIndexing 0).le (hc.ge (Set.mem_univ a))))
  · exact pathConnectedSpace_iff_zerothHomotopy.mpr
      ⟨⟨ZerothHomotopy.mk (i a)⟩,hg.1.injective.subsingleton⟩

lemma basedLift [CWStructure X] (hx : x ∈ skeleton X 0)
    (h : PointedMap X Z x z) (p : PointedMap Y Z y z) (hp : weakEquivalence p.map) :
    ∃ f : PointedMap X Y x y, h.map.HomotopicRel (p.map.comp f.map) {x} := by
  obtain ⟨S,hs⟩ := P202.Topology.CellularApproximation.exists_vertexSubcomplex _ hx
  obtain ⟨f,hf,H⟩ := HWeakLift.lift p.map hp X S h.map (ContinuousMap.const S y)
    (fun a => p.point.trans (h.point.symm.trans (congrArg h.map
      (show a.val = x from hs.le a.property).symm)))
  rw [hs] at H
  exact ⟨⟨f,hf ⟨x,by rw [hs]; exact Set.mem_singleton _⟩⟩,H⟩

section
variable [CWStructure X] {B : Type v} [CommRing B]
  {P : ∀ n, Stage x 1 n} {N : ∀ j, Node B P j}
  (L : Realization N) (p : PointedMap Y _ y L.T.base)

lemma Realization.connected : PathConnectedSpace L.T.Limit :=
  C3_13.connected L.T L.paths ⟨0,fun j hj => (L.bonds j 0 hj).2⟩

abbrev Realization.projection (j : ℕ) := (L.R j).comp ((L.T.proj j).comp p)

lemma Realization.low (hp : weakEquivalence p.map) (j i : ℕ) (hi : i ≤ j) :
    Bijective (induced i (L.projection p j)) :=
  compBij _ _ _ (L.bij j i) (compBij _ _ _ (stableProj L.T L.bonds j i hi) (weakBij p hp i))

lemma Realization.square (f : PointedMap X Y x y)
    (hf : L.h.map.HomotopicRel (p.map.comp f.map) {x}) (j : ℕ) :
    ((L.projection p j).comp f).map.HomotopicRel (N j).out.map {x} := by
  have eq : ((L.R j).map.comp (L.T.proj j).map).comp L.h.map = (N j).out.map :=
    ContinuousMap.ext (L.first j)
  rw [← eq]
  exact hf.symm.comp_continuousMap ((L.R j).map.comp (L.T.proj j).map)

/-- For homology in degree n use the stage of degree n+2, including when n is zero. -/
lemma Realization.homology [SimplyConnectedSpace X] [CWStructure Y] [SimplyConnectedSpace Y] (hp : weakEquivalence p.map)
    (f : PointedMap X Y x y) (hf : L.h.map.HomotopicRel (p.map.comp f.map) {x}) :
    homologyEquivalence B f := by
  apply (allHomology B f).mpr
  intro n
  let j := n+1
  let := stageSimple P j
  apply homSquare B n f (L.projection p j) (N j).out (L.square p f hf j)
  · exact lowHomology B _ (j+1) (by omega) (N j).high
      (fun i hi => L.low p hp j i (by omega)) n (by omega)
  · have h₁ := lowHomology B (inc P j) (j+1) (by omega) (P (j+1)).high
      (P (j+1)).low n (by omega)
    have h₂ := (allHomology B (N j).F).mp (N j).good n
    change IsIso ((HB B n).map (TopCat.ofHom (inc P j).map ≫ TopCat.ofHom (N j).F.map))
    rw [Functor.map_comp]
    infer_instance

lemma Realization.label (hp : weakEquivalence p.map) (f : PointedMap X Y x y)
    (hf : L.h.map.HomotopicRel (p.map.comp f.map) {x}) (r : ℕ)
    {D : Type u} [AddCommGroup D] (φ : additivePi (r+1) X x →+ D)
    (h : Label (N (r+1)) φ) :
    ∃ e : positivePi (r+1) Y y ≃* Multiplicative D,
      ∀ a, (e (induced (r+1) f a)).toAdd = φ (Additive.ofMul a) := by
  obtain ⟨m,hm⟩ := h
  let g := L.projection p (r+1)
  refine ⟨(MulEquiv.ofBijective (induced (r+1) g) (L.low p hp _ _ le_rfl)).trans m,fun a => ?_⟩
  have he := C1_1.maps.{u,u,u}.2.2 (r+1) _ _ _ _ (g.comp f) (N (r+1)).out (L.square p f hf _)
  rw [higherInduced_comp] at he
  exact (congrArg (fun b => (m b).toAdd) (DFunLike.congr_fun he a)).trans (hm a)
end

theorem change_conditional (h₀ : HChangeStep.Spec.start.{u,v})
    (hs : HChangeStep.Spec.step.{u,v}) : Spec.change.{u,v} := by
  intro B _ X t c sc x hx D _ φ h
  obtain ⟨P,N,hz,hl,ha⟩ := buildNodes h₀ hs B x hx D φ h
  obtain ⟨L⟩ := realize N hz ha
  let := L.connected
  obtain ⟨Y,ty,cy,y,p,hy,py,hp⟩ := approximate L.T.base
  obtain ⟨f,hf⟩ := basedLift hx L.h p hp
  have sy : SimplyConnectedSpace Y := by
    have := trivialPi (N 0).y
    exact simple (L.low p hp 0 0 le_rfl).1.subsingleton
  refine ⟨Y,ty,cy,y,f,hy,sy,L.homology p hp f hf,
    fun r => L.label p hp f hf r (φ r) (hl r),L.T,L.h,p,hp,hf,L.zero,fun j => ?_⟩
  refine ⟨?_,fun a => (forgetK (L.h.map a)).property j,fun i hi =>
    compBij _ _ _ (stableProj L.T L.bonds j i hi) (weakBij p hp i)⟩
  intro i hi
  let := (N j).high i hi
  exact (L.bij j i).1.subsingleton

end JointTopology.Homotopy.HChangeLimit

universe v8_closure_9d727b59862f30e2_u0 v8_closure_9d727b59862f30e2_u1
theorem _root_.«JointTopology».«Homotopy».«HChangeLimit».«change» : _root_.«JointTopology».«Homotopy».«HChangeLimit».«Spec».«change».{v8_closure_9d727b59862f30e2_u0, v8_closure_9d727b59862f30e2_u1} :=
  @_root_.«JointTopology».«Homotopy».«HChangeLimit».«change_conditional».{v8_closure_9d727b59862f30e2_u0, v8_closure_9d727b59862f30e2_u1} (@_root_.«JointTopology».«Homotopy».«HChangeStep».«start».{v8_closure_9d727b59862f30e2_u0, v8_closure_9d727b59862f30e2_u1}) (@_root_.«JointTopology».«Homotopy».«HChangeStep».«step».{v8_closure_9d727b59862f30e2_u0, v8_closure_9d727b59862f30e2_u1})
