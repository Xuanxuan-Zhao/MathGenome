import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BThomClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
import MathGenome.Internal.AlgebraCore.P103.Ch11.ArbitraryRankPIDSubmodules
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.TransverseThomProduct
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BAngularModify
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension

/-!
# Realizing the angular correction

The CW pushout reduces the problem to a relative change on one disk.
The disk homotopy extension property moves an insertion out from the
central fiber. Taking the difference on the cylinder before applying
the prism identity makes the primitive relative on its side, with
the orientation coefficients transported along the radial tracks.

In the fixed fiber, take the boundary of a relative cycle on which
the normalized Thom class has the prescribed value. Point the unit
sphere at the old value of the section and realize the resulting
class by a disk map. Pullback of the angular primitive minus its
constant pullback then agrees with the requested cocycle on a disk
generator. The preceding relative homology vanishes, so this test
suffices even with integral coefficients.
-/
noncomputable section
namespace JointTopology.EulerOb.Angular
open P202.Cellular P202Specs.CellularChains P202Specs.SingularChains
open CategoryTheory LocalSystems ThomSpec CupCapSpec BOrientationSpec Bundles
open Top03Specs.LocalSingular (postcompose realize)
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe w
variable {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
  (O : Orientation V) {g : V.Metric} {j : ℕ}

namespace Modification
abbrev atCell (c : Cell X j) := diskToSkeleton X CWStructure.boundary_lands j c

structure Patch (g : V.Metric) (c : Cell X j) where
  val : ∀ z, Loop.UnitFiber V g (characteristic X j c z)
  cont : Continuous fun z => Loop.unitInc V g _ (val z)

def original (s : UnitStage V g j) (c : Cell X j) : Patch V g c where
  val z := s.val (atCell c z)
  cont := s.cont.comp ((characteristic X j c).continuous.subtype_mk _)

def patchGraph {c : Cell X j} (d : Patch V g c) :
    (referenceDiskPair.{w} j).space ⟶ (punctured V).space :=
  TopCat.ofHom ⟨fun z => ⟨characteristic X j c z.down,(d.val z.down).val⟩,
    continuous_subtype_val.comp (d.cont.comp continuous_uliftDown)⟩

abbrev diskSystem (c : Cell X j) :=
  pullback (characteristicPairMap j c).map (OnStage V O j)

def reading {c : Cell X j} (d : Patch V g c) (a : Cochain (K V O) j) :
    Cochain (diskSystem V O c) j :=
  fun q => a (postcompose (patchGraph V d) q)

private lemma depEval {A : Type*} {B : A → Type*} (f : ∀ x, B x) {x y : A}
    (e : x = y) : HEq (f x) (f y) := by cases e; rfl

lemma unchanged (s t : UnitStage V g j)
    (h : ∀ x : skeletonLT X j, t.val (oldSkeletonInclusion X j x) =
      s.val (oldSkeletonInclusion X j x)) (a : Cochain (K V O) j)
    (q : Simplex (skeletalSpace X (j+1)) j) (hq : inside (skeletalPair X j) q) :
    along V O t a q = along V O s a q := by
  have e : postcompose (graph V t) q = postcompose (graph V s) q := by
    apply (simplexEquiv _ _).injective
    apply ContinuousMap.ext
    intro y
    let x := realize q y
    exact congrArg (fun v : Loop.UnitFiber V g x.val => (⟨x.val,v.val⟩ : V.Total))
      (h ⟨x.val,hq y⟩)
  exact eq_of_heq (by
    change HEq (a (postcompose (graph V t) q)) (a (postcompose (graph V s) q))
    exact depEval a e)

lemma assemble (s : UnitStage V g j) (d : ∀ c : Cell X j, Patch V g c)
    (hb : ∀ c z, (d c).val (boundaryInclusion j z) =
      (original V s c).val (boundaryInclusion j z)) :
    ∃ t : UnitStage V g j,
      (∀ x : skeletonLT X j, t.val (oldSkeletonInclusion X j x) =
        s.val (oldSkeletonInclusion X j x)) ∧ ∀ c, original V t c = d c := by
  let old := fun x : skeletonLT X j => s.val (oldSkeletonInclusion X j x)
  let f : C(skeletonLT X j,Frames.Sphere V g) :=
    ⟨fun x => Loop.unitInc V g _ (old x),
      s.cont.comp (continuous_subtype_val.subtype_mk _)⟩
  let u := fun c : Cell X j =>
    (⟨fun z => Loop.unitInc V g _ ((d c).val z),(d c).cont⟩ : C(Disk j,Frames.Sphere V g))
  obtain ⟨k,⟨hk,hd⟩,_⟩ := P202.Topology.attachmentPushout j f u
    (fun c z => congrArg (Loop.unitInc V g _) (hb c z))
  have base (x : skeletonLT X (j+1)) : (k x).val.1 = x.val := by
    obtain ⟨y,rfl⟩ := (CWStructure.attachment_quotient j).surjective x
    rcases y with y | ⟨c,z⟩
    · exact congrArg (fun p : Frames.Sphere V g => p.val.1) (hk y)
    · exact congrArg (fun p : Frames.Sphere V g => p.val.1) (hd c z)
  have recover (p : Frames.Sphere V g) (x : X) (e : p.val.1 = x) :
      ∃ v, Loop.unitInc V g x v = p := by
    subst x
    exact ⟨⟨p.val.2,p.property⟩,rfl⟩
  choose v hv using fun x => recover (k x) x.val (base x)
  have inj (x : X) : Function.Injective (Loop.unitInc V g x) := by
    intro a b e
    apply Subtype.ext
    exact Bundle.TotalSpace.mk_inj.mp (congrArg Subtype.val e)
  let t : UnitStage V g j := ⟨v,k.continuous.congr fun x => (hv x).symm⟩
  refine ⟨t,fun x => inj _ ((hv _).trans (hk x)), fun c => ?_⟩
  have he : (original V t c).val = (d c).val := funext fun z =>
    inj _ ((hv _).trans (hd c z))
  exact (show ∀ a b : Patch V g c, a.val = b.val → a = b from by
    rintro ⟨a,ha⟩ ⟨b,hb'⟩ e
    cases e
    rfl) _ _ he

abbrev restrictDisk (c : Cell X j) :=
  pull (characteristicPairMap j c).map (K := OnStage V O j) (𝟙 (diskSystem V O c)) j

lemma readOriginal (s : UnitStage V g j) (c : Cell X j) (a : Cochain (K V O) j) :
    restrictDisk V O c (along V O s a) = reading V O (original V s c) a := by
  funext q
  rfl

def LocalChange : Prop :=
  ∀ {Y : Type w} [TopologicalSpace Y] [CWStructure Y] (A : VBundle ℝ Y)
    (P : Orientation A) (g : A.Metric) (n : ℕ), 0 < n →
    ∀ a : Cochain (K A P) n, Primitive A P a →
    ∀ (c : Cell Y n) (u : Patch A g c)
      (b : cycles ℤ (referenceDiskPair.{w} n) (diskSystem A P c) n),
    ∃ d : Patch A g c,
      (∀ z, d.val (boundaryInclusion n z) = u.val (boundaryInclusion n z)) ∧
      let U := (referenceDiskPair.{w} n).subspace
      exactIn (diskSystem A P c) U U n
        (reading A P d a - (reading A P u a + b.val.val))

open P202Specs.RelativeSingularChains in
private def cycleOn {D T : Pair.{w}} {M : System.{0,0,w} ℤ T.space} (f : D ⟶ T)
    (b : cycles ℤ T M j) : cycles ℤ D (pullback f.map M) j := by
  refine ⟨relativePull f (K := M) (𝟙 (pullback f.map M)) j b.val, LinearMap.mem_ker.mpr ?_⟩
  rw [(((Compare.pairs D (pullback f.map M) j).2 (B := M) f).2 (𝟙 _)).1 b.val,
    LinearMap.mem_ker.mp b.property, map_zero]

lemma modifyOfLocal (changeDisk : LocalChange.{w}) : modifyType.{w} := by
  intro Y _ _ A P g n hn a ha s b
  have perCell (c : Cell Y n) :
      ∃ d : Patch A g c,
        (∀ z, d.val (boundaryInclusion n z) = (original A s c).val (boundaryInclusion n z)) ∧
        let U := (referenceDiskPair.{w} n).subspace
        exactIn (diskSystem A P c) U U n
          (reading A P d a - (reading A P (original A s c) a + restrictDisk A P c b.val.val)) := by
    let f := characteristicPairMap n c
    exact changeDisk A P g n hn a ha c (original A s c)
      (cycleOn (M := OnStage A P n) f b)
  choose d hd he using perCell
  obtain ⟨t,ht,hc⟩ := assemble A s d hd
  refine ⟨t,?_,?_⟩
  · intro q hq
    unfold diff sum
    rw [Pi.sub_apply,Pi.add_apply,unchanged A P s t ht a q hq,b.val.property q hq,
      add_zero,sub_self]
  · intro c
    dsimp only [diff,sum]
    change exactIn _ _ _ _ (restrictDisk A P c _)
    rw [map_sub,map_add,readOriginal,readOriginal,hc]
    exact he c

set_option synthInstance.maxHeartbeats 100000 in
/-- Expansion from the center is the common base track for both sections. -/
def expand (n : ℕ) : C(Disk n × unitInterval, Disk n) where
  toFun p := ⟨p.2.val • p.1.val, by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.2.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.2.property.2).trans
      (mem_closedBall_zero_iff.mp p.1.property)⟩
  continuous_toFun := (continuous_snd.subtype_val.smul continuous_fst.subtype_val).subtype_mk _

lemma expand_zero (z : Disk j) : expand j (z,0) = Loop.center j :=
  Subtype.ext (zero_smul ℝ _)

lemma expand_one (z : Disk j) : expand j (z,1) = z :=
  Subtype.ext (one_smul ℝ _)

variable {c : Cell X j}

abbrev Central (g : V.Metric) (c : Cell X j) :=
  Loop.UnitFiber V g (characteristic X j c (Loop.center j))

/-- An insertion in the fiber can be moved over the disk, keeping the
old section on the whole boundary cylinder. -/
lemma spread (u : Patch V g c) (T : Loop.Chart (Loop.unitInc V g) (characteristic X j c))
    (v : C(Disk j,Central V g c))
    (hv : ∀ z, v (boundaryInclusion j z) = u.val (Loop.center j)) :
    ∃ d : Patch V g c, (∀ z, d.val (boundaryInclusion j z) = u.val (boundaryInclusion j z)) ∧
    ∃ h : ∀ p : Disk j × unitInterval, Loop.UnitFiber V g (characteristic X j c (expand j p)),
      Continuous (fun p => Loop.unitInc V g _ (h p)) ∧
      (∀ z, HEq (h (z,0)) (v z)) ∧ (∀ z, HEq (h (z,1)) (d.val z)) ∧
      (∀ z t, h (boundaryInclusion j z,t) = u.val (expand j (boundaryInclusion j z,t))) := by
  let r : C(Sphere j × unitInterval,Disk j) :=
    (expand j).comp ⟨fun p => (boundaryInclusion j p.1,p.2),
      (continuous_fst.subtype_val.subtype_mk _).prodMk continuous_snd⟩
  let b : C(Sphere j × unitInterval,Central V g c) :=
    ⟨_, T.forward r (fun p => u.val (r p)) (u.cont.comp r.continuous)⟩
  obtain ⟨F,h₀,hb⟩ := P202.Topology.HomotopyExtension.diskHomotopyExtension j v b (by
    intro z
    change T.e (expand j (boundaryInclusion j z,0)) (u.val _) = _
    rw [expand_zero,T.normalized,hv])
  let h := fun p => (T.e (expand j p)).symm (F p)
  have hh : Continuous (fun p => Loop.unitInc V g _ (h p)) := T.backward (expand j) F
  have rimEq (z : Sphere j) (t : unitInterval) :
      h (boundaryInclusion j z,t) = u.val (expand j (boundaryInclusion j z,t)) := by
    unfold h
    rw [hb]
    exact (T.e _).symm_apply_apply _
  have last (z : Disk j) : ∃ a : Loop.UnitFiber V g (characteristic X j c z),
      HEq (h (z,1)) a := by
    exact ⟨cast (congrArg (fun y => Loop.UnitFiber V g (characteristic X j c y))
      (expand_one z)) (h (z,1)), (cast_heq _ _).symm⟩
  choose a ha using last
  have eqInc {x y : X} (e : x = y) (p : Loop.UnitFiber V g x) (q : Loop.UnitFiber V g y)
      (he : HEq p q) : Loop.unitInc V g x p = Loop.unitInc V g y q := by
    subst y
    rw [eq_of_heq he]
  have ca : Continuous fun z => Loop.unitInc V g _ (a z) :=
    (hh.comp (continuous_id.prodMk (continuous_const (y := (1 : unitInterval))))).congr
      fun z => eqInc (congrArg _ (expand_one z)) _ _ (ha z)
  refine ⟨⟨a,ca⟩, ?_, h, hh, ?_, ha, rimEq⟩
  · intro z
    exact eq_of_heq (((ha _).symm.trans (heq_of_eq (rimEq z 1))).trans
      (depEval u.val (expand_one _)))
  · intro z
    unfold h
    rw [h₀,expand_zero]
    exact heq_of_eq ((T.e _).symm_apply_eq.mpr (T.normalized _).symm)

open P202Specs.RelativeSingularChains

section Over
variable {D : TopCat.{w}} {f : D ⟶ TopCat.of X}

structure Over (g : V.Metric) (f : D ⟶ TopCat.of X) where
  val : ∀ z : D, Loop.UnitFiber V g (f z)
  cont : Continuous fun z => Loop.unitInc V g _ (val z)

def total (d : Over V g f) : D ⟶ (punctured V).space :=
  TopCat.ofHom ⟨fun z => ⟨f z,(d.val z).val⟩,continuous_subtype_val.comp d.cont⟩

def coeffMap (d : Over V g f) : pullback (total V d) (K V O) ⟶ pullback f (L V O) where
  app x := 𝟙 _
  naturality := by
    rintro x y ⟨p⟩
    rw [Category.comp_id,Category.id_comp]
    rfl

def read (d : Over V g f) (a : Cochain (K V O) j) : Cochain (pullback f (L V O)) j :=
  pull (total V d) (K := K V O) (coeffMap V O d) j a

private lemma castSupport {Q : Pair.{w}} {M : System.{0,0,w} ℤ Q.space}
    {i k : ℕ} (e : i = k) (b : RelativeCochain Q M i) :
    cast (congrArg (fun l => Cochain M l) e) b.val ∈ vanishing Q M k := by
  cases e
  exact b.property

omit [CWStructure X] in
lemma readClosed (d : Over V g f) (a : Cochain (K V O) j) (ha : Primitive V O a) :
    coboundary (pullback f (L V O)) j (read V O d a) = 0 := by
  obtain ⟨e,U,_,hU⟩ := ha
  have hv : coboundary (K V O) j a ∈ vanishing (punctured V) (K V O) (j+1) :=
    hU.symm ▸ castSupport (Q := punctured V) (M := K V O) e U.val
  refine (((Compare.maps (K := K V O) (L := pullback f (L V O)) (total V d) j).2
    (coeffMap V O d)).1.2 a).trans ?_
  funext q
  exact hv (postcompose (total V d) q) (by
    intro y
    let x := realize q y
    change (d.val x).val ≠ 0
    intro he
    have hh : g.inner (f x) (d.val x).val (d.val x).val = 1 := (d.val x).property
    rw [he] at hh
    have hz := g.smul (f x) 0 (0 : ℝ) 0
    simp [hh] at hz)

omit [CWStructure X] in
lemma readRelative {P : Pair.{w}} {p : P.space ⟶ TopCat.of X} (d u : Over V g p)
    (a : Cochain (K V O) j) (he : ∀ x ∈ P.subspace, d.val x = u.val x) :
    read V O d a - read V O u a ∈ vanishing P (pullback p (L V O)) j := by
  intro q hq
  rw [Pi.sub_apply,sub_eq_zero]
  have eq : postcompose (total V d) q = postcompose (total V u) q := by
    apply (simplexEquiv _ _).injective
    apply ContinuousMap.ext
    intro y
    let x := realize q y
    exact congrArg (fun v : Loop.UnitFiber V g (p x) => (⟨p x,v.val⟩ : V.Total))
      (he x (hq y))
  exact eq_of_heq (depEval a eq)

variable {B : TopCat.{w}}

def overComp (d : Over V g f) (i : B ⟶ D) : Over V g (i ≫ f) :=
  ⟨fun x => d.val (i x), d.cont.comp i.hom.continuous⟩

def changeBase {p : B ⟶ TopCat.of X} {i : B ⟶ D} (h : i ≫ f = p) :
    pullback i (pullback f (L V O)) ≅ pullback p (L V O) := by
  subst p
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  rintro x y ⟨r⟩
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [Category.comp_id,Category.id_comp]
  rfl

def atId {M : System.{0,0,w} ℤ B} {N : System.{0,0,w} ℤ B} (e : M ⟶ N) :
    pullback (𝟙 B) M ⟶ N where
  app x := e.app x
  naturality := by
    rintro x y ⟨r⟩
    exact e.naturality (FundamentalGroupoid.fromPath (.mk r))

omit [CWStructure X] in
lemma readEnd (d : Over V g f) (i : B ⟶ D) {p : B ⟶ TopCat.of X}
    (u : Over V g p) (h : i ≫ f = p) (he : ∀ x, HEq (d.val (i x)) (u.val x))
    (a : Cochain (K V O) j) :
    pull i (K := pullback f (L V O)) (changeBase V O h).hom j (read V O d a) =
      read V O u a := by
  subst p
  have eq : overComp V d i = u := by
    have hh : (overComp V d i).val = u.val := funext fun x => eq_of_heq (he x)
    exact (show ∀ a b : Over V g (i ≫ f), a.val = b.val → a = b from by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ e
      cases e
      rfl) _ _ hh
  subst u
  funext q
  rfl

end Over

open P202Specs.RelativeSingularChains LocalHomology.Prism

/-- A relative cocycle on a cylinder has relatively cohomologous end
values, with the initial one transported along the cylinder tracks. -/
lemma compareEnds {D C : Pair.{w}} {M : System.{0,0,w} ℤ D.space}
    {N : System.{0,0,w} ℤ C.space}
    (T : C(unitInterval × D.space,C.space))
    (ht : ∀ t (x : D.subspace), T (t,x.val) ∈ C.subspace)
    (e : pullback (endpoint T 1) N ⟶ M) (n : ℕ) (z : Cochain N (n+1))
    (hz : z ∈ vanishing C N (n+1)) (hclosed : coboundary N (n+1) z = 0)
    (b : Cochain M (n+1))
    (h : exactIn M D.subspace D.subspace (n+1)
      (pull (endpoint T 0) (K := N) (η T N ≫ e) (n+1) z - b)) :
    exactIn M D.subspace D.subspace (n+1)
      (pull (endpoint T 1) (K := N) e (n+1) z - b) := by
  obtain ⟨y,⟨hy,_⟩,he⟩ := h
  let r := relBackward (P := D) (Q := C) T (A := M) (B := N) e ht n ⟨z,hz⟩
  have hv : r.val + y ∈ vanishing D M n := Submodule.add_mem _ r.property hy
  refine ⟨r.val + y,⟨hv,hv⟩,?_⟩
  rw [map_add,he,backward_succ T e n z,hclosed,map_zero,zero_add,add_sub_assoc]
  rfl

section Slide
variable {D C : Pair.{w}} (T : C(unitInterval × D.space,C.space))
    {f : C.space ⟶ TopCat.of X} {p q : D.space ⟶ TopCat.of X}

def slideIso (h₀ : endpoint T 0 ≫ f = p) (h₁ : endpoint T 1 ≫ f = q) :
    pullback p (L V O) ≅ pullback q (L V O) :=
  (changeBase V O h₀).symm ≪≫ homotopyIso (tracks T) (pullback f (L V O)) ≪≫
    changeBase V O h₁

omit [CWStructure X] in
lemma slideStart (h₀ : endpoint T 0 ≫ f = p) (h₁ : endpoint T 1 ≫ f = q)
    (d : Over V g f) (v : Over V g p)
    (he : ∀ x, HEq (d.val (endpoint T 0 x)) (v.val x)) (a : Cochain (K V O) j) :
    pull (endpoint T 0) (K := pullback f (L V O))
      (η T (pullback f (L V O)) ≫ (changeBase V O h₁).hom) j (read V O d a) =
    pull (𝟙 D.space) (K := pullback p (L V O)) (atId (slideIso V O T h₀ h₁).hom) j (read V O v a) := by
  rw [← readEnd V O d (endpoint T 0) v h₀ he a]
  subst p
  funext x
  rfl

omit [CWStructure X] in
lemma slide (ht : ∀ t (x : D.subspace), T (t,x.val) ∈ C.subspace)
    (h₀ : endpoint T 0 ≫ f = p) (h₁ : endpoint T 1 ≫ f = q)
    (d u : Over V g f) (v w : Over V g p) (r s : Over V g q)
    (hrim : ∀ x ∈ C.subspace, d.val x = u.val x)
    (hd : ∀ x, HEq (d.val (endpoint T 0 x)) (v.val x))
    (hu : ∀ x, HEq (u.val (endpoint T 0 x)) (w.val x))
    (hr : ∀ x, HEq (d.val (endpoint T 1 x)) (r.val x))
    (hs : ∀ x, HEq (u.val (endpoint T 1 x)) (s.val x))
    (hj : 0 < j) (a : Cochain (K V O) j) (ha : Primitive V O a)
    (b : Cochain (pullback q (L V O)) j)
    (h : exactIn (pullback q (L V O)) D.subspace D.subspace j
      (pull (𝟙 D.space) (K := pullback p (L V O)) (atId (slideIso V O T h₀ h₁).hom) j
        (read V O v a - read V O w a) - b)) :
    exactIn (pullback q (L V O)) D.subspace D.subspace j
      (read V O r a - (read V O s a + b)) := by
  cases j with
  | zero => omega
  | succ n =>
    have hz := readRelative V O (P := C) d u a hrim
    have hc : coboundary (pullback f (L V O)) (n+1) (read V O d a - read V O u a) = 0 := by
      rw [map_sub,readClosed V O d a ha,readClosed V O u a ha,sub_zero]
    rw [← sub_sub, ← readEnd V O d _ r h₁ hr a, ← readEnd V O u _ s h₁ hs a, ← map_sub]
    refine compareEnds (D := D) (C := C) (N := pullback f (L V O)) T ht
      (changeBase V O h₁).hom n _ hz hc b ?_
    rw [map_sub,slideStart V O T h₀ h₁ d v hd a,slideStart V O T h₀ h₁ u w hu a,← map_sub]
    exact h
end Slide

abbrev diskBase (c : Cell X j) : (referenceDiskPair.{w} j).space ⟶ TopCat.of X :=
  (characteristicPairMap j c).map ≫ stage X j

def asOver (d : Patch V g c) : Over V g (diskBase c) :=
  ⟨fun z => d.val z.down,d.cont.comp continuous_uliftDown⟩

abbrev frozen (j : ℕ) (x : X) : (referenceDiskPair.{w} j).space ⟶ TopCat.of X :=
  TopCat.ofHom (ContinuousMap.const _ x)

def stationary {x : X} (v : C(Disk j,Loop.UnitFiber V g x)) : Over V g (frozen j x) :=
  ⟨fun z => v z.down,
    ((FiberBundle.continuous_totalSpaceMk V.F V.E x).comp
      (continuous_subtype_val.comp (v.continuous.comp continuous_uliftDown))).subtype_mk _⟩

def FiberChange : Prop :=
  ∀ {Y : Type w} [TopologicalSpace Y] [CWStructure Y] (A : VBundle ℝ Y)
    (P : Orientation A) (g : A.Metric) (n : ℕ), 0 < n →
    ∀ a : Cochain (K A P) n, Primitive A P a →
    ∀ (x : Y) (v : Loop.UnitFiber A g x)
      (M : System.{0,0,w} ℤ (referenceDiskPair.{w} n).space)
      (e : pullback (frozen n x) (L A P) ≅ M)
      (b : cycles ℤ (referenceDiskPair.{w} n) M n),
    ∃ u : C(Disk n,Loop.UnitFiber A g x), (∀ z, u (boundaryInclusion n z) = v) ∧
      let U := (referenceDiskPair.{w} n).subspace
      exactIn M U U n
        (pull (𝟙 (referenceDiskPair.{w} n).space) (K := pullback (frozen n x) (L A P))
          (atId e.hom) n (read A P (stationary A u) a -
            read A P (stationary A (ContinuousMap.const (Disk n) v)) a) - b.val.val)

def tube (n : ℕ) : Pair.{w} :=
  ⟨TopCat.of (unitInterval × (referenceDiskPair.{w} n).space),
    {z | z.2 ∈ (referenceDiskPair.{w} n).subspace}⟩

def sweep (n : ℕ) : C(unitInterval × (referenceDiskPair.{w} n).space,(tube.{w} n).space) :=
  ContinuousMap.id _

def swapDown (n : ℕ) : C((tube.{w} n).space,Disk n × unitInterval) :=
  ⟨fun z => (z.2.down,z.1),(continuous_uliftDown.comp continuous_snd).prodMk continuous_fst⟩

def pathBase (c : Cell X j) : (tube.{w} j).space ⟶ TopCat.of X :=
  TopCat.ofHom ((characteristic X j c).comp ((expand j).comp (swapDown j)))

lemma starts (c : Cell X j) : endpoint (sweep j) 0 ≫ pathBase c =
    frozen j (characteristic X j c (Loop.center j)) := by
  ext z
  exact congrArg (characteristic X j c) (expand_zero z.down)

lemma ends (c : Cell X j) : endpoint (sweep j) 1 ≫ pathBase c = diskBase c := by
  ext z
  exact congrArg (characteristic X j c) (expand_one z.down)

omit [CWStructure X] in
lemma changeExact {Q : Pair.{w}} {M N : System.{0,0,w} ℤ Q.space} (e : M ⟶ N)
    (z : Cochain M j) (h : exactIn M Q.subspace Q.subspace j z) :
    exactIn N Q.subspace Q.subspace j (pull (𝟙 Q.space) (K := M) (atId e) j z) := by
  cases j with
  | zero =>
    change z = 0 at h
    rw [h,map_zero]
    rfl
  | succ n =>
    obtain ⟨y,⟨hy,_⟩,he⟩ := h
    subst z
    have hv : pull (𝟙 Q.space) (K := M) (atId e) n y ∈ vanishing Q N n :=
      (relativePull (𝟙 Q) (K := M) (L := N) (atId e) n ⟨y,hy⟩).property
    exact ⟨_,⟨hv,hv⟩,((Compare.maps (K := M) (L := N) (𝟙 Q.space) n).2 (atId e)).1.2 y⟩

def diskChange (c : Cell X j) :
    pullback (diskBase c) (L V O) ⟶ diskSystem V O c where
  app _ := 𝟙 _
  naturality := by
    rintro x y ⟨p⟩
    rw [Category.comp_id,Category.id_comp]
    rfl

lemma localOfFiber (realizeFiber : FiberChange.{w})
    (charts : ∀ {Y : Type w} [TopologicalSpace Y] [CWStructure Y]
      (A : VBundle ℝ Y) (g : A.Metric), 2 ≤ A.rank →
      ∀ (n : ℕ) (c : Cell Y n), Nonempty (Loop.Chart (Loop.unitInc A g) (characteristic Y n c))) :
    LocalChange.{w} := by
  intro Y _ _ A P g n hn a ha c u b
  have hr : 2 ≤ A.rank := by obtain ⟨e,_⟩ := ha; omega
  obtain ⟨T⟩ := charts A g hr n c
  let x := characteristic Y n c (Loop.center n)
  let e := slideIso A P (D := referenceDiskPair.{w} n) (C := tube.{w} n)
    (sweep n) (starts c) (ends c)
  obtain ⟨v,hv,hb⟩ := realizeFiber A P g n hn a ha x (u.val (Loop.center n))
    (pullback (diskBase c) (L A P)) e b
  obtain ⟨d,hd,h,hcont,h₀,h₁,hside⟩ := spread A u T v hv
  let moved : Over A g (pathBase c) :=
    ⟨fun z => h (swapDown n z), hcont.comp (swapDown n).continuous⟩
  let old : Over A g (pathBase c) :=
    ⟨fun z => u.val (expand n (swapDown n z)),
      u.cont.comp ((expand n).continuous.comp (swapDown n).continuous)⟩
  have side : ∀ z ∈ (tube.{w} n).subspace, moved.val z = old.val z := by
    intro z hz
    exact hside ⟨z.2.down.val,mem_sphere_zero_iff_norm.mpr hz⟩ z.1
  refine ⟨d,hd,?_⟩
  have result := slide A P (D := referenceDiskPair.{w} n) (C := tube.{w} n) (sweep n)
    (fun _ z => z.property) (starts c) (ends c)
    moved old (stationary A v) (stationary A (ContinuousMap.const (Disk n) (u.val (Loop.center n))))
    (asOver A d) (asOver A u) side (fun z => h₀ z.down)
    (fun z => depEval u.val (expand_zero z.down)) (fun z => h₁ z.down)
    (fun z => depEval u.val (expand_one z.down)) hn a ha b.val.val hb
  exact changeExact (Q := referenceDiskPair.{w} n) (diskChange A P c) _ result

section Constant
variable {Q : Pair.{w}} {M N R : System.{0,0,w} ℤ Q.space}

def changeCycle (e : M ⟶ N) (b : cycles ℤ Q M j) : cycles ℤ Q N j := by
  refine ⟨relativePull (𝟙 Q) (K := M) (L := N) (atId e) j b.val, LinearMap.mem_ker.mpr ?_⟩
  rw [(((Compare.pairs Q N j).2 (B := M) (𝟙 Q)).2 (atId e)).1 b.val,
    LinearMap.mem_ker.mp b.property,map_zero]

lemma transportDifference (d : M ≅ N) (e : M ≅ R) (b : cycles ℤ Q R j)
    (z : Cochain M j)
    (h : exactIn N Q.subspace Q.subspace j
      (pull (𝟙 Q.space) (K := M) (atId d.hom) j z -
        (changeCycle (Q := Q) (e.inv ≫ d.hom) b).val.val)) :
    exactIn R Q.subspace Q.subspace j
      (pull (𝟙 Q.space) (K := M) (atId e.hom) j z - b.val.val) := by
  have hh := changeExact (Q := Q) (d.inv ≫ e.hom) _ h
  rw [map_sub] at hh
  have back (s : Simplex Q.space j) : d.hom.app ⟨Top03Specs.LocalSingular.vertex s 0⟩ ≫
      (d.inv ≫ e.hom).app ⟨Top03Specs.LocalSingular.vertex s 0⟩ =
      e.hom.app ⟨Top03Specs.LocalSingular.vertex s 0⟩ := by simp
  have restore (s : Simplex Q.space j) :
      (e.inv ≫ d.hom).app ⟨Top03Specs.LocalSingular.vertex s 0⟩ ≫
      (d.inv ≫ e.hom).app ⟨Top03Specs.LocalSingular.vertex s 0⟩ =
      𝟙 (R.obj ⟨Top03Specs.LocalSingular.vertex s 0⟩) := by simp
  have h₁ : pull (𝟙 Q.space) (K := N) (atId (d.inv ≫ e.hom)) j
      (pull (𝟙 Q.space) (K := M) (atId d.hom) j z) =
      pull (𝟙 Q.space) (K := M) (atId e.hom) j z := by
    funext s
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (back s)) (z s)
  have h₂ : pull (𝟙 Q.space) (K := N) (atId (d.inv ≫ e.hom)) j
      (changeCycle (Q := Q) (e.inv ≫ d.hom) b).val.val = b.val.val := by
    funext s
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (restore s)) (b.val.val s)
  rw [h₁,h₂] at hh
  exact hh

end Constant

abbrev fiberSystem (n : ℕ) (x : X) :=
  constant (referenceDiskPair.{w} n).space ((L V O).obj ⟨x⟩)

def frozenIso (n : ℕ) (x : X) :
    pullback (frozen n x) (L V O) ≅ fiberSystem V O n x := by
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  rintro y z ⟨p⟩
  change (L V O).map (𝟙 ⟨x⟩) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
  rw [(L V O).map_id]

def FixedFiber : Prop :=
  ∀ {Y : Type w} [TopologicalSpace Y] [CWStructure Y] (A : VBundle ℝ Y)
    (P : Orientation A) (g : A.Metric) (n : ℕ), 0 < n →
    ∀ a : Cochain (K A P) n, Primitive A P a →
    ∀ (x : Y) (v : Loop.UnitFiber A g x)
      (b : cycles ℤ (referenceDiskPair.{w} n) (fiberSystem A P n x) n),
    ∃ u : C(Disk n,Loop.UnitFiber A g x), (∀ z, u (boundaryInclusion n z) = v) ∧
      let U := (referenceDiskPair.{w} n).subspace
      exactIn (fiberSystem A P n x) U U n
        (pull (𝟙 (referenceDiskPair.{w} n).space) (K := pullback (frozen n x) (L A P))
          (atId (frozenIso A P n x).hom) n (read A P (stationary A u) a -
            read A P (stationary A (ContinuousMap.const (Disk n) v)) a) - b.val.val)

lemma fiberOfFixed (fixed : FixedFiber.{w}) : FiberChange.{w} := by
  intro Y _ _ A P g n hn a ha x v M e b
  let d := frozenIso A P n x
  obtain ⟨u,hu,he⟩ := fixed A P g n hn a ha x v
    (changeCycle (Q := referenceDiskPair.{w} n) (e.inv ≫ d.hom) b)
  exact ⟨u,hu,transportDifference (Q := referenceDiskPair.{w} n) d e b _ he⟩

lemma modifyOfFixed (fixed : FixedFiber.{w})
    (charts : ∀ {Y : Type w} [TopologicalSpace Y] [CWStructure Y]
      (A : VBundle ℝ Y) (g : A.Metric), 2 ≤ A.rank →
      ∀ (n : ℕ) (c : Cell Y n), Nonempty (Loop.Chart (Loop.unitInc A g) (characteristic Y n c))) :
    modifyType.{w} :=
  modifyOfLocal (localOfFiber (fiberOfFixed fixed) charts)

end Modification
end JointTopology.EulerOb.Angular

namespace JointTopology.EulerOb.Angular.Modification
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains P202Specs.CellularChains
open BundleOrientationSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe w
private lemma zeroTimes {T : Type*} [AddCommGroup T] (d : ℤ) : d • (0 : T) = 0 := smul_zero d
attribute [-instance] AddCommGroup.toIntModule

/-- Split off the image of the outgoing differential and choose lifts
along the incoming one. Both images are free over the integers. -/
lemma factorExact {A B C : ModuleCat.{w} ℤ} {M : ModuleCat.{0} ℤ}
    [Module.Free ℤ B] [Module.Free ℤ C]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (h : f.range = g.ker)
    (a : A →ₗ[ℤ] M) (ha : ∀ x, f x = 0 → a x = 0) :
    ∃ b : B →ₗ[ℤ] M, ∀ x, b (f x) = a x := by
  let := P103.Ch11.ArbitraryRankPIDSubmodules.free_submodule ℤ _ g.range
  let := P103.Ch11.ArbitraryRankPIDSubmodules.free_submodule ℤ _ f.range
  obtain ⟨s,hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨t,ht⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let p : B →ₗ[ℤ] B := LinearMap.id - s.comp g.rangeRestrict
  have hp (x : B) : p x ∈ f.range := by
    rw [h,← g.ker_rangeRestrict]
    apply LinearMap.mem_ker.mpr
    change g.rangeRestrict (x - s (g.rangeRestrict x)) = 0
    rw [map_sub,← LinearMap.comp_apply,hs,LinearMap.id_apply,sub_self]
  have fixp (x : A) : p (f x) = f x := by
    have hz : f x ∈ g.rangeRestrict.ker := by
      rw [g.ker_rangeRestrict,← h]
      exact ⟨x,rfl⟩
    change f x - s (g.rangeRestrict (f x)) = _
    rw [LinearMap.mem_ker.mp hz,map_zero,sub_zero]
  let r := p.codRestrict f.range hp
  refine ⟨a.comp (t.comp r),fun x => ?_⟩
  change a (t (r (f x))) = a x
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply ha
  rw [map_sub,sub_eq_zero]
  exact (congrArg Subtype.val (LinearMap.congr_fun ht (r (f x)))).trans (fixp x)

lemma exactBelow (K : ChainComplex (ModuleCat.{w} ℤ) ℤ) (i j : ℤ)
    (e : (ComplexShape.down ℤ).Rel i j)
    [Module.Free ℤ (K.X j)] [Module.Free ℤ (K.X ((ComplexShape.down ℤ).next j))]
    (h : Limits.IsZero (K.homology j)) (M : ModuleCat.{0} ℤ)
    (a : K.X i →ₗ[ℤ] M) (ha : ∀ x : (K.sc i).g.hom.ker, a x.val = 0) :
    ∃ b : K.X j →ₗ[ℤ] M, ∀ x, b (K.d i j x) = a x := by
  have he := (K.sc j).moduleCat_exact_iff_range_eq_ker.mp
    ((K.sc j).exact_iff_isZero_homology.mpr h)
  change (K.d ((ComplexShape.down ℤ).prev j) j).hom.range =
    (K.d j ((ComplexShape.down ℤ).next j)).hom.ker at he
  rw [(ComplexShape.down ℤ).prev_eq' e] at he
  refine factorExact (A := K.X i) (B := K.X j)
    (C := K.X ((ComplexShape.down ℤ).next j)) (M := M) _ _ he a ?_
  intro x hx
  apply ha ⟨x,?_⟩
  apply LinearMap.mem_ker.mpr
  change K.d i ((ComplexShape.down ℤ).next i) x = 0
  rw [(ComplexShape.down ℤ).next_eq' e]
  exact hx

lemma killCycles (K : ChainComplex (ModuleCat.{w} ℤ) ℤ) (i : ℤ) (M : ModuleCat.{0} ℤ)
    (a : K.X i →ₗ[ℤ] M) (ha : ∀ y, a ((K.sc i).f y) = 0)
    (z : (K.sc i).g.hom.ker) (hz : Function.Surjective (fun d : ℤ => d • cycleValue K i z))
    (h : a z.val = 0) :
    ∀ x : (K.sc i).g.hom.ker, a x.val = 0 := by
  intro x
  obtain ⟨d,hd⟩ := hz (cycleValue K i x)
  have eq : Submodule.Quotient.mk x = (Submodule.Quotient.mk (d • z) :
      (K.sc i).g.hom.ker ⧸ (K.sc i).moduleCatToCycles.range) := by
    apply (K.sc i).moduleCatHomologyIso.toLinearEquiv.symm.injective
    rw [Submodule.Quotient.mk_smul,map_zsmul]
    exact hd.symm
  obtain ⟨y,hy⟩ := (Submodule.Quotient.eq _).mp eq
  have he : (K.sc i).f y = x.val - d • z.val := congrArg Subtype.val hy
  have hh := ha y
  rw [he,map_sub,map_zsmul,h,zeroTimes,sub_zero] at hh
  exact hh

open ThomClass (constC functional chainAt kerAt functional_single functional_d functional_ext
  chainPush kerMap kerMap_class push_single cycleValue_surj)
open LocalSystems ThomSpec CupCapSpec P202Specs.CohomologyPairs
open BundleOrientation (project)

def duality (P : Pair.{w}) (M : ModuleCat.{0} ℤ) (n : ℕ) :
    constC P M n ≃ₗ[ℤ] (relativeCochains ℤ M P).X (n : ℤ) :=
  (((Compare.constants M n).2.1 P).2.choose).trans (quotientCochainsEquiv ℤ M P n).symm

lemma killsBoundaries (P : Pair.{w}) (M : ModuleCat.{0} ℤ) (n : ℕ)
    (a : constC P M n) (ha : relativeCoboundary P (constant P.space M) n a = 0) :
    ∀ y, functional P M n a (((ordinary ℤ ℤ P).sc (n : ℤ)).f y) = 0 := by
  let K := ordinary ℤ ℤ P
  change ∀ y, functional P M n a (K.d ((ComplexShape.down ℤ).prev n) n y) = 0
  rw [show (ComplexShape.down ℤ).prev n = ((n+1 : ℕ) : ℤ) from
    (ComplexShape.down ℤ).prev_eq' (by simp)]
  intro y
  have h := (functional_d P M n a y).symm
  rw [ha] at h
  exact h.trans (show (show chainAt P (n+1) →ₗ[ℤ] M from duality P M (n+1) 0) y = 0 by rw [map_zero]; rfl)

lemma detectDisk (n : ℕ) (M : ModuleCat.{0} ℤ)
    (a : constC (referenceDiskPair.{w} (n+1)) M (n+1))
    (ha : relativeCoboundary _ (constant _ M) (n+1) a = 0)
    (z : kerAt (referenceDiskPair.{w} (n+1)) (n+1))
    (hz : Function.Surjective (fun d : ℤ => d • cycleValue
      (ordinary ℤ ℤ (referenceDiskPair.{w} (n+1))) (n+1 : ℕ) z))
    (h : functional _ M (n+1) a z.val = 0) :
    let P := referenceDiskPair.{w} (n+1)
    exactIn (constant P.space M) P.subspace P.subspace (n+1) a.val := by
  let P := referenceDiskPair.{w} (n+1)
  let K := ordinary ℤ ℤ P
  have hall := killCycles K (n+1 : ℕ) M (functional P M (n+1) a)
    (killsBoundaries P M (n+1) a ha) z hz h
  have hz' : Limits.IsZero (K.homology n) :=
    (P202.Homology.DiskBridge.referenceDiskHomology.{0,0,w} ℤ ℤ (n+1) n).2 (by omega)
  let free (k : ℤ) : Module.Free ℤ (K.X k) :=
    P202.CohomologyExcisionMV.relative_ordinary_free ℤ P k
  let := free n
  let := free ((ComplexShape.down ℤ).next n)
  obtain ⟨b,hb⟩ := exactBelow K (n+1 : ℕ) n (by simp) hz' M (functional P M _ a) hall
  let c := (duality P M n).symm b
  have he : relativeCoboundary P (constant P.space M) n c = a := by
    apply (duality P M (n+1)).injective
    change functional P M (n+1) _ = functional P M (n+1) a
    apply LinearMap.ext
    intro y
    refine (functional_d P M n c y).trans ?_
    have ee : functional P M n c = b := (duality P M n).apply_symm_apply b
    rw [ee]
    exact hb y
  exact ⟨c.val,⟨c.property,c.property⟩,congrArg Subtype.val he⟩
end JointTopology.EulerOb.Angular.Modification

namespace JointTopology.EulerOb.Angular.Modification
open P202Specs.Topology BasicFundamentalGroups Bundles JointTopology.Homotopy CategoryTheory
open P202.Cellular P202Specs.CellularChains
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe w

/-- A rotated integer power sends the specified pole to the old section
value. The rotation disappears when the loop is normalized. -/
lemma circleInsert (hc : circleType) (p x : S 2) (d : ℤ) :
    ∃ f : C(S 2,S 2), f p = x ∧ Degree f d := by
  obtain ⟨e,w,ht,hw,hd⟩ := hc
  let b := e x / (e p)^d
  let f : C(S 2,S 2) := ⟨fun z => e.symm (b * (e z)^d),by fun_prop⟩
  refine ⟨f,by simp [f,b],?_⟩
  let a := Loop.around (⟨e ∘ f,e.continuous.comp f.continuous⟩ : C(S 2,Circle))
  let l : C(unitInterval,ℝ) := ⟨fun t => (d:ℝ)*t.val, by fun_prop⟩
  have eq : ∀ t, circleCover (l t) = BCircle.Spec.normalize a t := by
    intro t
    change Circle.exp (2 * Real.pi * ((d:ℝ) * t.val)) =
      e (f (Loop.positive t)) / e (f (Loop.positive 0))
    simp only [f,ContinuousMap.coe_mk, Homeomorph.apply_symm_apply,ht,Path.source,
      one_zpow,mul_one,mul_div_cancel_left]
    change _ = Circle.exp (2 * Real.pi * t.val) ^ d
    rw [← Circle.exp_zsmul,zsmul_eq_mul]
    congr 1
    ring
  have h := hw (BCircle.Spec.normalize a) l eq (by simp [l])
  have he : (w (loopClass (BCircle.Spec.normalize a))).toAdd = d := by
    apply Int.cast_injective (α := ℝ)
    simpa [l] using h
  exact he ▸ (show Degree f (w (loopClass (BCircle.Spec.normalize a))).toAdd from hd f)

lemma basedDegree (hc : circleType) (hh : higherType) (desc : HCubeSphere.Spec.descent.{0})
    (n : ℕ) (p x : S (n+2)) (d : ℤ) :
    ∃ f : C(S (n+2),S (n+2)), f p = x ∧ Degree f d := by
  cases n with
  | zero => exact circleInsert hc p x d
  | succ m =>
    obtain ⟨q,hq⟩ := (hh m p).1
    obtain ⟨D,hD⟩ := (hh m p).2 q hq x
    obtain ⟨F,hF,_,hs,_⟩ := desc (m+1) p q.val hq.1 hq.2.1 hq.2.2 _ x
    obtain ⟨f,hf⟩ := hs (D.symm d).toMul
    have e : cubeMap f q = F f := Subtype.ext (hF f).symm
    refine ⟨f.map,f.point,?_⟩
    have h := hD f
    rw [e,show cubeClass (F f) = (D.symm d).toMul from hf] at h
    simpa using h

open P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.RelativeFundamentalClass (boundaryPair)
open P202.Homology.CellularDegrees.ConnectingBridge P202.Homology.CellularDegrees.PositiveComparison
open HomologicalComplex
open HDiskClass.Spec (H R)
open scoped OnePoint

abbrev pointed {Y : Type} [TopologicalSpace Y] (y : Y) := boundaryPair Y {y}
abbrev markedH {Y : Type} [TopologicalSpace Y] (n : ℕ) (y : Y) := (R n).obj (pointed y)

def markIso {Y : Type} [TopologicalSpace Y] (n : ℕ) (y : Y) :
    (H (n+1)).obj (TopCat.of Y) ≅ markedH (n+1) y := by
  letI : Unique (pointed y).sub := ⟨⟨⟨y,rfl⟩⟩,fun a => Subtype.ext a.property⟩
  exact singletonSubspaceProjectionIso ℤ ℤ (pointed y) (n+1) (by omega)

def pointedMap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y} {q : Z}
    (f : C(Y,Z)) (h : f p = q) : pointed p ⟶ pointed q :=
  ⟨TopCat.ofHom f,fun a ha => (congrArg f (show a = p from ha)).trans h⟩

lemma markNatural {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y} {q : Z}
    (n : ℕ) (f : C(Y,Z)) (h : f p = q) :
    (markIso n p).hom ≫ (R (n+1)).map (pointedMap f h) =
      (H (n+1)).map (TopCat.ofHom f) ≫ (markIso n q).hom := by
  let K := ordinaryFunctor.{0,0,0} ℤ ℤ
  have e := congrArg (fun t => homologyMap t ((n+1 : ℕ) : ℤ)) (projection_map K (pointedMap f h))
  rw [homologyMap_comp,homologyMap_comp] at e
  exact e

lemma degreeAction {n : ℕ} (f : C(S (n+2),S (n+2))) {d : ℤ} (hf : Degree f d)
    (z : (H (n+1)).obj (TopCat.of (S (n+2)))) :
    (H (n+1)).map (TopCat.ofHom f) z = d • z := by
  unfold Degree DiskDegree.B at hf
  rw [show ((n+2 : ℕ) : ℤ)-1 = ((n+1 : ℕ) : ℤ) by omega] at hf
  let T := TopCat.of (S (n+2))
  let := reducedToOrdinary_homology_isIso ℤ ℤ T n
  let e := asIso (homologyMap (reducedToOrdinary ℤ ℤ T) ((n+1 : ℕ) : ℤ))
  obtain ⟨a,rfl⟩ := e.toLinearEquiv.surjective z
  have h := reducedToOrdinary_homology_natural ℤ ℤ (TopCat.ofHom f) ((n+1 : ℕ) : ℤ)
  have t := congrArg (fun k => ModuleCat.Hom.hom k a) h
  refine t.symm.trans ?_
  exact (congrArg e.hom (hf a)).trans (map_zsmul e.hom.hom _ _)

def DiskCollapse : Prop :=
  ∀ (n : ℕ) (y : S (n+2)) (f : referenceDiskPair.{0} (n+1) ⟶ pointed y),
    Function.Surjective f.map →
    (∀ x, f.map x = y ↔ x ∈ (referenceDiskPair (n+1)).subspace) →
    (∀ x z, f.map x = f.map z → x = z ∨ f.map x = y) →
    IsIso ((R (n+1)).map f)

def fromDisk {Y : Type} [TopologicalSpace Y] {y : Y} {j : ℕ}
    (u : C(Disk j,Y)) (hu : ∀ z, u (boundaryInclusion j z) = y) :
    referenceDiskPair.{0} j ⟶ pointed y where
  map := TopCat.ofHom ⟨fun t => u t.down,u.continuous.comp continuous_uliftDown⟩
  mapsTo := fun z hz => hu ⟨z.down.val,mem_sphere_zero_iff_norm.mpr hz⟩

lemma collapseDisk (hd : HCubeSphere.Spec.disk) (ho : HCubeSphere.Spec.oriented)
    (hc : DiskCollapse) (n : ℕ) :
    ∃ (p : S (n+2)) (u : C(Disk (n+1),S (n+2)))
      (hu : ∀ z, u (boundaryInclusion (n+1) z) = p),
      IsIso ((R (n+1)).map (fromDisk u hu)) := by
  obtain ⟨e,he⟩ := hd (n+1)
  obtain ⟨i,_,q,hq,hp,hi,_⟩ := ho n
  let u := q.comp (⟨e.symm,e.symm.continuous⟩ : C(Disk (n+1),_))
  have h (x : Disk (n+1)) : u x = i ∞ ↔ ‖x.val‖ = 1 := by
    rw [show u x = q (e.symm x) from rfl,hp,← he,e.apply_symm_apply]
    exact mem_sphere_zero_iff_norm
  have hu : ∀ z, u (boundaryInclusion (n+1) z) = i ∞ :=
    fun z => (h _).mpr (mem_sphere_zero_iff_norm.mp z.property)
  refine ⟨i ∞,u,hu,hc n _ _ ?_ (fun x => h x.down) ?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact ⟨ULift.up (e x),congrArg q (e.symm_apply_apply _)⟩
  · intro x y hxy
    exact (hi (e.symm x.down) (e.symm y.down) hxy).imp_left
      (fun t => ULift.ext (e.symm.injective t))

/-- Collapse the rim and choose the sign of the degree with respect
to the actual image of the given relative generator. -/
lemma hitSphere (hc : circleType) (hh : higherType) (desc : HCubeSphere.Spec.descent.{0})
    (hd : HCubeSphere.Spec.disk) (ho : HCubeSphere.Spec.oriented) (hiso : DiskCollapse)
    (n : ℕ) (x : S (n+2)) (k : (R (n+1)).obj (referenceDiskPair.{0} (n+1)))
    (hk : DiskDegree.Gen k) (z : markedH (n+1) x) :
    ∃ (u : C(Disk (n+1), S (n+2))) (hu : ∀ t, u (boundaryInclusion (n+1) t) = x),
      (R (n+1)).map (fromDisk u hu) k = z := by
  obtain ⟨p,q,hq,h⟩ := collapseDisk hd ho hiso n
  let E := asIso ((R (n+1)).map (fromDisk q hq)) ≪≫ (markIso n p).symm ≪≫ markIso n x
  obtain ⟨y,rfl⟩ := E.toLinearEquiv.surjective z
  obtain ⟨d,rfl⟩ := hk.2 y
  obtain ⟨f,hf,he⟩ := basedDegree hc hh desc n p x d
  let a := (markIso n p).inv ((R (n+1)).map (fromDisk q hq) k)
  have ha : (R (n+1)).map (fromDisk q hq) k = (markIso n p).hom a :=
    (Iso.inv_hom_id_apply _ _).symm
  refine ⟨f.comp q,fun t => (congrArg f (hq t)).trans hf,?_⟩
  change (R (n+1)).map (fromDisk q hq ≫ pointedMap f hf) k = E.toLinearEquiv (d • k)
  rw [Functor.map_comp,ModuleCat.comp_apply,ha, map_zsmul]
  have nat := congrArg (fun t => ModuleCat.Hom.hom t a) (markNatural n f hf)
  refine nat.trans ?_
  change (markIso n x).hom ((H (n+1)).map (TopCat.ofHom f) a) = _
  rw [degreeAction f he,map_zsmul]
  rfl

def CanHit : Prop :=
  ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y], Nonempty (Y ≃ₜ S (n+2)) →
    ∀ (x : Y) (k : (R (n+1)).obj (referenceDiskPair.{0} (n+1))), DiskDegree.Gen k →
    ∀ z : markedH (n+1) x, ∃ (u : C(Disk (n+1), Y))
      (hu : ∀ t, u (boundaryInclusion (n+1) t) = x),
      (R (n+1)).map (fromDisk u hu) k = z

lemma canHitOf (hc : circleType) (hh : higherType) (desc : HCubeSphere.Spec.descent.{0})
    (hd : HCubeSphere.Spec.disk) (ho : HCubeSphere.Spec.oriented) (hiso : DiskCollapse) :
    CanHit := by
  rintro n Y _ ⟨e⟩ x k hk z
  let g := (⟨e,e.continuous⟩ : C(Y,S (n+2)))
  let g' := (⟨e.symm,e.symm.continuous⟩ : C(S (n+2),Y))
  let i := pointedMap g (show g x = e x from rfl)
  let j := pointedMap g' (e.symm_apply_apply x)
  obtain ⟨u,hu,h⟩ := hitSphere hc hh desc hd ho hiso n (e x) k hk ((R (n+1)).map i z)
  refine ⟨g'.comp u,fun t => (congrArg g' (hu t)).trans (e.symm_apply_apply x),?_⟩
  have hi : i ≫ j = 𝟙 (pointed x) := by
    apply PairMap.ext
    ext y
    exact e.symm_apply_apply y
  change (R (n+1)).map (fromDisk u hu ≫ j) k = _
  rw [Functor.map_comp,ModuleCat.comp_apply,h,← ModuleCat.comp_apply,← Functor.map_comp,hi,
    (R (n+1)).map_id]
  rfl
end JointTopology.EulerOb.Angular.Modification

namespace JointTopology.EulerOb.Angular.Modification
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202Specs.SingularChains P202.Cellular
open BundleOrientationSpec BundleOrientation
open JointTopology.Homotopy.HDiskClass.Spec (R)
open ThomClass (constC functional chainAt kerAt functional_single functional_d functional_ext
  chainPush kerMap kerMap_class push_single cycleValue_surj push_project)
open LocalSystems ThomSpec CupCapSpec
open Top03Specs.LocalSingular (postcompose)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [-instance] AddCommGroup.toIntModule
universe w

/-- Homeomorphisms used to compare small and lifted relative chains. -/
structure RaisePair (P : Pair.{0}) (Q : Pair.{w}) where
  base : P.space ≃ₜ Q.space
  side : P.sub ≃ₜ Q.sub
  comm : ∀ z : P.sub, base z.val = (side z).val

namespace RaisePair
variable {P P' : Pair.{0}} {Q Q' : Pair.{w}} (e : RaisePair P Q)
abbrev chains := raiseD e.base e.side e.comm
def hom (n : ℕ) : relativeHomology ℤ ℤ P n ≃ₗ[ℤ] relativeHomology ℤ ℤ Q n :=
  (compare_degree e.base e.side e.comm n).choose

lemma onCycle (n : ℕ) (z : kerAt P n) :
    ∃ w : kerAt Q n, w.val = e.chains n z.val ∧
      e.hom n (cycleValue (ordinary ℤ ℤ P) n z) = cycleValue (ordinary ℤ ℤ Q) n w :=
  (compare_degree e.base e.side e.comm n).choose_spec z

lemma commute (d : RaisePair P' Q') (f : P ⟶ P') (g : Q ⟶ Q')
    (he : ∀ x, g.map (e.base x) = d.base (f.map x)) (n : ℕ) (a : chainAt P n) :
    (chainPush g).f n (e.chains n a) = d.chains n ((chainPush f).f n a) := by
  obtain ⟨c,hc⟩ := Submodule.Quotient.mk_surjective _ (coords P n a)
  have hh := (coords P n).injective ((coords_project P _ c).trans hc)
  subst a
  clear hc
  unfold chains
  rw [raise_project, push_project, push_project, raise_project]
  apply congrArg (project Q')
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,Finsupp.mapDomain_add,ha,hb]
  | single s r =>
    rw [single,Finsupp.mapDomain_single,Finsupp.mapDomain_single,single]
    congr 1
    apply (simplexEquiv Q'.space n).injective
    rw [P202.SingularChains.simplexEquiv_postcomp]
    simp only [simplex,Equiv.trans_apply,Equiv.apply_symm_apply]
    rw [P202.SingularChains.simplexEquiv_postcomp]
    ext t
    exact he _

lemma natural (d : RaisePair P' Q') (f : P ⟶ P') (g : Q ⟶ Q')
    (he : ∀ x, g.map (e.base x) = d.base (f.map x)) (n : ℕ) (a : (R n).obj P) :
    (R n).map g (e.hom n a) = d.hom n ((R n).map f a) := by
  obtain ⟨z,rfl⟩ := cycleValue_surj (ordinary ℤ ℤ P) n a
  obtain ⟨b,hb,h⟩ := e.onCycle n z
  obtain ⟨c,hc,h'⟩ := d.onCycle n (kerMap (chainPush f) n z)
  change HomologicalComplex.homologyMap (chainPush g) _ _ =
    d.hom n (HomologicalComplex.homologyMap (chainPush f) _ _)
  rw [h,kerMap_class,kerMap_class,h']
  apply congrArg (cycleValue (ordinary ℤ ℤ Q') n)
  apply Subtype.ext
  change (chainPush g).f n b.val = c.val
  rw [hb,hc,e.commute d f g he]
  rfl
end RaisePair

def diskRaise (j : ℕ) : RaisePair (referenceDiskPair.{0} j) (referenceDiskPair.{w} j) where
  base := (referenceDiskHomeomorph _).trans (referenceDiskHomeomorph _).symm
  side := {
    toFun := fun z => ⟨ULift.up z.val.down,z.property⟩
    invFun := fun z => ⟨ULift.up z.val.down,z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_uliftUp.comp
      (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := (continuous_uliftUp.comp
      (continuous_uliftDown.comp continuous_subtype_val)).subtype_mk _ }
  comm _ := rfl

variable {Y : Type} [TopologicalSpace Y]
def marked (y : Y) : Pair.{w} := ⟨TopCat.of (ULift.{w} Y),{z | z.down = y}⟩

def pointRaise (y : Y) : RaisePair (pointed y) (marked.{w} y) where
  base := Homeomorph.ulift.symm
  side := {
    toFun := fun z => ⟨ULift.up z.val,z.property⟩
    invFun := fun z => ⟨z.val.down,z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _ }
  comm _ := rfl

def insertMap {n : ℕ} {y : Y} (u : C(Disk n,Y))
    (hu : ∀ z, u (boundaryInclusion n z) = y) :
    referenceDiskPair.{w} n ⟶ marked.{w} y where
  map := TopCat.ofHom ⟨fun z => ULift.up (u z.down),
    continuous_uliftUp.comp (u.continuous.comp continuous_uliftDown)⟩
  mapsTo := fun z hz => hu ⟨z.down.val,mem_sphere_zero_iff_norm.mpr hz⟩

lemma hitUp (hit : CanHit) (n : ℕ) (e : Nonempty (Y ≃ₜ S (n+2))) (y : Y) :
    ∃ k : (R (n+1)).obj (referenceDiskPair.{w} (n+1)),
      Function.Surjective (fun d : ℤ => d • k) ∧
      ∀ z : (R (n+1)).obj (marked.{w} y),
        ∃ (u : C(Disk (n+1),Y)) (hu : ∀ t, u (boundaryInclusion (n+1) t) = y),
          (R (n+1)).map (insertMap u hu) k = z := by
  obtain ⟨l⟩ := (P202.Homology.DiskBridge.referenceDiskHomology.{0,0,0} ℤ ℤ
    (n+1) (n+1)).1 rfl
  let k := l.symm 1
  have hk : DiskDegree.Gen k := by
    have h : (fun d : ℤ => d • k) = l.symm := by
      funext d
      unfold k
      rw [← map_zsmul,zsmul_eq_mul,Int.cast_id,mul_one]
    rw [DiskDegree.Gen,h]
    exact l.symm.bijective
  let b := diskRaise.{w} (n+1)
  let p := pointRaise.{w} y
  refine ⟨b.hom (n+1) k,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := (b.hom (n+1)).surjective z
    obtain ⟨d,rfl⟩ := hk.2 x
    exact ⟨d,(map_zsmul (b.hom (n+1)) _ _).symm⟩
  · intro z
    obtain ⟨x,rfl⟩ := (p.hom (n+1)).surjective z
    obtain ⟨u,hu,h⟩ := hit n Y e y k hk x
    exact ⟨u,hu,(b.natural p (fromDisk u hu) (insertMap u hu) (fun _ => rfl) _ k).trans
      (congrArg (p.hom _) h)⟩

lemma equalAt (P : Pair.{w}) (M : ModuleCat.{0} ℤ) (n : ℕ)
    (a : constC P M n) (ha : relativeCoboundary P (constant P.space M) n a = 0)
    (x y : kerAt P n)
    (h : cycleValue (ordinary ℤ ℤ P) n x = cycleValue (ordinary ℤ ℤ P) n y) :
    functional P M n a x.val = functional P M n a y.val := by
  let K := ordinary ℤ ℤ P
  have he := (K.sc n).moduleCatHomologyIso.toLinearEquiv.symm.injective h
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq _).mp he
  have eq : (K.sc n).f z = x.val - y.val := congrArg Subtype.val hz
  have hh := killsBoundaries P M n a ha z
  rw [eq,map_sub] at hh
  exact sub_eq_zero.mp hh

lemma pullValue {P Q : Pair.{w}} (f : P ⟶ Q) (M : ModuleCat.{0} ℤ) (n : ℕ)
    (a : constC Q M n) (z : chainAt P n) :
    functional P M n (relativePull f (L := constant P.space M) (K := constant Q.space M)
      (𝟙 _) n a) z = functional Q M n a ((chainPush f).f n z) := by
  suffices h : functional P M n (relativePull f (L := constant P.space M)
      (K := constant Q.space M) (𝟙 _) n a) =
      (functional Q M n a).comp ((chainPush f).f n).hom from DFunLike.congr_fun h z
  apply functional_ext
  intro s
  rw [functional_single,LinearMap.comp_apply]
  change _ = functional Q M n a ((chainPush f).f n (project P (Finsupp.single s 1)))
  rw [push_single,functional_single]
  rfl

lemma realizeMarked (hit : CanHit) (n : ℕ) (e : Nonempty (Y ≃ₜ S (n+2))) (y : Y)
    (M : ModuleCat.{0} ℤ) (a : constC (marked.{w} y) M (n+1))
    (ha : relativeCoboundary _ (constant _ M) (n+1) a = 0)
    (gen : ∀ m : M, ∃ z : kerAt (marked.{w} y) (n+1), functional _ M _ a z.val = m)
    (b : cycles ℤ (referenceDiskPair.{w} (n+1)) (constant _ M) (n+1)) :
    ∃ (u : C(Disk (n+1),Y)) (hu : ∀ t, u (boundaryInclusion (n+1) t) = y),
      let P := referenceDiskPair.{w} (n+1)
      exactIn (constant P.space M) P.subspace P.subspace (n+1)
        (pull (insertMap u hu).map (L := constant P.space M)
          (K := constant (marked.{w} y).space M) (𝟙 _) (n+1) a.val - b.val.val) := by
  let P := referenceDiskPair.{w} (n+1)
  let Q := marked.{w} y
  obtain ⟨k,hk,hf⟩ := hitUp.{w} hit n e y
  obtain ⟨z,rfl⟩ := cycleValue_surj (ordinary ℤ ℤ P) (n+1 : ℕ) k
  obtain ⟨c,hc⟩ := gen (functional P M _ b.val z.val)
  obtain ⟨u,hu,he⟩ := hf (cycleValue (ordinary ℤ ℤ Q) (n+1 : ℕ) c)
  let f := insertMap.{w} u hu
  let g : pullback f.map (constant Q.space M) ⟶ constant P.space M := 𝟙 _
  let t := relativePull f (K := constant Q.space M) (L := constant P.space M) g (n+1) a
  have ht : relativeCoboundary P (constant P.space M) (n+1) t = 0 := by
    unfold t
    rw [(((Compare.pairs P (constant P.space M) (n+1)).2 (B := constant Q.space M)
      f).2 g).1,ha,map_zero]
  refine ⟨u,hu,detectDisk n M (t - b.val) ?_ z hk ?_⟩
  · rw [map_sub,ht,LinearMap.mem_ker.mp b.property,sub_zero]
  · have heq : cycleValue (ordinary ℤ ℤ Q) (n+1 : ℕ)
        (kerMap (chainPush f) (n+1 : ℕ) z) = cycleValue (ordinary ℤ ℤ Q) (n+1 : ℕ) c :=
      (kerMap_class (chainPush f) (n+1 : ℕ) z).symm.trans he
    have hv : functional P M (n+1) t z.val = functional P M (n+1) b.val z.val :=
      (pullValue f M _ a z.val).trans ((equalAt Q M _ a ha _ c heq).trans hc)
    unfold functional
    rw [map_sub]
    exact sub_eq_zero.mpr hv

section AngularFiber
open BOrientationSpec Bundles
variable {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
  (O : Orientation V) {g : V.Metric} {x : X} {j : ℕ}
  (v : Loop.UnitFiber V g x)

def unitOver : Over V g (TopCat.ofHom (ContinuousMap.const (marked.{w} v).space x)) where
  val z := z.down
  cont := ((FiberBundle.continuous_totalSpaceMk V.F V.E x).comp
    (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _

def baseOver : Over V g (TopCat.ofHom (ContinuousMap.const (marked.{w} v).space x)) where
  val _ := v
  cont := continuous_const (y := Loop.unitInc V g x v)

def reducedRead (a : Cochain (K V O) j) :
    constC (marked.{w} v) ((L V O).obj ⟨x⟩) j :=
  ⟨read V O (unitOver V v) a - read V O (baseOver V v) a, by
    intro s hs
    exact readRelative V O (P := marked.{w} v) (unitOver V v) (baseOver V v) a
      (fun z h => show z.down = v from h) s hs⟩

lemma fixedOfGenerator (hit : CanHit)
    (homeo : ∀ {Y : Type w} [TopologicalSpace Y] [CWStructure Y] (A : VBundle ℝ Y)
      (m : A.Metric) (x : Y), Nonempty (Loop.UnitFiber A m x ≃ₜ S A.rank))
    (gen : ∀ {Y : Type w} [TopologicalSpace Y] [CWStructure Y] (A : VBundle ℝ Y)
      (P : Orientation A) (m : A.Metric) (n : ℕ)
      (a : Cochain (K A P) (n+1)), Primitive A P a →
      ∀ (y : Y) (v : Loop.UnitFiber A m y),
      let M := (L A P).obj ⟨y⟩
      relativeCoboundary _ (constant _ M) (n+1) (reducedRead A P v a) = 0 ∧
      ∀ t : M, ∃ z : kerAt (marked.{w} v) (n+1),
        functional _ M _ (reducedRead A P v a) z.val = t) : FixedFiber.{w} := by
  intro Y _ _ A P m n hn a ha y v b
  cases n with
  | zero => omega
  | succ n =>
    have hr : A.rank = n+2 := ha.choose
    have e : Nonempty (Loop.UnitFiber A m y ≃ₜ S (n+2)) := by
      rw [← hr]
      exact homeo A m y
    obtain ⟨hc,hg⟩ := gen A P m n a ha y v
    obtain ⟨u,hu,h⟩ := realizeMarked hit n e v _ (reducedRead A P v a) hc hg b
    exact ⟨u,hu,h⟩
end AngularFiber

open P202Specs.SingularChains (boundary)
open ThomClass (functional_project)
open BundleOrientation (coords_project project_bd)

lemma relativeBoundaryLift (P : Pair.{w}) (n : ℕ) (z : kerAt P (n+2)) :
    ∃ (c : P202Specs.SingularChains.Chains ℤ P.space (n+2)) (b : P202Specs.SingularChains.Chains ℤ P.sub (n+1)),
      project P c = z.val ∧ (chainMap ℤ ℤ P.inclusion).f (n+1) b =
        P202Specs.SingularChains.boundary ℤ ℤ P.space (n+1) c ∧
      P202Specs.SingularChains.boundary ℤ ℤ P.sub n b = 0 := by
  obtain ⟨c,hc⟩ := Submodule.Quotient.mk_surjective _ (coords P (n+2) z.val)
  have h := (coords P _).injective ((coords_project P _ c).trans hc)
  have hz := LinearMap.mem_ker.mp z.property
  change (ordinary ℤ ℤ P).d (n+2 : ℕ) ((ComplexShape.down ℤ).next (n+2 : ℕ)) z.val = 0 at hz
  rw [show (ComplexShape.down ℤ).next (n+2 : ℕ) = ((n+1 : ℕ) : ℤ) from
    (ComplexShape.down ℤ).next_eq' (by simp; try omega),← h,project_bd] at hz
  have eq := (coords_project P _ (P202Specs.SingularChains.boundary ℤ ℤ P.space (n+1) c)).symm
  rw [hz,map_zero] at eq
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp eq
  refine ⟨c,b,h,hb,?_⟩
  apply P202.RelativeSingularChains.inclusion_injective ℤ ℤ P n
  change (chainMap ℤ ℤ P.inclusion).f n
    (P202Specs.SingularChains.boundary ℤ ℤ P.sub n b) = (chainMap ℤ ℤ P.inclusion).f n 0
  rw [map_zero,← ModuleCat.comp_apply,← P202.SingularChains.chainMap_boundary,ModuleCat.comp_apply]
  change P202Specs.SingularChains.boundary ℤ ℤ P.space n
    (((chainMap ℤ ℤ P.inclusion).f (n+1)).hom b) = 0
  rw [hb]
  exact LinearMap.congr_fun (P202.SingularChains.boundary_squared ℤ ℤ P.space n) c

lemma pushCycle {T : TopCat.{w}} (P : Pair.{w}) (n : ℕ) (f : T ⟶ P.space)
    (b : P202Specs.SingularChains.Chains ℤ T (n+1)) (hb : P202Specs.SingularChains.boundary ℤ ℤ T n b = 0) :
    project P ((chainMap ℤ ℤ f).f (n+1) b) ∈ kerAt P (n+1) := by
  apply LinearMap.mem_ker.mpr
  change (ordinary ℤ ℤ P).d (n+1 : ℕ) ((ComplexShape.down ℤ).next (n+1 : ℕ)) _ = 0
  rw [show (ComplexShape.down ℤ).next (n+1 : ℕ) = (n : ℤ) from
    (ComplexShape.down ℤ).next_eq' (by simp),project_bd]
  have e : P202Specs.SingularChains.boundary ℤ ℤ P.space n ((chainMap ℤ ℤ f).f (n+1) b) = 0 := by
    refine (ConcreteCategory.congr_hom (P202.SingularChains.chainMap_boundary ℤ ℤ f n) b).trans ?_
    change (chainMap ℤ ℤ f).f n (P202Specs.SingularChains.boundary ℤ ℤ T n b) = 0
    rw [hb,map_zero]
  rw [e]
  unfold project
  rw [map_zero,map_zero]

/-- Evaluate a primitive on the singular boundary in the subspace.
The boundary chain is an absolute cycle before it is projected to Q. -/
lemma boundaryValue {P Q : Pair.{w}} (M : ModuleCat.{0} ℤ) (n : ℕ)
    (a : Cochain (constant P.space M) (n+1)) (u : constC P M (n+2))
    (hu : coboundary (constant P.space M) (n+1) a = u.val)
    (f : P.sub ⟶ Q.space) (v : constC Q M (n+1))
    (hv : ∀ s : Simplex P.sub (n+1), v.val (postcompose f s) = a (postcompose P.inclusion s))
    (z : kerAt P (n+2)) :
    ∃ w : kerAt Q (n+1), functional Q M _ v w.val = functional P M _ u z.val := by
  obtain ⟨c,b,hc,hb,hz⟩ := relativeBoundaryLift P n z
  refine ⟨⟨_,pushCycle Q n f b hz⟩,?_⟩
  rw [← hc,functional_project,functional_project,← hu,
    ((Compare.constants M (n+1)).1 P.space).2.2.2,← hb]
  have he : pull f (K := constant Q.space M) (Compare.constantDualMap f (𝟙 M)) (n+1) v.val =
      pull P.inclusion (K := constant P.space M) (Compare.constantDualMap P.inclusion (𝟙 M))
        (n+1) a := funext hv
  have e := congrArg (fun t => Compare.evaluate P.sub M (n+1) t b) he
  rw [((Compare.constants M (n+1)).2.2 f (𝟙 M)).2,
      ((Compare.constants M (n+1)).2.2 P.inclusion (𝟙 M)).2] at e
  exact e
section UnitPair
open Bundles
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (g : V.Metric) (x : X)

def unitPair : Pair.{w} :=
  ⟨(fiberPair V x).space,{z | g.inner x z.down z.down = 1}⟩

def forgetUnit : unitPair V g x ⟶ fiberPair V x :=
  ⟨𝟙 _,fun z h => sphere_ne V g x z.down h⟩

def scale (z : (fiberPair V x).sub) : ℝ := (Real.sqrt (g.inner x z.val.down z.val.down))⁻¹

lemma sqPos (z : (fiberPair V x).sub) :
    0 < g.inner x z.val.down z.val.down := g.pos x _ z.property

lemma scaleCont : Continuous (scale V g x) := by
  have h : Continuous fun z : (fiberPair V x).sub => z.val.down :=
    continuous_uliftDown.comp continuous_subtype_val
  have c : Continuous fun z : (fiberPair V x).sub => g.inner x z.val.down z.val.down :=
    g.continuous.comp ((FiberBundle.continuous_totalSpaceMk (V.sum V).F (V.sum V).E x).comp
      (h.prodMk h))
  exact c.sqrt.inv₀ fun z => (Real.sqrt_pos.mpr (sqPos V g x z)).ne'

lemma scale_unit (z : (fiberPair V x).sub) :
    g.inner x (scale V g x z • z.val.down) (scale V g x z • z.val.down) = 1 := by
    let u := z.val.down
    let t := scale V g x z
    change g.inner x (t • u) (t • u) = 1
    have eq : g.inner x (t • u) (t • u) = t^2 * g.inner x u u := by
      rw [g.smul,← g.symm x u (t • u),g.smul]
      simp [sq,mul_assoc]
    rw [eq]
    change (Real.sqrt (g.inner x u u))⁻¹ ^ 2 * g.inner x u u = 1
    dsimp only [u]
    rw [inv_pow,Real.sq_sqrt (sqPos V g x z).le,inv_mul_cancel₀ (sqPos V g x z).ne']

def normalizeUnit : (fiberPair V x).sub ⟶ (unitPair V g x).sub :=
  TopCat.ofHom ⟨fun z : (fiberPair V x).sub =>
    ⟨ULift.up (scale V g x z • z.val.down), scale_unit V g x z⟩,
    (continuous_uliftUp.comp ((scaleCont V g x).smul
      (continuous_uliftDown.comp continuous_subtype_val))).subtype_mk _⟩

lemma unitIso (i : ℤ) : IsIso ((relativeHomologyFunctor ℤ ℤ i).map (forgetUnit V g x)) := by
  apply P202.LocalOrientation.relative_isIso_of_homology_isIso
  · intro k
    let f := (forgetUnit V g x).restrict
    let r := normalizeUnit V g x
    have hr : f ≫ r = 𝟙 _ := by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      apply ULift.ext
      change (Real.sqrt (g.inner x z.val.down z.val.down))⁻¹ • z.val.down = z.val.down
      rw [show g.inner x z.val.down z.val.down = 1 from z.property]
      simp
    let w : unitInterval × (fiberPair V x).sub → ℝ :=
      fun z => (1 - z.1.val) * scale V g x z.2 + z.1.val
    have hw (z : unitInterval × (fiberPair V x).sub) : 0 < w z := by
      have h := inv_pos.mpr (Real.sqrt_pos.mpr (sqPos V g x z.2))
      change 0 < scale V g x z.2 at h
      rcases z.1.property.1.eq_or_lt with h0|h0
      · simp [w,← h0,h]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr z.1.property.2) h.le) h0
    have H : TopCat.Homotopy (r ≫ f) (𝟙 _) := {
      toFun := fun z => ⟨ULift.up (w z • z.2.val.down), smul_ne_zero (hw z).ne' z.2.property⟩
      continuous_toFun := by
        have cw : Continuous w := ((continuous_const.sub continuous_fst.subtype_val).mul
          ((scaleCont V g x).comp continuous_snd)).add continuous_fst.subtype_val
        exact (continuous_uliftUp.comp (cw.smul (continuous_uliftDown.comp
          (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
      map_zero_left := by
        intro z
        apply Subtype.ext
        apply ULift.ext
        change ((1 - (0:ℝ)) * scale V g x z + 0) • z.val.down = scale V g x z • z.val.down
        simp
      map_one_left := by
        intro z
        apply Subtype.ext
        apply ULift.ext
        change ((1 - (1:ℝ)) * scale V g x z + 1) • z.val.down = z.val.down
        simp }
    exact (P202.PrismHomotopy.homologyIso ℤ ℤ f r
      (by rw [hr]; exact ContinuousMap.Homotopy.refl _) H k).1
  · intro k
    exact (P202Specs.SingularChains.homologyFunctor ℤ ℤ k).map_isIso (𝟙 _)
end UnitPair

section Normalize
open Bundles BOrientationSpec ThomSumSpec
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
    (x : X) (g : V.Metric) {j : ℕ}

lemma thomOnto (U : Z V O) (hU : Thom V O U) (m : ThomClass.Mx V O x) :
    ∃ z : kerAt (fiberPair V x) V.rank,
      functional _ _ _ (ThomClass.readFiber V O x V.rank U.val) z.val = m := by
  let e := ThomClass.canonicalLift V
  have he := hU e (fun t => (BundleOrientation.bridge V t).1.choose_spec)
  have hv := (ThomClass.fiberTest_iff V O e x U.val).mp
    ((ThomClass.normalized_iff V O e U).mp he x)
  obtain ⟨d,hd⟩ := (BundleOrientation.image_gen V O ℤ x _
    (BundleOrientation.chosen_gen V x)).2 m
  obtain ⟨z,hz⟩ := cycleValue_surj (ordinary ℤ ℤ (fiberPair V x)) V.rank
    (e x (d • BundleOrientation.chosen V x))
  refine ⟨z,?_⟩
  rw [hv,hz,LinearEquiv.symm_apply_apply,ThomClass.image_smul]
  exact hd

/-- Pass from the punctured fiber to its unit sphere, keeping the
ambient vector space and the normalized Thom representative. -/
lemma ontoUnit (U : Z V O) (hU : Thom V O U) (m : ThomClass.Mx V O x) :
    ∃ z : kerAt (unitPair V g x) V.rank,
      functional _ _ _ (relativePull (forgetUnit V g x)
        (K := constant _ (ThomClass.Mx V O x)) (L := constant _ (ThomClass.Mx V O x))
        (𝟙 _) V.rank (ThomClass.readFiber V O x V.rank U.val)) z.val = m := by
  let f := forgetUnit V g x
  let M := ThomClass.Mx V O x
  let P := fiberPair V x
  let b := ThomClass.readFiber V O x V.rank U.val
  have hb : relativeCoboundary P (constant _ M) V.rank b = 0 := by
    unfold b
    rw [← ThomClass.readFiber_d,LinearMap.mem_ker.mp U.property,map_zero]
  obtain ⟨z,hz⟩ := thomOnto V O x U hU m
  let := unitIso V g x V.rank
  let E := asIso ((relativeHomologyFunctor ℤ ℤ V.rank).map f)
  obtain ⟨y,hy⟩ := E.toLinearEquiv.surjective (cycleValue (ordinary ℤ ℤ P) V.rank z)
  obtain ⟨u,rfl⟩ := cycleValue_surj (ordinary ℤ ℤ (unitPair V g x)) V.rank y
  have eq : cycleValue (ordinary ℤ ℤ P) V.rank (kerMap (chainPush f) V.rank u) =
      cycleValue (ordinary ℤ ℤ P) V.rank z := (kerMap_class (chainPush f) V.rank u).symm.trans hy
  exact ⟨u,(pullValue f M _ b u.val).trans ((equalAt P M _ b hb _ _ eq).trans hz)⟩

lemma ontoAt (i : ℕ) (h : V.rank = i) (U : Z V O) (hU : Thom V O U)
    (m : ThomClass.Mx V O x) :
    ∃ (b : constC (unitPair V g x) (ThomClass.Mx V O x) i) (z : kerAt (unitPair V g x) i),
      b.val = pull (fiberIn V x).map (K := K V O) (ThomClass.alongFiber V O x) i
        (cast (congrArg (fun l => Cochain (K V O) l) h) U.val.val) ∧
      functional _ _ _ b z.val = m := by
  subst i
  obtain ⟨z,hz⟩ := ontoUnit V O x g U hU m
  exact ⟨_,z,rfl,hz⟩

def onVector (a : Cochain (K V O) j) : Cochain (constant (fiberPair V x).space
    (ThomClass.Mx V O x)) j :=
  pull (fiberIn V x).map (K := K V O) (ThomClass.alongFiber V O x) j a

def atVector {T : TopCat.{w}} (k : T ⟶ (fiberPair V x).space)
    (a : Cochain (K V O) j) : Cochain (constant T (ThomClass.Mx V O x)) j :=
  pull k (K := constant _ (ThomClass.Mx V O x)) (L := constant _ (ThomClass.Mx V O x))
    (𝟙 _) j (onVector V O x a)

lemma atVectorClosed {T : TopCat.{w}} (k : T ⟶ (fiberPair V x).space)
    (hk : ∀ t : T, (k t).down ≠ 0) (a : Cochain (K V O) j) (ha : Primitive V O a) :
    coboundary (constant T (ThomClass.Mx V O x)) j (atVector V O x k a) = 0 := by
  obtain ⟨h,U,_,hu⟩ := ha
  have hv : coboundary (K V O) j a ∈ vanishing (punctured V) (K V O) (j+1) :=
    hu.symm ▸ (show ∀ (i l : ℕ) (e : i = l) (u : ThomClass.relC V O i),
      cast (congrArg (fun r => Cochain (K V O) r) e) u.val ∈ vanishing (punctured V) (K V O) l
      from by rintro i _ rfl u; exact u.property) _ _ h U.val
  let M := ThomClass.Mx V O x
  unfold atVector onVector
  rw [((Compare.maps (K := constant (fiberPair V x).space M) (L := constant T M)
      k j).2 (𝟙 _)).1.2, ((Compare.maps (K := K V O) (L := constant _ M)
      (fiberIn V x).map j).2 (ThomClass.alongFiber V O x)).1.2]
  funext s
  exact hv (postcompose (fiberIn V x).map (postcompose k s)) (fun z => hk _)
end Normalize

section AngularTest
open Bundles BOrientationSpec
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) (O : Orientation V)
    {x : X} {g : V.Metric} (v : Loop.UnitFiber V g x) {j : ℕ}

def pointMap (T : TopCat.{w}) : T ⟶ (fiberPair V x).space :=
  TopCat.ofHom (ContinuousMap.const _ (ULift.up v.val))

def sphereMap : (marked.{w} v).space ⟶ (fiberPair V x).space :=
  TopCat.ofHom ⟨fun z => ULift.up z.down.val,continuous_uliftUp.comp
    (continuous_subtype_val.comp continuous_uliftDown)⟩

def toMarked : (unitPair V g x).sub ⟶ (marked.{w} v).space :=
  TopCat.ofHom ⟨fun z => ULift.up ⟨z.val.down,z.property⟩,continuous_uliftUp.comp
    ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _)⟩

lemma reducedClosed (a : Cochain (K V O) j) (ha : Primitive V O a) :
    relativeCoboundary _ (constant _ (ThomClass.Mx V O x)) j (reducedRead V O v a) = 0 := by
  apply Subtype.ext
  let T := (marked.{w} v).space
  change coboundary (constant T (ThomClass.Mx V O x)) j
    (atVector V O x (sphereMap V v) a - atVector V O x (pointMap V v T) a) = 0
  rw [map_sub,atVectorClosed V O x (sphereMap V v) (fun t => sphere_ne V g x t.down.val t.down.property) a ha,
    atVectorClosed V O x (pointMap V v T) (fun _ => sphere_ne V g x v.val v.property) a ha,sub_zero]

/-- Subtracting the constant pullback makes the cochain relative to
the marked point. Its coboundary on the whole fiber is unchanged. -/
lemma generator (n : ℕ) (a : Cochain (K V O) (n+1)) (ha : Primitive V O a)
    (m : ThomClass.Mx V O x) :
    ∃ z : kerAt (marked.{w} v) (n+1),
      functional _ (ThomClass.Mx V O x) _ (reducedRead V O v a) z.val = m := by
  obtain ⟨hr,U,hU,eq⟩ := ha
  obtain ⟨b,z,hb,hz⟩ := ontoAt V O x g (n+2) hr U hU m
  let T := (fiberPair V x).space
  let l := onVector V O x a - atVector V O x (pointMap V v T) a
  have hl : coboundary (constant T (ThomClass.Mx V O x)) (n+1) l = b.val := by
    unfold l onVector
    rw [map_sub,atVectorClosed V O x (pointMap V v T) (fun _ =>
      sphere_ne V g x v.val v.property) a ⟨hr,U,hU,eq⟩,sub_zero,
      ((Compare.maps (K := K V O) (L := constant T (ThomClass.Mx V O x))
        (fiberIn V x).map (n+1)).2 (ThomClass.alongFiber V O x)).1.2,eq,hb]
  obtain ⟨w,hw⟩ := boundaryValue (P := unitPair V g x) (Q := marked.{w} v)
    (ThomClass.Mx V O x) n l b hl (toMarked V v) (reducedRead V O v a) (fun _ => rfl) z
  exact ⟨w,hw.trans hz⟩

end AngularTest

end Modification
end JointTopology.EulerOb.Angular

namespace JointTopology.EulerOb
open JointTopology.Homotopy Bundles BOrientationSpec Angular.Modification
open private simple from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
universe w

/-- Make the prescribed relative correction on all cells at once. -/
theorem Angular.modify : Angular.modifyType.{w} := by
  have collapse : DiskCollapse := by
    intro n y f hs hp hi
    exact HDiskClass.collapseIso y f hs hp hi
  have hit := canHitOf circle higher HCubeSphere.descent HCubeSphere.disk
    HCubeSphere.oriented collapse
  let coordinates (Y : Type w) [TopologicalSpace Y] (A : VBundle ℝ Y)
      (m : A.Metric) (x : Y) : Loop.UnitFiber A m x ≃ₜ S A.rank :=
    radialFrame A m (frame A (BOrientation.center A x) x (BOrientation.mem A x))
  apply modifyOfFixed
  · refine fixedOfGenerator hit (fun {Y} _ _ A m x => ⟨coordinates Y A m x⟩) ?_
    intro Y _ _ A P m n a ha y v
    exact ⟨reducedClosed A P v a ha,generator A P v n a ha⟩
  · intro Y _ _ A m hr n c
    have hs := simple A circle HSphereConn.sphere m hr (coordinates Y A m)
    exact (Loop.sphere A m hs).1 n (P202.Cellular.characteristic Y n c)

end JointTopology.EulerOb
