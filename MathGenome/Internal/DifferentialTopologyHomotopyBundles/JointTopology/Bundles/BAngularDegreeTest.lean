import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BAngularDegreeTest
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory P202.Cellular P202Specs.CellularChains P202Specs.SingularChains
open P202Specs.RelativeSingularChains (Pair)
open Top03Specs.LocalSingular (vertex postcompose realize)
namespace JointTopology.EulerOb.Angular
open EulerCell EulerSpec BOrientationSpec Bundles LocalSystems ThomSpec ThomSumSpec CupCapSpec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
attribute [-instance] AddCommGroup.toIntModule
universe w

/-- Extend a primitive of the restriction by zero off the image simplices.
Subtracting its coboundary preserves the differential and kills the restriction. -/
private lemma correctAlongInjection {B T : TopCat.{w}} (f : B ⟶ T) (hf : Function.Injective f)
    (M : System.{0,0,w} ℤ T) (N : System.{0,0,w} ℤ B)
    (e : pullback f M ⟶ N) (he : ∀ x, Function.Bijective (e.app x))
    (n : ℕ) (a : Cochain M (n+1))
    (ha : exactIn N ∅ ∅ (n+1) (pull f (K := M) e (n+1) a)) :
    ∃ b : Cochain M (n+1), coboundary M (n+1) b = coboundary M (n+1) a ∧
      ∀ q : Simplex B (n+1), b (postcompose f q) = 0 := by
  obtain ⟨p,_,hp⟩ := ha
  have hi : Function.Injective (fun q : Simplex B n => postcompose f q) := by
    intro q r h
    apply (simplexEquiv B n).injective
    ext x : 1
    apply hf
    exact DFunLike.congr_fun (congrArg (simplexEquiv T n) h) x
  choose u hu using fun q : Simplex B n => (he ⟨vertex q 0⟩).2 (p q)
  obtain ⟨c,hc,_⟩ := LocalHomology.extendZero _ hi (fun q => Fiber M q) u
  have ep : pull f (K := M) e n c = p := by
    funext q
    rw [Compare.pull_eval,hc]
    exact hu q
  refine ⟨a - coboundary M n c,by rw [map_sub,(Compare.absolute M n).1.2.2.2,sub_zero],?_⟩
  have h : pull f (K := M) e (n+1) (a - coboundary M n c) = 0 := by
    rw [map_sub, ← ((Compare.maps (K := M) (L := N) f n).2 e).1.2,ep,hp,sub_self]
  intro q
  apply (he ⟨vertex q 0⟩).1
  rw [map_zero]
  exact congrFun h q

private lemma boundaryOfPrimitive {P Q : Pair.{w}} (M : System.{0,0,w} ℤ Q.space)
    (N : System.{0,0,w} ℤ P.space) (f : P ⟶ Q) (e : pullback f.map M ⟶ N)
    {r j : ℕ} (h : r = j+1) (U : RelativeCochain Q M r) (b : Cochain M j)
    (hb : coboundary M j b = cast (congrArg (fun i => Cochain M i) h) U.val)
    (hz : ∀ q : Simplex P.space j, inside P q → b (postcompose f.map q) = 0) :
    relativePull f (K := M) e r U ∈ boundaries ℤ P N r := by
  subst r
  have hv : pull f.map (K := M) e j b ∈ vanishing P N j := by
    intro q hq
    rw [Compare.pull_eval,hz q hq,map_zero]
  refine ⟨⟨_,hv⟩,Subtype.ext ?_⟩
  change coboundary N j (pull f.map (K := M) e j b) = pull f.map (K := M) e (j+1) U.val
  rw [((Compare.maps (K := M) (L := N) f.map j).2 e).1.2,hb]
  rfl

variable {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X)
  (O : Orientation V) {g : V.Metric}

private lemma getPartial {j : ℕ} (h : V.rank = j+1) (t : UnitStage V g j) :
    ∃ v : Partial V, UnitOn V g v ∧ ∀ x : skeletalSpace X (j+1),
      (⟨x.val,v ⟨x.val,by rw [h]; exact x.property⟩⟩ : V.Total) = graph V t x := by
  let i : skeletonLT X V.rank → skeletalSpace X (j+1) :=
    fun x => ⟨x.val,by rw [← h]; exact x.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  exact ⟨fun x => (t.val (i x)).val,⟨(continuous_subtype_val.comp t.cont).comp hi,
    fun x => (t.val (i x)).property⟩,fun _ => rfl⟩

/-- The graph of any vector extension agrees on the lower skeleton with
the graph on which the corrected cochain vanishes. -/
private lemma relativeRep {j : ℕ} (h : V.rank = j+1)
    (t : UnitStage V g j) (U : Z V O) (b : Cochain (K V O) j)
    (hb : coboundary (K V O) j b =
      cast (congrArg (fun i => Cochain (K V O) i) h) U.val.val)
    (hz : ∀ q : Simplex (skeletalSpace X (j+1)) j, b (postcompose (graph V t) q) = 0)
    {v : Partial V} (hv : UnitOn V g v)
    (he : ∀ x : skeletalSpace X (j+1),
      (⟨x.val,v ⟨x.val,by rw [h]; exact x.property⟩⟩ : V.Total) = graph V t x)
    {s : ∀ x, V.E x} (hs : Extends V v s) :
    (rep V O hv hs U).val ∈ boundaries ℤ (rel V) O.system V.rank := by
  apply boundaryOfPrimitive (P := rel V) (Q := punctured V) (K V O) O.system
    (EulerCell.graph V hv hs) (graphCoeff V O hv hs) h U.val b hb
  intro q hq
  have hi : ∀ x, realize q x ∈ skeletonLT X (j+1) := by rw [← congrArg (skeletonLT X) h]; exact hq
  obtain ⟨r,hr⟩ := (LocalHomology.emb_mem (rel V) (skeletonLT X (j+1)) q).mpr hi
  subst q
  have eq : postcompose (EulerCell.graph V hv hs).map
      (LocalHomology.emb (rel V) (skeletonLT X (j+1)) r) =
      postcompose (graph V t) r := by
    apply (simplexEquiv _ _).injective
    ext y : 1
    let x : skeletalSpace X (j+1) := realize r y
    change (⟨x.val,s x.val⟩ : V.Total) = graph V t x
    rw [hs.2 ⟨x.val,by rw [h]; exact x.property⟩]
    exact he x
  rw [eq]
  exact hz r

private lemma pullOfBoundary {P Q : Pair.{w}} (M : System.{0,0,w} ℤ Q.space)
    (N : System.{0,0,w} ℤ P.space) (f : P ⟶ Q) (e : pullback f.map M ⟶ N)
    {n : ℕ} (u : RelativeCochain Q M n) (hu : u ∈ boundaries ℤ Q M n) :
    relativePull f (K := M) e n u ∈ boundaries ℤ P N n := by
  cases n with
  | zero =>
    change u = 0 at hu
    rw [hu,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨v,rfl⟩ := hu
    exact ⟨_,(((Compare.pairs P N n).2 (B := M) f).2 e).1 v⟩

set_option synthInstance.maxHeartbeats 200000 in
private def contract : contraction V (Loop.center V.rank) where
  toFun p := shrink V.rank (unitInterval.symm p.1) p.2
  continuous_toFun := by unfold shrink; fun_prop
  map_zero_left x := by apply Subtype.ext; change (1-(0:ℝ)) • x.val = x.val; simp
  map_one_left x := by apply Subtype.ext; change (1-(1:ℝ)) • x.val = 0; simp

private def diskCoeff (c : Cell X V.rank) (y : Disk V.rank) (T : contraction V y) :
    pullback (diskInclusion V c).map (pullback (inc V).map O.system) ⟶
      constant (D V).space (O.system.obj ⟨center V c y⟩) := by
  let f := (diskInclusion V c).map ≫ (inc V).map
  let k : (D V).space ⟶ TopCat.of X := TopCat.ofHom (ContinuousMap.const _ (center V c y))
  let H : ContinuousMap.Homotopy f.hom k.hom :=
    { toFun := fun p => chi V c (T (p.1,p.2.down))
      continuous_toFun := (chi V c).continuous.comp (T.continuous.comp
        (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
      map_zero_left := by intro x; dsimp only; rw [T.apply_zero]; rfl
      map_one_left := by intro x; dsimp only; rw [T.apply_one]; rfl }
  let β : pullback k O.system ⟶ constant (D V).space (O.system.obj ⟨center V c y⟩) :=
    { app := fun _ => 𝟙 _
      naturality := by
        rintro a b ⟨p⟩
        rw [Category.comp_id,Category.id_comp]
        have hp : p.map k.hom.continuous = Path.refl (center V c y) := by ext; rfl
        change O.system.map (FundamentalGroupoid.fromPath (.mk (p.map k.hom.continuous))) = 𝟙 _
        rw [hp]
        exact O.system.map_id _ }
  exact (Compare.compIso (diskInclusion V c).map (inc V).map O.system).hom ≫
    (homotopyIso H O.system).hom ≫ β

open ThomClass (functional functional_ext functional_single cycleValue_surj)
open BundleOrientation (project coords_project raise_project compare_degree)

/-- Compare the reading on the small disk with the transported cochain
on the universe-lifted disk. A relative coboundary pairs to zero there. -/
private lemma readingZero (l : layer V O)
    (hl : l.val ∈ boundaries ℤ (skeletalPair X V.rank) (pullback (inc V).map O.system) V.rank)
    (c : Cell X V.rank) (y : Disk V.rank) (T : contraction V y)
    (k : diskH V.rank) (m : O.system.obj ⟨center V c y⟩)
    (hr : Reads V O l c y T k m) : m = 0 := by
  let M := O.system.obj ⟨center V c y⟩
  let N := pullback (inc V).map O.system
  let a := relativePull (diskInclusion V c) (K := N) (diskCoeff V O c y T) V.rank l.val
  have ha : a ∈ boundaries ℤ (D V) (constant _ M) V.rank :=
    pullOfBoundary (P := D V) (Q := skeletalPair X V.rank) N (constant _ M)
      (diskInclusion V c) (diskCoeff V O c y T) l.val hl
  obtain ⟨F,hF,hm⟩ := hr
  have eq : F = (functional (D V) M V.rank a).comp (raiseDisk V).toLinearMap := by
    apply functional_ext (small V) M V.rank
    intro t
    specialize hF t
    rw [← coords_project,LinearEquiv.symm_apply_apply] at hF
    rw [hF,LinearMap.comp_apply]
    change _ = functional (D V) M V.rank a (raiseDisk V (project (small V) (Finsupp.single t 1)))
    unfold raiseDisk
    rw [raise_project,BundleOrientation.single,functional_single]
    rfl
  obtain ⟨z,hz⟩ := cycleValue_surj (P202Specs.RelativeSingularChains.ordinary ℤ ℤ (small V)) V.rank k
  obtain ⟨_,hw⟩ := compare_degree (P := small V) (Q := D V) Homeomorph.ulift.symm
    (liftBoundary V) (fun _ => rfl) V.rank
  obtain ⟨w,he,_⟩ := hw z
  rw [← hm z hz,eq]
  change functional (D V) M V.rank a (raiseDisk V z.val) = 0
  change w.val = raiseDisk V z.val at he
  rw [← he,sameValue (D V) M V.rank a 0 (by rw [sub_zero]; exact ha) w]
  unfold functional
  rw [map_zero]
  rfl

open private degreeOfDisk from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb

private lemma cancelRelative (hr : 2 ≤ V.rank) (v : Partial V) (hv : UnitOn V g v)
    (s : ∀ x, V.E x) (hs : Extends V v s) (U : Z V O) (hU : Thom V O U)
    (hb : (rep V O hv hs U).val ∈ boundaries ℤ (rel V) O.system V.rank) :
    Cancelled V g := by
  obtain ⟨k,hk,ht,_⟩ := primary V hr O
  obtain ⟨b,l,eb,_,el,δ,_,hc⟩ := comparison V g O hr v hv s hs U hU
  have be : b = rep V O hv hs U := Subtype.ext (Subtype.ext (funext eb))
  have le : l = restrictLayer V O b := Subtype.ext (Subtype.ext (funext el))
  have hl : l.val ∈ boundaries ℤ (skeletalPair X V.rank) (pullback (inc V).map O.system) V.rank := by
    rw [le,be]
    exact pullOfBoundary (P := skeletalPair X V.rank) (Q := rel V) O.system
      (pullback (inc V).map O.system) (inc V) (𝟙 _) _ hb
  refine ⟨v,hv,fun c => ?_⟩
  obtain ⟨e⟩ := (hc c).1
  obtain ⟨f,hf,hd⟩ := (hc c).2 e
  obtain ⟨d,he,hread⟩ := hd k k hk.1 hk.1
  let y := Loop.center V.rank
  have hz : d • coeff V O k (e.frame y) = 0 :=
    readingZero V O l hl c y (contract V) k _ (hread y (contract V))
  have dz : d = 0 := (ht.1 _ (e.frame y)).1 (hz.trans (zero_smul ℤ _).symm)
  subst d
  refine ⟨e,boundary f,degreeOfDisk hk.1 δ f 0 he,fun z => ?_⟩

  let x := attachingMap V.rank c z
  let A := e.frame (boundaryInclusion _ z)
  have hn : A.symm (v x) ≠ 0 := by
    intro h
    exact sphere_ne V g x.val (v x) (hv.2 x) (A.symm.injective (h.trans A.symm.map_zero.symm))
  refine ⟨‖A.symm (v x)‖,norm_pos_iff.mpr hn,?_⟩
  have eq : f.map (boundaryInclusion _ z) = A.symm (v x) :=
    (hf _).trans (congrArg A.symm (hs.2 x))
  have er : (boundary f z).val = ‖A.symm (v x)‖⁻¹ • A.symm (v x) :=
    congrArg (fun y : DiskSpec.E V.rank => ‖y‖⁻¹ • y) eq
  rw [er]
  change v x = _ • A (‖A.symm (v x)‖⁻¹ • A.symm (v x))
  rw [map_smul,A.apply_symm_apply,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn),one_smul]

/-- Exactness on the graph forces degree zero on every attaching sphere
of the given unit section, including the winding number in rank two. -/
theorem degreeTest : degreeTestType.{w} := by
  intro Y _ _ A P m j hj a ha t ht
  obtain ⟨h,U,hU,hu⟩ := ha
  cases j with
  | zero => omega
  | succ n =>
    have hi : Function.Injective (graph A t) := by
      intro x y he
      exact Subtype.ext (congrArg (fun z : A.Total => z.1) he)
    obtain ⟨b,hb,hz⟩ := correctAlongInjection (graph A t) hi (K A P) (OnStage A P (n+1))
      (onGraph A P t) (fun _ => Function.bijective_id) n a ht
    obtain ⟨v,hv,he⟩ := getPartial A h t
    have hr : 2 ≤ A.rank := by omega
    obtain ⟨s,hs⟩ := EulerCell.extension A m hr v hv
    exact cancelRelative A P hr v hv s hs U hU
      (relativeRep A P h t U b (hb.trans hu) hz hv he hs)

end JointTopology.EulerOb.Angular
