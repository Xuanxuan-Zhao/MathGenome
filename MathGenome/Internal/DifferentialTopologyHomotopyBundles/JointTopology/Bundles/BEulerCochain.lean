import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEulerCochain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWParacompact
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiskDegree
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import Batteries.Tactic.OpenPrivate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory P202.Cellular P202Specs.CellularChains
open P202Specs.RelativeSingularChains P202Specs.SingularChains
open Top03Specs.LocalSingular (vertex postcompose)
namespace JointTopology.EulerCell
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems
  EulerSpec ThomSumSpec
attribute [-instance] AddCommGroup.toIntModule
universe w
variable {X : Type w} [TopologicalSpace X] (V : VBundle ℝ X) {n : ℕ}
open P202.Topology P202Specs.Topology.CellStructures
variable [CWStructure X]

def shrink (n : ℕ) (t : unitInterval) (z : Disk n) : Disk n :=
  ⟨t.val • z.val, by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (mem_closedBall_zero_iff.mp z.property)⟩

lemma coords_exist (f : C(Disk n,X)) :
    ∃ e : Coordinates V f, ∀ (j : Sphere n → Disk n) (v : ∀ x, V.E (f (j x))),
      Continuous j → Continuous (fun x => (⟨f (j x),v x⟩ : V.Total)) →
      Continuous (fun x => (e.frame (j x)).symm (v x)) := by
  let := CWParacompact.base X
  let U := fun x => (BOrientation.center V x).val.baseSet
  have num : Bundles.NumerableBy (fun S => ∃ c : Bundle.Trivialization V.F V.proj,
      c.IsLinear ℝ ∧ S ⊆ c.baseSet) :=
    ⟨X,U,Bundles.paracompactNumerable U (fun x => (BOrientation.center V x).val.open_baseSet)
      (fun x => ⟨x,BOrientation.mem V x⟩), fun x =>
      ⟨_,(BOrientation.center V x).property,Set.Subset.rfl⟩⟩
  let A := ULift.{w} (Disk n)
  let H : C(A × unitInterval,X) := ⟨fun p => f (shrink n p.2 p.1.down), by
    apply f.continuous.comp
    unfold shrink
    exact (continuous_snd.subtype_val.smul (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst))).subtype_mk _⟩
  let b := f ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  have h0 : (fun x : A => H (x,0)) = fun _ => b := by
    funext x
    apply congrArg f
    exact Subtype.ext (zero_smul ℝ _)
  have h1 : (fun x : A => H (x,1)) = fun x => f x.down := by
    funext x
    apply congrArg f
    exact Subtype.ext (one_smul ℝ _)
  have hm := ((Covering.vector.{w,0} V num).1.1 H).2.2
  rw [h0,h1] at hm
  obtain ⟨m⟩ := hm
  let a := frame V (BOrientation.center V b) b (BOrientation.mem V b)
  let l : ∀ x : A, V.E b ≃L[ℝ] V.E (f x.down) := fun x =>
    { toEquiv := (m.e x).toEquiv
      map_add' := fun v w => m.law x none v w
      map_smul' := fun r v => m.law x (some ⟨r⟩) v v
      continuous_toFun := (m.e x).continuous
      continuous_invFun := (m.e x).symm.continuous }
  let E := fun x : Disk n => a.trans (l ⟨x⟩)
  have back {Y : Type} [TopologicalSpace Y] (j : Y → Disk n) (v : ∀ y, V.E (f (j y)))
      (hj : Continuous j) (hv : Continuous (fun y => (⟨f (j y),v y⟩ : V.Total))) :
      Continuous (fun y => (E (j y)).symm (v y)) := by
    have hh := m.backward (fun z : ULift.{w} Y => ULift.up (j z.down))
      (fun z => v z.down) (continuous_uliftUp.comp (hj.comp continuous_uliftDown))
      (hv.comp continuous_uliftDown)
    exact a.symm.continuous.comp ((FiberBundle.totalSpaceMk_isInducing V.F V.E b).continuous_iff.mpr
      (hh.comp continuous_uliftUp))
  refine ⟨⟨E,?_,fun v hv => back id v continuous_id hv⟩,fun j v => back j v⟩
  have hh := m.forward (fun z : ULift.{w} (Disk n × DiskSpec.E V.rank) => ULift.up z.down.1)
    (fun z => a z.down.2) (by fun_prop)
    ((FiberBundle.continuous_totalSpaceMk V.F V.E b).comp
      (a.continuous.comp (continuous_snd.comp continuous_uliftDown)))
  exact hh.comp continuous_uliftUp


structure Stage (n : ℕ) where
  s : C(skeletonLT X n,V.Total)
  over : ∀ x, (s x).1 = x.val

omit [CWStructure X] in
lemma decode {x : X} (p : V.Total) (h : p.1 = x) :
    ∃ v : V.E x, (⟨x,v⟩ : V.Total) = p := by
  subst x
  exact ⟨p.2,rfl⟩

lemma disk_step (hn : 0 < n) (p : Stage V n) (c : Cell X n) :
    ∃ g : C(Disk n,V.Total), (∀ x, (g x).1 = characteristic X n c x) ∧
      ∀ z, g (boundaryInclusion n z) = p.s (attachingMap n c z) := by
  let f := characteristic X n c
  obtain ⟨e,he⟩ := coords_exist V f
  choose v hv using fun z => decode V (x := f (boundaryInclusion n z))
    (p.s (attachingMap n c z)) (p.over _)
  have hc : Continuous (fun z => (⟨f (boundaryInclusion n z),v z⟩ : V.Total)) := by
    simp_rw [hv]
    exact p.s.continuous.comp (attachingMap n c).continuous
  let b : C(Sphere n,DiskSpec.E V.rank) :=
    ⟨_, he (boundaryInclusion n) v (continuous_subtype_val.subtype_mk _) hc⟩
  have hb : b.Nullhomotopic := by
    refine ⟨0,⟨{
                  toFun := fun q => (1-q.1.val) • b q.2
                  continuous_toFun := by fun_prop
                  map_zero_left := by intro x; simp
                  map_one_left := by intro x; simp }⟩⟩
  let z : Sphere n := ⟨EuclideanSpace.single (⟨0,hn⟩ : Fin n) (1:ℝ),by
    simp⟩
  obtain ⟨G,hG⟩ := DiskBoundaryFilling.sphere_filling_of_nullhomotopic z b hb
  let j : C(Disk n,P202Specs.Topology.ClosedDisk n) :=
    ⟨fun x => ⟨x.val,mem_closedBall_zero_iff.mp x.property⟩,continuous_subtype_val.subtype_mk _⟩
  refine ⟨⟨fun x => ⟨f x,e.frame x (G (j x))⟩,
    e.forward.comp (continuous_id.prodMk (G.continuous.comp j.continuous))⟩,fun _ => rfl,?_⟩
  intro x
  change (⟨_,e.frame (boundaryInclusion n x) (G (DiskBoundaryFilling.sphereInDisk x))⟩ :
    V.Total) = _
  rw [hG]
  exact (congrArg (fun w => (⟨_,w⟩ : V.Total))
    ((e.frame (boundaryInclusion n x)).apply_symm_apply (v x))).trans (hv x)

lemma step (hn : 0 < n) (p : Stage V n) :
    ∃ q : Stage V (n+1), ∀ x, q.s (oldSkeletonInclusion X n x) = p.s x := by
  choose g hg hb using disk_step V hn p
  obtain ⟨h,⟨ho,hd⟩,_⟩ := P202.Topology.attachmentPushout n p.s g hb
  refine ⟨⟨h,?_⟩,ho⟩
  intro x
  obtain ⟨y,rfl⟩ := (CWStructure.attachment_quotient (X := X) n).surjective x
  rcases y with y | ⟨c,y⟩
  · exact (congrArg V.proj (ho y)).trans (p.over y)
  · exact (congrArg V.proj (hd c y)).trans (hg c y)

/-- Cone the boundary values in linear coordinates, descend through each attaching
quotient, and use the weak topology to pass to all skeleta. -/
theorem extension : extensionType.{w} := by
  intro X _ _ V g hr v hv
  let p : ∀ k : ℕ, Stage V (V.rank + k) := Nat.rec
    (motive := fun k => Stage V (V.rank+k))
    ⟨⟨fun x => ⟨x.val,v x⟩,hv.1⟩,fun _ => rfl⟩
    (fun k a => (step V (by omega : 0 < V.rank+k) a).choose)
  have agrees (i j : ℕ) (h : i ≤ j) (x : X) (hi : x ∈ skeletonLT X (V.rank+i))
      (hj : x ∈ skeletonLT X (V.rank+j)) : (p j).s ⟨x,hj⟩ = (p i).s ⟨x,hi⟩ := by
    induction j,h using Nat.le_induction with
    | base => rfl
    | succ j h ih =>
      have hj' := skeletonLT_subset X (show V.rank+i ≤ V.rank+j by omega) hi
      exact ((step V (by omega : 0 < V.rank+j) (p j)).choose_spec ⟨x,hj'⟩).trans (ih hj')
  have covers (x : X) : ∃ k, x ∈ skeletonLT X (V.rank+k) := by
    obtain ⟨m,c,h⟩ := Set.mem_iUnion₂.mp
      (show x ∈ ⋃ m, ⋃ c : Cell X m, openCell X m c by rw [CWStructure.cover]; trivial)
    exact ⟨m+1,Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨by omega,Set.mem_iUnion.mpr ⟨c,h⟩⟩⟩⟩
  choose k hk using covers
  let F := fun x => (p (k x)).s ⟨x,hk x⟩
  have val (i) (x : skeletonLT X (V.rank+i)) : F x.val = (p i).s x := by
    rcases le_total i (k x.val) with h|h
    · exact agrees _ _ h _ x.property (hk _)
    · exact (agrees _ _ h _ (hk _) x.property).symm
  have hc : Continuous F := by
    rw [continuous_iff_isClosed]
    intro A hA
    apply (CWStructure.weak_topology _).mpr
    intro m c
    let j : Disk m → skeletonLT X (V.rank+(m+1)) := fun x =>
      ⟨_,skeletonLT_subset X (show m+1 ≤ V.rank+(m+1) by omega)
        (diskToSkeleton X CWStructure.boundary_lands m c x).property⟩
    have hj : Continuous j := (characteristic X m c).continuous.subtype_mk _
    have he : F ∘ characteristic X m c = (p (m+1)).s ∘ j := funext fun x => val _ (j x)
    rw [← Set.preimage_comp,he]
    exact hA.preimage ((p _).s.continuous.comp hj)
  choose s hs using fun x => decode V (F x) ((p _).over _)
  refine ⟨s,by simp_rw [hs]; exact hc,?_⟩
  intro x
  have h : (⟨x.val,s x.val⟩ : V.Total) = ⟨x.val,v x⟩ := (hs _).trans (val 0 x)
  simpa using h

section Pulls
variable {P Q : Pair.{w}} (A : System.{0,0,w} ℤ P.space) (B : System.{0,0,w} ℤ Q.space)

def pullZ (f : P ⟶ Q) (a : pullback f.map B ⟶ A) (u : cycles ℤ Q B n) :
    cycles ℤ P A n :=
  ⟨relativePull f (L := A) (K := B) a n u.val, by
    apply LinearMap.mem_ker.mpr
    rw [(((Compare.pairs P A n).2 (B := B) f).2 a).1 u.val,LinearMap.mem_ker.mp u.property,map_zero]⟩

open LocalHomology.Prism in
lemma diffAux (T : C(unitInterval × P.space,Q.space))
    (ht : ∀ t (x : P.subspace), T (t,x.val) ∈ Q.subspace)
    (f g : P ⟶ Q) (H : ContinuousMap.Homotopy f.map.hom g.map.hom)
    (e : H.toContinuousMap = T) (ef : atTime T ht 0 = f) (eg : atTime T ht 1 = g)
    (b : pullback g.map B ⟶ A) (u : cycles ℤ Q B n) :
    (pullZ A B g b u).val - (pullZ A B f ((homotopyIso H B).hom ≫ b) u).val ∈
      boundaries ℤ P A n := by
  subst f g
  have eH : H = tracks T := by
    ext x
    exact DFunLike.congr_fun e x
  subst H
  have hu : coboundary B n u.val.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp u.property)
  cases n with
  | zero =>
    change _ = 0
    apply sub_eq_zero.mpr
    apply Subtype.ext
    exact (backward_zero T b u.val.val).trans (by rw [hu,map_zero,zero_add]; rfl)
  | succ k =>
    refine ⟨relBackward (P := P) (Q := Q) T (B := B) (A := A) b ht k u.val,?_⟩
    apply eq_sub_iff_add_eq.mpr
    apply Subtype.ext
    exact ((backward_succ T b k u.val.val).trans (by rw [hu,map_zero,zero_add]; rfl)).symm

lemma diff (f g : P ⟶ Q) (H : ContinuousMap.Homotopy f.map.hom g.map.hom)
    (ht : ∀ t (x : P.subspace), H (t,x.val) ∈ Q.subspace)
    (b : pullback g.map B ⟶ A) (u : cycles ℤ Q B n) :
    (pullZ A B g b u).val - (pullZ A B f ((homotopyIso H B).hom ≫ b) u).val ∈
      boundaries ℤ P A n := by
  apply diffAux A B H.toContinuousMap ht f g H rfl _ _ b u
  · apply PairMap.ext
    ext x
    exact H.map_zero_left x
  · apply PairMap.ext
    ext x
    exact H.map_one_left x
end Pulls

variable (O : Orientation V) {g : V.Metric} {v : Partial V} {s : ∀ x, V.E x}

def graph (hv : UnitOn V g v) (hs : Extends V v s) : rel V ⟶ punctured V where
  map := TopCat.ofHom ⟨fun x => ⟨x,s x⟩,hs.1⟩
  mapsTo := by
    intro x h
    change s x ≠ 0
    rw [hs.2 ⟨x,h⟩]
    exact sphere_ne V g x _ (hv.2 ⟨x,h⟩)

def graphCoeff (hv : UnitOn V g v) (hs : Extends V v s) :
    pullback (graph V hv hs).map (coeff V O) ⟶ O.system where
  app x := collapse.hom.app (O.system.obj x)
  naturality := by
    rintro x y ⟨p⟩
    exact collapse.hom.naturality (O.system.map (FundamentalGroupoid.fromPath (.mk p)))

abbrev rep (hv : UnitOn V g v) (hs : Extends V v s) (U : Z V O) :=
  pullZ (P := rel V) (Q := punctured V) O.system (coeff V O)
    (graph V hv hs) (graphCoeff V O hv hs) U

abbrev restrictLayer (b : cycles ℤ (rel V) O.system V.rank) : layer V O :=
  pullZ (P := skeletalPair X V.rank) (Q := rel V) (pullback (inc V).map O.system) O.system
    (inc V) (𝟙 _) b

lemma absolute (hr : 0 < V.rank) (hv : UnitOn V g v) (hs : Extends V v s)
    (U : Z V O) (hU : Thom V O U) :
    forgetLocal ℤ (rel V) O.system V.rank (Submodule.Quotient.mk (rep V O hv hs U)) =
      integralEuler V O hr := by
  let f : base X ⟶ absolutePair (punctured V) := ⟨(graph V hv hs).map,fun _ h => h.elim⟩
  let H : ContinuousMap.Homotopy f.map.hom (sectionMap V).map.hom :=
    { toFun := fun p => (⟨p.2,(1-p.1.val) • s p.2⟩ : V.Total)
      continuous_toFun := EulerLaws.continuousScale V _ (hs.1.comp continuous_snd) _ (by fun_prop)
      map_zero_left := by intro x; change (⟨x,(1-(0:ℝ)) • s x⟩ : V.Total) = _; rw [sub_zero,one_smul]; rfl
      map_one_left := by intro x; change (⟨x,(1-(1:ℝ)) • s x⟩ : V.Total) = _; rw [sub_self,zero_smul]; rfl }
  have tr : (homotopyIso H (coeff V O)).hom ≫ sectionCoeff V O = graphCoeff V O hv hs := by
    apply NatTrans.ext
    funext x
    have hp : (H.evalAt x.as).map (projection V).hom.continuous = Path.refl x.as := by ext; rfl
    change (line V O ℤ).map (FundamentalGroupoid.fromPath
      (.mk ((H.evalAt x.as).map (projection V).hom.continuous))) ≫ _ = _
    rw [hp]
    exact ((congrArg (fun k => k ≫ collapse.hom.app (O.system.obj x))
      ((line V O ℤ).map_id x))).trans (Category.id_comp _)
  have hd := diff (P := base X) (Q := absolutePair (punctured V)) O.system (coeff V O)
    f (sectionMap V) H (fun _ x => x.property.elim) (sectionCoeff V O)
    (dropCycles ℤ _ _ _ U)
  rw [tr] at hd
  obtain ⟨b,hb,he⟩ := EulerLaws.restrictRep Euler.restriction V O hr U (EulerLaws.canon V O hU)
  have eq : b = pullZ (P := base X) (Q := absolutePair (punctured V)) O.system (coeff V O)
      (sectionMap V) (sectionCoeff V O) (dropCycles ℤ _ _ _ U) :=
    Subtype.ext (Subtype.ext (funext he))
  rw [eq] at hb
  rw [← hb]
  symm
  exact (Submodule.Quotient.eq _).mpr hd

open ThomClass (chainAt kerAt functional constC functional_single functional_d
  functional_ext chainPush kerMap kerMap_class push_project)
open BundleOrientation (project coords_project raiseD raise_project compare_degree)

lemma sameValue (P : Pair.{w}) (M : ModuleCat.{0} ℤ) (n : ℕ) (a b : constC P M n)
    (h : a - b ∈ boundaries ℤ P (constant P.space M) n) (z : kerAt P n) :
    functional P M n a z.val = functional P M n b z.val := by
  have aux (v : constC P M n) (hv : v ∈ boundaries ℤ P (constant P.space M) n) :
      functional P M n v z.val = 0 := by
    cases n with
    | zero =>
      change v = 0 at hv
      subst v
      unfold functional
      rw [map_zero]
      rfl
    | succ k =>
      obtain ⟨w,rfl⟩ := hv
      have hz : (P202Specs.RelativeSingularChains.ordinary ℤ ℤ P).d (k+1 : ℕ) k z.val = 0 := by
        have hh := LinearMap.mem_ker.mp z.property
        change (P202Specs.RelativeSingularChains.ordinary ℤ ℤ P).d (k+1 : ℕ)
          ((ComplexShape.down ℤ).next (k+1 : ℕ)) z.val = 0 at hh
        rwa [show (ComplexShape.down ℤ).next ((k+1 : ℕ) : ℤ) = k from
          (ComplexShape.down ℤ).next_eq' (by simp)] at hh
      rw [functional_d,hz,map_zero]
  apply sub_eq_zero.mp
  have hh := aux _ h
  unfold functional at hh
  rw [map_sub] at hh
  exact hh

def liftBoundary : (small V).sub ≃ₜ (D V).sub where
  toFun z := ⟨ULift.up z.val,z.property⟩
  invFun z := ⟨z.val.down,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _

abbrev raiseDisk := raiseD (P := small V) (Q := D V) Homeomorph.ulift.symm
  (liftBoundary V) (fun _ => rfl) V.rank

def liftInto (x : X) (f : small V ⟶ P202Specs.LocalOrientation.localPair (V.E x) 0) :
    D V ⟶ fiberPair V x where
  map := TopCat.ofHom ⟨fun z => ULift.up (f.map z.down),
    continuous_uliftUp.comp (f.map.hom.continuous.comp continuous_uliftDown)⟩
  mapsTo := fun _ h => f.mapsTo h

omit [CWStructure X] in
lemma pushed (x : X) (f : small V ⟶ P202Specs.LocalOrientation.localPair (V.E x) 0)
    (z : kerAt (small V) V.rank) (w : kerAt (D V) V.rank) (hw : w.val = raiseDisk V z.val)
    (e : Lift V) (he : LiftCompatible V x (e x)) :
    cycleValue _ _ (kerMap (chainPush (liftInto V x f)) V.rank w) =
      e x ((DiskDegree.H V.rank).map f (cycleValue _ _ z)) := by
  obtain ⟨c,hc⟩ := Submodule.Quotient.mk_surjective _ (coords (small V) V.rank z.val)
  have hz := (coords _ _).injective ((coords_project _ _ c).trans hc)
  let v := kerMap (chainPush f) V.rank z
  have hv : coords _ V.rank v.val =
      Submodule.Quotient.mk (Finsupp.mapDomain (postcompose f.map) c) := by
    unfold v kerMap
    dsimp only
    rw [← hz,push_project,coords_project]
  obtain ⟨l,hl,hl'⟩ := he v _ hv
  have eq : kerMap (chainPush (liftInto V x f)) V.rank w = l := by
    apply Subtype.ext
    apply (coords (fiberPair V x) V.rank).injective
    unfold kerMap
    dsimp only
    rw [hw,← hz,raiseDisk,raise_project,push_project,coords_project,hl]
    change Submodule.Quotient.mk (Finsupp.mapDomain _ (Finsupp.mapDomain (upSimplex V) c)) = _
    rw [← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
    congr 2
  rw [eq,← hl']
  exact congrArg (e x) (kerMap_class (chainPush f) _ z).symm

def finishCoeff (x : X) (f : D V ⟶ fiberPair V x) :
    pullback (f ≫ fiberIn V x).map (coeff V O) ⟶ constant (D V).space (ThomClass.Mx V O x) where
  app _ := 𝟙 _
  naturality := by
    rintro a b ⟨p⟩
    rw [Category.comp_id,Category.id_comp]
    have h : (p.map (f ≫ fiberIn V x).map.hom.continuous).map
        (projection V).hom.continuous = Path.refl x := by ext; rfl
    change (line V O ℤ).map (FundamentalGroupoid.fromPath
      (.mk ((p.map (f ≫ fiberIn V x).map.hom.continuous).map (projection V).hom.continuous))) = 𝟙 _
    rw [h]
    exact (line V O ℤ).map_id _

omit [CWStructure X] in
lemma fiberValue (x : X) (f : small V ⟶ P202Specs.LocalOrientation.localPair (V.E x) 0)
    (U : Z V O) (hU : Thom V O U) (z : kerAt (small V) V.rank)
    (w : kerAt (D V) V.rank) (hw : w.val = raiseDisk V z.val) :
    let M := ThomClass.Mx V O x
    let j := liftInto V x f
    functional (D V) M V.rank
      (pullZ (P := D V) (Q := punctured V) (constant _ M) (coeff V O)
        (j ≫ fiberIn V x) (finishCoeff V O x j) U).val w.val =
      image V O ℤ x ((DiskDegree.H V.rank).map f (cycleValue _ _ z)) := by
  intro M j
  let e := ThomClass.canonicalLift V
  have h := (ThomClass.fiberTest_iff V O e x U.val).mp
    ((ThomClass.normalized_iff V O e U).mp (EulerLaws.canon V O hU) x)
    (kerMap (chainPush j) V.rank w)
  rw [pushed V x f z w hw e (BundleOrientation.bridge V x).1.choose_spec,
    LinearEquiv.symm_apply_apply] at h
  refine Eq.trans ?_ h
  let F := functional (fiberPair V x) M V.rank (ThomClass.readFiber V O x V.rank U.val)
  let a := pullZ (P := D V) (Q := punctured V) (constant _ M) (coeff V O)
    (j ≫ fiberIn V x) (finishCoeff V O x j) U
  have eq : functional (D V) M V.rank a.val =
      F.comp ((chainPush j).f V.rank).hom := by
    apply functional_ext
    intro t
    rw [functional_single, LinearMap.comp_apply]
    change _ = F ((chainPush j).f V.rank (project (D V) (Finsupp.single t 1)))
    rw [ThomClass.push_single]
    unfold F
    rw [functional_single]
    rfl
  exact DFunLike.congr_fun eq w.val

variable (hv : UnitOn V g v) (hs : Extends V v s) (c : Cell X V.rank)
  (e : Coordinates V (chi V c)) (f : DiskDegree.SectionMap V.rank)
  (hf : ∀ x, f.map x = (e.frame x).symm (s (chi V c x)))
  (y : Disk V.rank) (T : contraction V y)

abbrev startMap := diskInclusion V c ≫ inc V ≫ graph V hv hs
abbrev frozen := f ≫ LinearSignSpec.induced (e.frame y)
abbrev endMap := liftInto V (center V c y) (frozen V c e f y) ≫ fiberIn V (center V c y)

def moveBase (hf : ∀ x, f.map x = (e.frame x).symm (s (chi V c x))) :
    ContinuousMap.Homotopy (startMap V hv hs c).map.hom (endMap V c e f y).map.hom where
  toFun p := ⟨chi V c (T (p.1,p.2.down)),e.frame (T (p.1,p.2.down)) (f.map p.2.down)⟩
  continuous_toFun := e.forward.comp
    ((T.continuous.comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))).prodMk
      (f.map.hom.continuous.comp (continuous_uliftDown.comp continuous_snd)))
  map_zero_left x := by
    dsimp only
    rw [T.apply_zero,hf]
    exact congrArg (fun z => (⟨chi V c x.down,z⟩ : V.Total))
      ((e.frame x.down).apply_symm_apply (s _))
  map_one_left x := by
    dsimp only
    rw [T.apply_one]
    rfl

include hf in
lemma readDisk (U : Z V O) (hU : Thom V O U) (a : (DiskDegree.H V.rank).obj (small V)) :
    Reads V O (restrictLayer V O (rep V O hv hs U)) c y T a
      (O.fiber (center V c y) ((DiskDegree.H V.rank).map (frozen V c e f y) a)) := by
  let x := center V c y
  let M := ThomClass.Mx V O x
  let j := liftInto V x (frozen V c e f y)
  let H := moveBase V hv hs c e f y T hf
  let β := finishCoeff V O x j
  let α := (homotopyIso H (coeff V O)).hom ≫ β
  let p := pullZ (P := D V) (Q := punctured V) (constant _ M) (coeff V O)
    (startMap V hv hs c) α U
  let q := pullZ (P := D V) (Q := punctured V) (constant _ M) (coeff V O)
    (endMap V c e f y) β U
  have inside : ∀ t (z : (D V).subspace), H (t,z.val) ∈ (punctured V).subspace := by
    intro t z
    let u := T (t,z.val.down)
    change e.frame u (f.map z.val.down) ≠ 0
    intro h
    exact f.mapsTo z.property ((e.frame u).injective (h.trans (e.frame u).map_zero.symm))
  have hd : q.val - p.val ∈ boundaries ℤ (D V) (constant _ M) V.rank :=
    diff (P := D V) (Q := punctured V) (constant _ M) (coeff V O)
      (startMap V hv hs c) (endMap V c e f y) H inside β U
  let F := functional (D V) M V.rank p.val
  refine ⟨(collapse.hom.app (O.system.obj ⟨x⟩)).hom.comp
    (F.comp (raiseDisk V).toLinearMap),?_,?_⟩
  · intro t
    rw [← coords_project,LinearEquiv.symm_apply_apply]
    change collapse.hom.app (O.system.obj ⟨x⟩)
      (F (raiseDisk V (project (small V) (Finsupp.single t 1)))) = _
    unfold F raiseDisk
    rw [raise_project, BundleOrientation.single,functional_single]
    let z := upSimplex V t
    let γ := FundamentalGroupoid.fromPath
      (.mk ((T.evalAt (vertex z 0).down).map (chi V c).continuous))
    let u := U.val.val (postcompose (startMap V hv hs c).map z)
    exact ConcreteCategory.congr_hom (collapse.hom.naturality (O.system.map γ)) u
  · intro z hz
    obtain ⟨_,hl⟩ := compare_degree (P := small V) (Q := D V) Homeomorph.ulift.symm
      (liftBoundary V) (fun _ => rfl) V.rank
    obtain ⟨w,hw,_⟩ := hl z
    change collapse.hom.app (O.system.obj ⟨x⟩) (F (raiseDisk V z.val)) = _
    change w.val = raiseDisk V z.val at hw
    rw [← hw]
    unfold F
    rw [← sameValue (D V) M _ q.val p.val hd w,
      fiberValue V O x (frozen V c e f y) U hU z w hw]
    subst a
    change collapse.hom.app (O.system.obj ⟨x⟩) (scalarMap ℤ (O.system.obj ⟨x⟩) (O.fiber x _)) = _
    rw [EulerLaws.scalarInv]
    exact Iso.inv_hom_id_apply (collapse.app _) _

open private outwardIso boundaryEq localIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDiskDegree
open P202.GoodPairQuotient

/-- In the skeletal filtration, a lift of the layer representative to a cocycle
on (X, X^(r-1)) witnesses closedness: the cellular connecting homomorphism
is represented by the coboundary of that lift on X^(r+1), which is zero.
Forgetting the same lift gives the represented absolute class. -/
theorem comparison : comparisonType.{w} := by
  intro X _ _ V g O hr v hv s hs U hU
  let b := rep V O hv hs U
  refine ⟨b,restrictLayer V O b,fun _ => rfl,absolute V O (by omega) hv hs U hU,
    fun _ => rfl,outwardIso V.rank,
    ⟨relativeComparison ℤ _,P202.RelativeSingularChains.reduced_short_exact ℤ ℤ _,
      relativeComparison_coordinates ℤ _,rfl⟩,?_⟩
  intro c
  refine ⟨⟨(coords_exist V (chi V c)).choose⟩,?_⟩
  intro e
  let f : DiskDegree.SectionMap V.rank :=
    { map := TopCat.ofHom ⟨fun z => (e.frame z).symm (s (chi V c z)),
        e.backward _ (hs.1.comp (chi V c).continuous)⟩
      mapsTo := by
        intro z hz h
        have h0 : s (chi V c z) = 0 :=
          (e.frame z).symm.injective (h.trans (e.frame z).symm.map_zero.symm)
        exact (startMap V hv hs c).mapsTo
          (show (ULift.up z : (D V).space) ∈ (D V).subspace from hz) h0 }
  refine ⟨f,fun _ => rfl,?_⟩
  intro a k _ hk
  let G := DiskDegree.H V.rank
  let i := DiskSpec.intoLocal V.rank
  let : IsIso (G.map i) := localIso V.rank
  have onto : Function.Surjective (G.map i) := (asIso (G.map i)).toLinearEquiv.surjective
  obtain ⟨z,hz⟩ := onto (G.map f a)
  obtain ⟨d,hd⟩ := hk.2 z
  change d • k = z at hd
  have h : G.map f a = d • G.map i k := by rw [← hz,← hd,map_zsmul]
  refine ⟨d,boundaryEq f a k d h,?_⟩
  intro y T
  have hh : G.map (frozen V c e f y) a =
      d • G.map (LinearSignSpec.induced (e.frame y)) (G.map i k) := by
    unfold frozen
    rw [Functor.map_comp,ModuleCat.comp_apply,h,map_zsmul]
    rfl
  have hread := readDisk V O hv hs c e f (fun _ => rfl) y T U hU a
  rw [hh,map_zsmul] at hread
  exact hread
end JointTopology.EulerCell
