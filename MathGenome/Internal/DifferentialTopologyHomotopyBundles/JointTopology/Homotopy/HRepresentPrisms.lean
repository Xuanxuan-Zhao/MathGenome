import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWQuotient
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.WhiteheadSubcomplexRetraction
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskFillingCorrection
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellularApproximation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRepresentPrisms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCellCoh
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Homology

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRepresentCells
noncomputable section
universe u v
open CategoryTheory HomologicalComplex P202.Cellular
open P202Specs.RelativeSingularChains P202Specs.RelativeFundamentalClass
open P202Specs.UniversalCoefficientsCohomology
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
namespace JointTopology.Homotopy.HRepresentPrisms
open HUniversal.Spec HRepresentCells.Spec Spec BCellCoh
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {A : Type v} [AddCommGroup A]
  {r : ℕ} {y : Y} {L : Subcomplex X}

lemma prism_iff (p q : Data L A (r+1)) :
    (∃ b : Data L A r, prism b p q = 0) ↔ ∃ b : Data L A r, q - p = coboundary b := by
  let s := (-1 : ℤ) ^ (r+1)
  have hs (z : Data L A (r+1)) : s • s • z = z := by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have hc (b : Data L A r) : coboundary (-(s • b)) = -(s • coboundary b) := rfl
  constructor
  · rintro ⟨b,h⟩
    change coboundary b + s • (q-p) = 0 at h
    refine ⟨-(s • b), ?_⟩
    rw [hc, eq_neg_of_add_eq_zero_left h, smul_neg, neg_neg, hs]
  · rintro ⟨b,h⟩
    exact ⟨-(s • b), by unfold prism; rw [hc,h]; exact neg_add_cancel _⟩

lemma class_difference (z w : Algebraic.cycles (cellular A L) ((r+1 : ℕ) : ℤ))
    (h : cycleClass ℤ _ _ z = cycleClass ℤ _ _ w) :
    ∃ b : Data L A r, ∀ x : group L ℤ ℤ (r+1),
      (show (cells L).X ((r+1 : ℕ) : ℤ) →ₗ[ℤ] A from z.val)
        ((atNat (CCell L) (r+1)).inv x) -
      (show (cells L).X ((r+1 : ℕ) : ℤ) →ₗ[ℤ] A from w.val)
        ((atNat (CCell L) (r+1)).inv x) = coboundary b x := by
  unfold cycleClass at h
  have he := (quotientHomologyEquiv ℤ _ _).symm.injective h
  have hb : z.val - w.val ∈ Algebraic.boundaries (cellular A L) ((r+1 : ℕ) : ℤ) :=
    (Submodule.Quotient.eq (Algebraic.cycleBoundaries (cellular A L) ((r+1 : ℕ) : ℤ))).mp he
  unfold Algebraic.boundaries at hb
  rw [show (ComplexShape.down ℤ).symm.prev ((r+1 : ℕ) : ℤ) = (r : ℤ) by
    change (ComplexShape.down ℤ).next _ = _
    rw [ChainComplex.next]; omega] at hb
  obtain ⟨b,hb⟩ := hb
  change (cells L).X (r : ℤ) →ₗ[ℤ] A at b
  refine ⟨b.comp (atNat (CCell L) r).inv.hom,fun x => ?_⟩
  have e := congrArg (fun t : (cellular A L).X ((r+1 : ℕ) : ℤ) =>
    (show (cells L).X ((r+1 : ℕ) : ℤ) →ₗ[ℤ] A from t)
      ((atNat (CCell L) (r+1)).inv x)) hb
  refine e.symm.trans ?_
  change b ((cells L).d _ _ ((atNat (CCell L) (r+1)).inv x)) =
    b ((atNat (CCell L) r).inv (CellChains.boundary L ℤ ℤ r x))
  congr 1
  unfold cells
  rw [extend_d_eq _ _ (embedding_eq (r+1)) (embedding_eq r)]
  change ((atNat (CCell L) (r+1)).hom ≫ (CCell L).d (r+1) r ≫
    (atNat (CCell L) r).inv) ((atNat (CCell L) (r+1)).inv x) = _
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id_assoc]
  simp only [CellChains.complex, ChainComplex.of_d, ModuleCat.comp_apply]

def asPair {f : C(X,Y)} {p : PartialMap L (r+1) y} (hf : extendsMap p f) :
    total L ⟶ boundaryPair Y {y} where
  map := TopCat.ofHom f
  mapsTo := by
    intro z hz
    change f z = y
    let t : stage L (r+2) := ⟨z, Or.inl hz⟩
    exact (hf t).trans (p.mapsTo (show t ∈ (layer L (r+1)).subspace from Or.inl hz))

lemma necessary {x : X} (hL : L.carrier = {x}) {M : HUniversal.Spec.Model A r Y}
    {a : cohom A r M.point} (S : statement x L M a)
    {f g : C(X,Y)} {p q : PartialMap L (r+1) M.point}
    (hf : extendsMap p f) (hg : extendsMap q g) (H : f.HomotopyRel g {x}) :
    ∃ b : Data L A r, read a q - read a p = coboundary b := by
  let F := asPair hf
  let G := asPair hg
  have K : P202Specs.PrismHomotopy.PairHomotopy F G := by
    refine ⟨H.toHomotopy, fun t z => ?_⟩
    have hz : z.val ∈ L.carrier := z.property
    have e : z.val ∈ ({x} : Set X) := hL ▸ hz
    change H (t,z.val) = M.point
    exact (H.eq_fst t e).trans (F.mapsTo hz)
  have eq : homologyMap (pull A (BCellCoh.rel.map F)) ((r+1 : ℕ) : ℤ) =
      homologyMap (pull A (BCellCoh.rel.map G)) ((r+1 : ℕ) : ℤ) :=
    (Singular.homotopy_invariant ℤ A).2 K _
  obtain ⟨m⟩ := BCellCoh.models L
  obtain ⟨z,hz,ez⟩ := (S.2.2.2.2.2 q).2.2.2 G hg m
  obtain ⟨w,hw,ew⟩ := (S.2.2.2.2.2 p).2.2.2 F hf m
  rw [eq] at ew
  obtain ⟨b,hb⟩ := class_difference z w (ez.trans ew.symm)
  refine ⟨b, LinearMap.ext fun t => ?_⟩
  rw [LinearMap.sub_apply, ← hz, ← hw]
  exact hb t

open P202.Topology P202.Topology.CellularApproximation Set
open P202Specs.CellularChains
omit [CWStructure Y] in
lemma old_value {f : C(X,Y)} {p : PartialMap L (r+1) y} (hf : extendsMap p f)
    {z : X} (hz : z ∈ stage L (r+1)) : f z = y := by
  let t : stage L (r+2) :=
    ⟨z,hz.imp id (fun h => HomotopyExtension.skeletonLT_mono (Nat.le_succ _) h)⟩
  exact (hf t).trans (p.mapsTo (show t ∈ (layer L (r+1)).subspace from hz))

omit [CWStructure Y] in
lemma read_comp (a : cohom A r y) (p : PartialMap L (r+1) y)
    (o : Orient.{u} (r+1)) (i : Index L (r+1)) :
    read a (diskMap L (r+1) i ≫ p) (o 1) = read a p (generator o i) := by
  unfold HRepresentCells.Spec.read generator
  rw [Functor.map_comp]
  rfl

omit [CWStructure Y] in
lemma disk_paths {a : cohom A r y} {o : Orient.{u} (r+1)} (hd : disks a o)
    {f g : C(X,Y)} {p q : PartialMap L (r+1) y}
    (hf : extendsMap p f) (hg : extendsMap q g) (e : read a p = read a q)
    (c : Cell X (r+1)) :
    ∃ k : C(Disk (r+1), C(Interval,Y)),
      (∀ z, k z 0 = f (characteristic X (r+1) c z)) ∧
      (∀ z, k z 1 = g (characteristic X (r+1) c z)) ∧
      ∀ z, characteristic X (r+1) c z ∈ stage L (r+1) →
        k z = ContinuousMap.const _ (f (characteristic X (r+1) c z)) := by
  by_cases hc : c ∈ L.cells (r+1)
  · refine ⟨⟨fun z => ContinuousMap.const _ (f (characteristic X (r+1) c z)),
      by fun_prop⟩,fun _ => rfl,fun z => ?_,fun _ _ => rfl⟩
    have h : characteristic X (r+1) c z ∈ stage L (r+1) :=
      Or.inl (selected_disk_mem L c hc z)
    exact (old_value hf h).trans (old_value hg h).symm
  let i : Index L (r+1) := ⟨c,hc⟩
  let d := diskMap L (r+1) i
  obtain ⟨H⟩ := (hd.2 (d ≫ p) (d ≫ q)).mp (by
    dsimp only [d]
    rw [read_comp,read_comp,e])
  let k : C(Disk (r+1) × Interval,Y) :=
    ⟨fun z => H (z.2,ULift.up z.1), H.continuous.comp
      (continuous_snd.prodMk (continuous_uliftUp.comp continuous_fst))⟩
  refine ⟨k.curry,fun z => ?_,fun z => ?_,fun z hz => ?_⟩
  · exact (H.apply_zero (ULift.up z)).trans (hf (d.map (ULift.up z))).symm
  · exact (H.apply_one (ULift.up z)).trans (hg (d.map (ULift.up z))).symm
  ext t
  have h : ULift.up z ∈ (referenceDiskPair.{u} (r+1)).subspace := by
    rcases HomotopyExtension.disk_point_alternative z with ⟨w,rfl⟩ | ⟨w,rfl⟩
    · change ‖w.val‖ = 1
      simpa only [Metric.mem_sphere, dist_zero_right] using w.property
    · have hw : characteristic X (r+1) c (interiorInclusion _ w) ∈ openCell X (r+1) c :=
        ⟨w,rfl⟩
      exact False.elim (hz.elim (fun ha => hc (HomotopyExtension.selected_of_openCell_mem L c hw ha))
        (Set.disjoint_left.mp (openCellDisjointSkeletonLT _ c) hw))
  exact (H.eq_fst t h).trans (hf (d.map (ULift.up z))).symm

omit [CWStructure Y] in
lemma adjust {a : cohom A r y} {o : Orient.{u} (r+1)} (hd : disks a o)
    {f g : C(X,Y)} {p q : PartialMap L (r+1) y}
    (hf : extendsMap p f) (hg : extendsMap q g) (e : read a p = read a q) :
    ∃ F : C(X,Y), Nonempty (f.HomotopyRel F (stage L (r+1))) ∧ extendsMap q F := by
  choose k h₀ h₁ hk using disk_paths hd hf hg e
  obtain ⟨F,H,hH⟩ := extendCellHomotopies L (r+1) f k h₀ hk
  refine ⟨F,⟨H⟩,fun z => Eq.trans ?_ (hg z)⟩
  by_cases hz : z.val ∈ stage L (r+1)
  · exact (H.fst_eq_snd hz).symm.trans ((old_value hf hz).trans (old_value hg hz).symm)
  obtain ⟨m,hm⟩ := mem_iUnion.mp (z.property.resolve_left (fun h => hz (Or.inl h)))
  obtain ⟨lt,hm⟩ := mem_iUnion.mp hm
  have eq : m = r+1 := by
    by_contra ne
    exact hz (Or.inr (mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨by omega,hm⟩⟩))
  subst m
  obtain ⟨c,t,ht⟩ := mem_iUnion.mp hm
  rw [← ht]
  exact (H.apply_one _).symm.trans ((hH c (interiorInclusion _ t) 1).trans (h₁ c _))

section Higher
open P202Specs.Topology DiskCollar
variable [PathConnectedSpace Y] {M : HUniversal.Spec.Model A r Y}

lemma highDisk {n : ℕ} (hn : r < n) (M : HUniversal.Spec.Model A r Y)
    (f g : C(ClosedDisk (n+1),Y)) (h : ∀ z ∈ DiskBoundary (n+1), f z = g z) :
    Nonempty (f.HomotopyRel g (DiskBoundary (n+1))) := by
  let y := g (center (n+1))
  let d := PathConnectedSpace.somePath y M.point
  have : Subsingleton (HigherPi (n+1) Y y) :=
    have : Subsingleton (HigherPi (n+1) Y M.point) := M.vanishes n hn.ne'
    (CubeCollar.equiv (n := n) d).injective.subsingleton
  let s : Set Y := {y}
  let x : s := ⟨y,rfl⟩
  have contract (a : C(ClosedDisk (n+1),Y)) (ha : ∀ z ∈ DiskBoundary (n+1), a z = y) :
      Nonempty (a.HomotopyRel (ContinuousMap.const _ y) (DiskBoundary (n+1))) := by
    obtain ⟨b,_,⟨H⟩⟩ := DiskCube.basedDiskLift s n x
      (fun z => ⟨1,Subsingleton.elim _ _⟩) a ha
    exact ⟨H.cast rfl (ContinuousMap.ext fun z => (b z).property)⟩
  have h' : ∀ z ∈ DiskBoundary (n+1), g z = g z := fun _ _ => rfl
  have ha := fun z (hz : z ∈ DiskBoundary (n+1)) => normalize_boundary f g h hz
  have hb := fun z (hz : z ∈ DiskBoundary (n+1)) => normalize_boundary g g h' hz
  obtain ⟨H⟩ := contract _ ha
  obtain ⟨K⟩ := contract _ hb
  exact ⟨((cancellation f g h).trans (restoreHomotopy g _ _ ha hb
    (H.trans K.symm))).trans (cancellation g g h').symm⟩

lemma highPaths {n : ℕ} (hn : r < n) (M : HUniversal.Spec.Model A r Y)
    {f g : C(X,Y)} (h : EqOn f g (stage L (n+1))) (c : Cell X (n+1)) :
    ∃ k : C(Disk (n+1), C(Interval,Y)),
      (∀ z, k z 0 = f (characteristic X (n+1) c z)) ∧
      (∀ z, k z 1 = g (characteristic X (n+1) c z)) ∧
      ∀ z, characteristic X (n+1) c z ∈ stage L (n+1) →
        k z = ContinuousMap.const _ (f (characteristic X (n+1) c z)) := by
  by_cases hc : c ∈ L.cells (n+1)
  · exact ⟨⟨fun z => ContinuousMap.const _ (f (characteristic X (n+1) c z)),
      by fun_prop⟩,fun _ => rfl,fun z => h (Or.inl (selected_disk_mem L c hc z)),fun _ _ => rfl⟩
  let e := cellularDiskHomeomorph (n+1)
  let m := (characteristic X (n+1) c).comp (⟨e.symm,e.symm.continuous⟩ : C(ClosedDisk (n+1),Disk (n+1)))
  have hb : ∀ z ∈ DiskBoundary (n+1), (f.comp m) z = (g.comp m) z := by
    intro z hz
    let w : Sphere (n+1) := ⟨z.val,by simpa only [Metric.mem_sphere, dist_zero_right]
      using (show ‖z.val‖ = 1 from hz)⟩
    exact h (Or.inr (CWStructure.boundary_lands (n+1) c (mem_univ w)))
  obtain ⟨H⟩ := highDisk hn M _ _ hb
  let k : C(Disk (n+1) × Interval,Y) :=
    ⟨fun z => H (z.2,e z.1), H.continuous.comp
      (continuous_snd.prodMk (e.continuous.comp continuous_fst))⟩
  refine ⟨k.curry,fun z => H.apply_zero (e z),fun z => H.apply_one (e z),fun z hz => ?_⟩
  ext t
  apply H.eq_fst (x := e z) t
  rcases HomotopyExtension.disk_point_alternative z with ⟨w,rfl⟩ | ⟨w,rfl⟩
  · change ‖w.val‖ = 1
    simpa only [Metric.mem_sphere, dist_zero_right] using w.property
  · have hw : characteristic X (n+1) c (interiorInclusion _ w) ∈ openCell X (n+1) c :=
      ⟨w,rfl⟩
    exact False.elim (hz.elim (fun ha => hc (HomotopyExtension.selected_of_openCell_mem L c hw ha))
      (Set.disjoint_left.mp (openCellDisjointSkeletonLT _ c) hw))

lemma highAgreement (M : HUniversal.Spec.Model A r Y)
    {f g : C(X,Y)} (h : EqOn f g (stage L (r+2))) :
    Nonempty (f.HomotopyRel g L.carrier) := by
  let T (n : ℕ) := {F : C(X,Y) // EqOn F g (stage L n) ∧ EqOn F g (stage L (r+2))}
  have step (n : ℕ) (s : T n) :
      ∃ t : T (n+1), Nonempty (s.val.HomotopyRel t.val (stage L n)) := by
    by_cases hn : n < r+2
    · exact ⟨⟨s.val,fun _ hz => s.property.2
        (hz.imp id (fun a => HomotopyExtension.skeletonLT_mono hn a)),s.property.2⟩,
        ⟨ContinuousMap.HomotopyRel.refl _ _⟩⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    choose k h₀ h₁ hk using highPaths (show r < j by omega) M s.property.1
    obtain ⟨F,H,hH⟩ := extendCellHomotopies L (j+1) s.val k h₀ hk
    have old : EqOn F g (stage L (j+1)) :=
      fun _ hx => (H.fst_eq_snd hx).symm.trans (s.property.1 hx)
    refine ⟨⟨F,?_,fun _ hz => old (hz.imp id
      (fun a => HomotopyExtension.skeletonLT_mono (le_of_not_gt hn) a))⟩,⟨H⟩⟩
    intro z hz
    by_cases hz' : z ∈ stage L (j+1)
    · exact old hz'
    obtain ⟨m,hm⟩ := mem_iUnion.mp (hz.resolve_left (fun a => hz' (Or.inl a)))
    obtain ⟨lt,hm⟩ := mem_iUnion.mp hm
    have eq : m = j+1 := by
      by_contra ne
      exact hz' (Or.inr (mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨by omega,hm⟩⟩))
    subst m
    obtain ⟨c,t,ht⟩ := mem_iUnion.mp hm
    rw [← ht]
    exact (H.apply_one _).symm.trans ((hH c (interiorInclusion _ t) 1).trans (h₁ c _))
  let init : T 0 := ⟨f,fun _ hz => h (hz.imp id
    (fun a => HomotopyExtension.skeletonLT_mono (Nat.zero_le _) a)),h⟩
  let st : ∀ n, T n := Nat.rec init fun n s => (step n s).choose
  obtain ⟨F,⟨H⟩,hF⟩ := stationaryTelescope L.carrier (fun n => (st n).val)
    (fun n => Classical.choice (step n (st n)).choose_spec)
  refine ⟨H.cast rfl (ContinuousMap.ext fun z => ?_)⟩
  obtain ⟨n,hn⟩ := HomotopyExtension.mem_some_skeleton z
  exact (hF n z hn).trans ((st n).property.1 (Or.inr hn))

lemma equalRead {x : X} (hL : L.carrier = {x}) {a : cohom A r M.point}
    (S : statement x L M a) {f g : C(X,Y)} {p q : PartialMap L (r+1) M.point}
    (hf : extendsMap p f) (hg : extendsMap q g) (e : read a p = read a q) :
    Nonempty (f.HomotopyRel g {x}) := by
  obtain ⟨o⟩ := S.2.1
  obtain ⟨F,⟨H⟩,hF⟩ := adjust (S.2.2.2.1 o).1 hf hg e
  obtain ⟨K⟩ := highAgreement M (L := L) (f := F) (g := g)
    (fun z hz => (hF ⟨z,hz⟩).trans (hg ⟨z,hz⟩).symm)
  rw [← hL]
  exact ⟨ContinuousMap.HomotopyRel.trans
    { H.toHomotopy with prop' := fun t _ hz => H.eq_fst t (Or.inl hz) } K⟩
end Higher

section Geometry
open P202.Topology.CellularApproximation.Cylinder
variable {Z : Type u} [TopologicalSpace Z] [CWStructure Z]

structure Reduced (x : X) (L : Subcomplex X) (z : Z) (B : Subcomplex Z) where
  vertex : z ∈ skeleton Z 0
  point : B.carrier = {z}
  inc : Bool → CellularMap X Z
  back : CellularMap Z X
  fixes : ∀ b, (inc b).map x = z
  retract : ∀ b t, back.map ((inc b).map t) = t
  slide : (inc false).map.HomotopyRel (inc true).map {x}
  cells : ∀ n, (Bool × Index L n) ↪ Index B n
  chart : ∀ n b i t, characteristic Z n (cells n (b,i)).val t =
    (inc b).map (characteristic X n i.val t)

def middle (n : ℕ) : OpenDisk n := ⟨0,by simp⟩

local instance cyl : CWStructure (Interval × X) := cylinderCWStructure X

lemma track (L : Subcomplex X) :
    ∃ T : Subcomplex (Interval × X), T.carrier = {p | p.2 ∈ L.carrier} := by
  apply exists_subcomplex_of_closed_cellUnion _ ((CWTopology.closed L).preimage continuous_snd)
  intro z hz
  obtain ⟨⟨n,c⟩,hc⟩ := HCells.selectCell z
  refine ⟨n,c,hc,?_⟩
  change CylinderCell X n at c
  cases c with
  | horizontal n b c =>
    rw [openCell_horizontal] at hc ⊢
    exact fun _ hw => HCells.whole L hc.2 hz hw.2
  | prism n c =>
    rw [openCell_prism] at hc ⊢
    exact fun _ hw => HCells.whole L hc.2 hz hw.2

lemma horizontal {T : Subcomplex (Interval × X)}
    (ht : T.carrier = {p | p.2 ∈ L.carrier}) (n : ℕ) (b : Bool) (i : Index L n) :
    CylinderCell.horizontal n b i.val ∉ T.cells n := by
  intro h
  have h' := selected_disk_mem T _ h (interiorInclusion n (middle n))
  rw [ht] at h'
  exact i.property (HomotopyExtension.selected_of_openCell_mem L i.val ⟨middle n,rfl⟩ h')

lemma reduced_exists {x : X} (hx : x ∈ skeleton X 0) (hl : L.carrier = {x}) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CWStructure Z)
      (z : Z) (B : Subcomplex Z), Nonempty (Reduced x L z B) := by
  obtain ⟨T,ht⟩ := track L
  let a : T := ⟨(0,x),by rw [ht,hl]; exact rfl⟩
  let Z := HCWQuotient.Collapse T.carrier
  let q := HCWQuotient.proj T.carrier
  let z := q a.val
  obtain ⟨pres,C,e,h₀,he⟩ := HCWQuotient.canonical T a
  have hz : z ∈ skeleton Z 0 :=
    mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨le_rfl,mem_iUnion.mpr
      ⟨e 0 (.inl ⟨rfl⟩),middle 0,h₀ _⟩⟩⟩
  obtain ⟨B,hB⟩ := exists_vertexSubcomplex z hz
  have collapse (p : Interval × X) (hp : p.2 = x) : q p = z :=
    (pres.2 p a.val).mpr (Or.inr ⟨by rw [ht,hl]; exact hp,a.property⟩)
  have liftEq (p t : Interval × X) (h : q p = q t) : p.2 = t.2 := by
    rcases (pres.2 p t).mp h with h|⟨h,k⟩
    · rw [h]
    rw [ht,hl] at h k
    exact (show p.2 = x from h).trans (show t.2 = x from k).symm
  let back : Z → X := Quotient.lift Prod.snd (fun p t h => liftEq p t (Quotient.sound h))
  have cont : Continuous back := pres.1.continuous_iff.mpr continuous_snd
  have sk : ∀ n, MapsTo back (skeletonLT Z n) (skeletonLT X n) := by
    intro n w hw
    simp only [skeletonLT,mem_iUnion,openCell,mem_range] at hw
    obtain ⟨m,lt,c,t,rfl⟩ := hw
    obtain ⟨c,rfl⟩ := (e m).surjective c
    simp only [interiorMap, Function.comp_apply]
    cases c with
    | inl h =>
      obtain ⟨rfl⟩ := h
      rw [h₀]
      apply HomotopyExtension.skeletonLT_mono (show 1 ≤ n from lt)
      rw [← skeletonIndexing]
      exact hx
    | inr i =>
      rw [he]
      have h : characteristic (Interval × X) m i.val (interiorInclusion _ t) ∈
          skeleton (Interval × X) (m : ℤ) := by
        rw [skeletonIndexing]
        exact (diskToSkeleton _ CWStructure.boundary_lands m i.val _).property
      rw [cylinderCW_skeleton] at h
      apply HomotopyExtension.skeletonLT_mono (show m+1 ≤ n from lt)
      rw [← skeletonIndexing]
      exact h.elim (fun h => h.2) (fun h => skeleton_mono (by omega) h.2)
  let j (n : ℕ) (b : Bool) (i : Index L n) : Index T n :=
    ⟨CylinderCell.horizontal n b i.val,horizontal ht n b i⟩
  let d (n : ℕ) (b : Bool) (i : Index L n) := e n (.inr (j n b i))
  have face (n : ℕ) (b : Bool) (i : Index L n) (t : Disk n) :
      characteristic Z n (d n b i) t = q (endpoint b,characteristic X n i.val t) :=
    he n (j n b i) t
  have outside (n : ℕ) (b : Bool) (i : Index L n) : d n b i ∉ B.cells n := by
    intro h
    have k := selected_disk_mem B _ h (interiorInclusion _ (middle n))
    rw [face,hB] at k
    have k' := liftEq _ a.val k
    exact i.property (HomotopyExtension.selected_of_openCell_mem L i.val
      ⟨middle n,rfl⟩ (by rw [hl]; exact k'))
  let inc (b : Bool) : C(X,Z) :=
    ⟨fun t => q (endpoint b,t),pres.1.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hs (b : Bool) (n : ℕ) : MapsTo (inc b) (skeletonLT X n) (skeletonLT Z n) := by
    intro w hw
    simp only [skeletonLT,mem_iUnion,openCell,mem_range] at hw
    obtain ⟨m,lt,c,t,rfl⟩ := hw
    by_cases h : c ∈ L.cells m
    · have k := selected_disk_mem L c h (interiorInclusion m t)
      rw [hl] at k
      change q _ ∈ _
      rw [collapse (endpoint b, interiorMap X m c t) k]
      apply HomotopyExtension.skeletonLT_mono (show 1 ≤ n by omega)
      rw [← skeletonIndexing]
      exact hz
    exact mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨lt,mem_iUnion.mpr
      ⟨d m b ⟨c,h⟩,t,face m b _ _⟩⟩⟩
  refine ⟨Z,inferInstance,C,z,B,⟨hz,hB,fun b => ⟨inc b,hs b⟩,⟨⟨back,cont⟩,sk⟩,
    fun b => collapse _ rfl,fun _ _ => rfl,?_,fun n =>
      ⟨fun p => ⟨d n p.1 p.2,outside n p.1 p.2⟩,?_⟩,face⟩⟩
  · exact { toFun := q
            continuous_toFun := pres.1.continuous
            map_zero_left := fun _ => rfl
            map_one_left := fun _ => rfl
            prop' := fun t w hw => (collapse (t,w) hw).trans (collapse (endpoint false,w) hw).symm }
  · rintro ⟨b,i⟩ ⟨c,k⟩ h
    have hj : j n b i = j n c k := Sum.inr.inj ((e n).injective (congrArg Subtype.val h))
    have hv : CylinderCell.horizontal n b i.val = CylinderCell.horizontal n c k.val :=
      congrArg Subtype.val hj
    obtain ⟨rfl,hi⟩ := CylinderCell.horizontal.inj hv
    have : i = k := Subtype.ext hi
    subst k
    rfl
end Geometry

section Algebra
variable {Z : Type u} [TopologicalSpace Z] [CWStructure Z]
  {B : Subcomplex Z} {x : X} {z : Z} {n : ℕ}
def restrictC (f : CellularMap X Z) (h : MapsTo f.map L.carrier B.carrier)
    (b : Data B A n) : Data L A n := b.comp (layerPush L B f h n).hom

lemma restrict_d (f : CellularMap X Z) (h : MapsTo f.map L.carrier B.carrier)
    (b : Data B A n) :
    restrictC f h (coboundary b) = coboundary (restrictC f h b) := by
  have e : layerPush L B f h (n+1) ≫ CellChains.boundary B ℤ ℤ n =
      CellChains.boundary L ℤ ℤ n ≫ layerPush L B f h n :=
    CellChains.commute ℤ ℤ (onLayer L B f h (n+1)) (onLayer L B f h n)
      (lower L (n+1)) (lower B (n+1)) rfl n
  exact LinearMap.ext fun t => congrArg (fun k : group L ℤ ℤ (n+1) ⟶ group B ℤ ℤ n =>
    b (k t)) e

variable (D : Reduced x L z B) (hl : L.carrier = {x})
include hl in
lemma into (b : Bool) : MapsTo (D.inc b).map L.carrier B.carrier := by
  rw [hl,D.point]
  exact mapsTo_singleton.mpr (D.fixes b)
include hl in
lemma out : MapsTo D.back.map B.carrier L.carrier := by
  rw [D.point,hl]
  apply mapsTo_singleton.mpr
  exact (congrArg D.back.map (D.fixes false).symm).trans (D.retract false x)

include hl in
lemma face_disk (b : Bool) (i : Index L n) :
    diskMap L n i ≫ onLayer L B (D.inc b) (into D hl b) n =
      diskMap B n (D.cells n (b,i)) := by
  apply PairMap.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro t
  exact Subtype.ext (D.chart n b i t.down).symm

attribute [local instance 3000] Finsupp.module
include hl in
lemma extend_faces (b : Bool → Data L A n) : ∃ a : Data B A n, ∀ j,
    restrictC (D.inc j) (into D hl j) a = b j := by
  obtain ⟨e,he⟩ := CellQuotients.diskSum ℤ ℤ L n n
  obtain ⟨d,hd⟩ := CellQuotients.diskSum ℤ ℤ B n n
  let V := relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ)
  let w (p : Bool × Index L n) : V →ₗ[ℤ] A :=
    (b p.1).comp ((HDiskClass.Spec.R n).map (diskMap L n p.2)).hom
  let v := Function.extend (D.cells n) w (fun _ => 0)
  let a := (Finsupp.lsum ℤ v).comp d.symm.toLinearMap
  refine ⟨a,fun j => ?_⟩
  suffices H : (restrictC (D.inc j) (into D hl j) a).comp e.toLinearMap =
      (b j).comp e.toLinearMap from LinearMap.ext fun t => by
    obtain ⟨s,rfl⟩ := e.surjective t
    exact LinearMap.congr_fun H s
  apply Finsupp.lhom_ext
  intro i t
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,he]
  change a ((HDiskClass.Spec.R n).map (onLayer L B (D.inc j) (into D hl j) n)
    ((HDiskClass.Spec.R n).map (diskMap L n i) t)) = _
  rw [← ModuleCat.comp_apply,← Functor.map_comp,face_disk D hl]
  change a ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (diskMap B n _) t) = _
  rw [← hd]
  change (Finsupp.lsum ℤ v) (d.symm (d _)) = _
  rw [LinearEquiv.symm_apply_apply,Finsupp.lsum_single]
  unfold v
  rw [(D.cells n).injective.extend_apply]
  rfl

include hl in
lemma roundtrip (j : Bool) (p : Data L A n) :
    restrictC (D.inc j) (into D hl j) (restrictC D.back (out D hl) p) = p := by
  have E : onLayer L B (D.inc j) (into D hl j) n ≫ onLayer B L D.back (out D hl) n =
      𝟙 (layer L n) := by
    apply PairMap.ext
    apply TopCat.hom_ext
    exact ContinuousMap.ext fun t => Subtype.ext (D.retract j t.val)
  apply LinearMap.ext
  intro t
  change p ((HDiskClass.Spec.R n).map (onLayer B L D.back (out D hl) n)
    ((HDiskClass.Spec.R n).map (onLayer L B (D.inc j) (into D hl j) n) t)) = p t
  rw [← ModuleCat.comp_apply,← Functor.map_comp,E,CategoryTheory.Functor.map_id]
  rfl

lemma square_zero (b : Data L A r) : coboundary (coboundary b) = 0 := by
  apply LinearMap.ext
  intro t
  change b (CellChains.boundary L ℤ ℤ r (CellChains.boundary L ℤ ℤ (r+1) t)) = 0
  rw [← ModuleCat.comp_apply,CellChains.square]
  exact b.map_zero

include hl in
lemma cylinder_cycle (p q : Data L A (r+1)) (hp : coboundary p = 0)
    (b : Data L A r) (hb : q - p = coboundary b) :
    ∃ c : Data B A (r+1), coboundary c = 0 ∧
      restrictC (D.inc false) (into D hl false) c = p ∧
      restrictC (D.inc true) (into D hl true) c = q := by
  obtain ⟨a,ha⟩ := extend_faces D hl (fun j => if j then b else 0)
  let w := restrictC D.back (out D hl) p
  refine ⟨w + coboundary a,?_,?_,?_⟩
  · change coboundary w + coboundary (coboundary a) = 0
    rw [square_zero, add_zero]
    unfold w
    rw [← restrict_d,hp]
    rfl
  · change restrictC (D.inc false) (into D hl false) w +
        restrictC (D.inc false) (into D hl false) (coboundary a) = p
    unfold w
    rw [roundtrip D hl,restrict_d,ha]
    exact add_zero p
  · change restrictC (D.inc true) (into D hl true) w +
        restrictC (D.inc true) (into D hl true) (coboundary a) = q
    unfold w
    rw [roundtrip D hl,restrict_d,ha]
    exact (congrArg (p + ·) hb.symm).trans (add_sub_cancel _ _)

omit [CWStructure Y] in
lemma restrict_read (a : cohom A r y) (f : CellularMap X Z)
    (h : MapsTo f.map L.carrier B.carrier) (p : PartialMap B (r+1) y) :
    read a (onLayer L B f h (r+1) ≫ p) = restrictC f h (read a p) := by
  unfold HRepresentCells.Spec.read restrictC layerPush
  rw [Functor.map_comp]
  rfl
end Algebra

lemma sufficient [PathConnectedSpace Y] {M : HUniversal.Spec.Model A r Y}
    {a : cohom A r M.point}
    (all : ∀ (Z : Type u) [TopologicalSpace Z] [CWStructure Z] (z : Z),
      z ∈ skeleton Z 0 → ∀ B : Subcomplex Z, B.carrier = {z} → statement z B M a)
    {x : X} (hx : x ∈ skeleton X 0) (hl : L.carrier = {x})
    {f g : C(X,Y)} {p q : PartialMap L (r+1) M.point}
    (hf : extendsMap p f) (hg : extendsMap q g)
    (b : Data L A r) (hb : read a q - read a p = coboundary b) :
    Nonempty (f.HomotopyRel g {x}) := by
  obtain ⟨Z,_,_,z,B,⟨D⟩⟩ := reduced_exists hx hl
  have S := all X x hx L hl
  have T := all Z z D.vertex B D.point
  have hp : coboundary (read a p) = 0 :=
    (S.2.2.2.2.2 p).2.1.mp ⟨f,old_value hf (Or.inl (by rw [hl]; rfl)),hf⟩
  obtain ⟨c,hc,h₀,h₁⟩ := cylinder_cycle D hl _ _ hp b hb
  obtain ⟨w,hw,_⟩ := T.2.2.2.2.1 c
  obtain ⟨F,_,hF⟩ := (T.2.2.2.2.2 w).2.1.mpr (show coboundary (read a w) = 0 by rw [hw,hc])
  let W (j : Bool) := onLayer L B (D.inc j) (into D hl j) (r+1) ≫ w
  have hwF (j : Bool) : extendsMap (W j) (F.comp (D.inc j).map) :=
    fun t => hF ((onLayer L B (D.inc j) (into D hl j) (r+1)).map t)
  have e (j : Bool) : read a (W j) = restrictC (D.inc j) (into D hl j) c := by
    unfold W
    rw [restrict_read,hw]
  obtain ⟨H⟩ := equalRead hl S hf (hwF false) ((e false).trans h₀).symm
  obtain ⟨K⟩ := equalRead hl S (hwF true) hg ((e true).trans h₁)
  exact ⟨(H.trans (D.slide.compContinuousMap F)).trans K⟩

theorem representPrisms_conditional.{u₁,v₁}
    (cellsProof : HRepresentCells.Spec.representCells.{u₁,v₁}) :
    Spec.representPrisms.{u₁,v₁} := by
  obtain ⟨h,hn,hM⟩ := cellsProof
  refine ⟨h,hn,?_⟩
  intro A _ r Y _ _ M sparse
  obtain ⟨paths,a,real,all⟩ := hM A r Y M sparse
  refine ⟨paths,a,real,?_⟩
  intro X _ _ x hx
  refine ⟨(all X x hx).1,?_⟩
  intro L hl
  have S := ((all X x hx).2 L hl).1
  refine ⟨S,?_⟩
  intro f g p q hf hg
  have iff : Nonempty (f.HomotopyRel g {x}) ↔
      ∃ b : Data L A r, read a q - read a p = coboundary b := by
    constructor
    · rintro ⟨H⟩
      exact necessary hl S hf hg H
    · rintro ⟨b,hb⟩
      exact sufficient (fun Z _ _ z hz B hB => ((all Z z hz).2 B hB).1) hx hl hf hg b hb
  exact ⟨iff,iff.trans (prism_iff _ _).symm⟩

end JointTopology.Homotopy.HRepresentPrisms

universe v8_closure_f1783b7a052bb85d_u0 v8_closure_f1783b7a052bb85d_u1
theorem _root_.«JointTopology».«Homotopy».«HRepresentPrisms».«representPrisms» : _root_.«JointTopology».«Homotopy».«HRepresentPrisms».«Spec».«representPrisms».{v8_closure_f1783b7a052bb85d_u0, v8_closure_f1783b7a052bb85d_u1} :=
  @_root_.«JointTopology».«Homotopy».«HRepresentPrisms».«representPrisms_conditional».{v8_closure_f1783b7a052bb85d_u0, v8_closure_f1783b7a052bb85d_u1} (@_root_.«JointTopology».«Homotopy».«HRepresentCells».«representCells».{v8_closure_f1783b7a052bb85d_u0, v8_closure_f1783b7a052bb85d_u1})
