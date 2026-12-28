import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DiskBoundaryFilling
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficientsCohomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRepresentCells
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCellCoh
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellApprox
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HUniversal
noncomputable section
universe u v
open CategoryTheory HomologicalComplex P202.Cellular
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202Specs.RelativeFundamentalClass P202Specs.UniversalCoefficientsCohomology
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
namespace JointTopology.Homotopy.HRepresentCells
open Spec
open HUniversal.Spec
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {A : Type v} [AddCommGroup A]
  {r : ℕ} {y : Y} {L : Subcomplex X}

lemma span {n : ℕ} (o : Orient.{u} n) (z : group L ℤ ℤ n) :
    ∃ w : List (Index L n × ℤ), (w.map fun e => e.2 • generator o e.1).sum = z := by
  obtain ⟨e,he⟩ := CellQuotients.diskSum ℤ ℤ L n n
  obtain ⟨b,rfl⟩ := e.surjective z
  induction b using Finsupp.induction_linear with
  | zero => exact ⟨[], by simp⟩
  | add a b ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    exact ⟨s ++ t, by simp [hs,ht]⟩
  | single i t =>
    refine ⟨[(i,o.symm t)], ?_⟩
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,he,generator]
    have heq : o.symm t • o 1 = t := by rw [← map_zsmul]; simp
    rw [← map_zsmul, show o.symm t • o 1 = t from heq]

lemma dataEquiv {n : ℕ} (o : Orient.{u} n) :
    Function.Bijective (fun c : Data L A n => fun i : Index L n => c (generator o i)) := by
  constructor
  · intro c d h
    ext z
    obtain ⟨w,rfl⟩ := span o z
    rw [map_list_sum,map_list_sum,List.map_map,List.map_map]
    congr 2
    funext e
    simp only [Function.comp_apply,map_zsmul]
    rw [show c (generator o e.1) = d (generator o e.1) from congrFun h e.1]
  · intro f
    obtain ⟨e,he⟩ := CellQuotients.diskSum ℤ ℤ L n n
    let t := fun i => (LinearMap.toSpanSingleton ℤ A (f i)).comp o.symm.toLinearMap
    letI : Module ℤ (Index L n →₀ relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ)) := Finsupp.module _ _
    refine ⟨(Finsupp.lsum ℤ t).comp e.symm.toLinearMap, ?_⟩
    funext i
    change (Finsupp.lsum ℤ t) (e.symm (generator o i)) = f i
    unfold generator HDiskClass.Spec.R
    rw [← he,LinearEquiv.symm_apply_apply,Finsupp.lsum_single]
    simp [t]

def column {n : ℕ} (o : Orient.{u} (n+1)) (i : Index L (n+1)) :=
  homologyMap (projection HDiskClass.Spec.K (layer L n)) (n : ℤ)
    ((HDiskClass.Spec.H n).map ((diskMap L (n+1) i).restrict ≫ lower L (n+1))
      (pairConnecting ℤ ℤ (referenceDiskPair (n+1)) n (o 1)))

lemma column_eq {n : ℕ} (o : Orient.{u} (n+1)) (i : Index L (n+1)) :
    column o i = CellChains.boundary L ℤ ℤ n (generator o i) := by
  have h := P202.Homology.pairConnecting_natural ℤ ℤ (diskMap L (n+1) i) n
  unfold column generator CellChains.boundary
  rw [Functor.map_comp]
  simp only [ModuleCat.comp_apply]
  exact congrArg (fun z => homologyMap (projection HDiskClass.Spec.K (layer L n)) (n : ℤ)
    ((HDiskClass.Spec.H n).map (lower L (n+1)) z)) (congrArg (fun f => f (o 1)) h)

lemma evaluateColumn (a : cohom A r y) (p : PartialMap L (r+1) y)
    (o : Orient.{u} (r+2)) (i : Index L (r+2)) :
    obstruction a p o i = read a p (column o i) := by
  let n := r+1
  let t := (diskMap L (r+2) i).restrict ≫ lower L (r+2)
  let z := (HDiskClass.Spec.H n).map t
    (pairConnecting ℤ ℤ (referenceDiskPair (r+2)) n (o 1))
  have h := congrArg (fun f => homologyMap f (n : ℤ)) (projection_map HDiskClass.Spec.K p)
  simp only [homologyMap_comp] at h
  unfold obstruction attaching
  rw [← Category.assoc, Functor.map_comp]
  exact congrArg (evaluation ℤ A (red y) ((r+1 : ℕ) : ℤ) a)
    (congrArg (fun f => f z) h.symm)

lemma incidence (a : cohom A r y) (p : PartialMap L (r+1) y)
    (o : Orient.{u} (r+2)) (i : Index L (r+2)) :
    obstruction a p o i = delta (read a p) (generator o i) := by
  rw [evaluateColumn,column_eq]
  rfl

lemma wordFormula (a : cohom A 0 y) (p : PartialMap L 1 y)
    (o : Orient.{u} 1) (d : Orient.{u} 2) (i : Index L 2) : words a p o d i := by
  refine ⟨span o (column d i), ?_⟩
  intro w hw
  rw [evaluateColumn, ← show _ = column d i from hw]
  simp [map_list_sum, List.map_map, Function.comp_def]


open P202.UniversalCoefficientsCohomology

lemma evalCycles (C : ChainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (a : Algebraic.cycles (dualChain ℤ A C) n) (z : C.cycles n) :
    evaluation ℤ A C n (cycleClass ℤ _ _ a) (C.homologyπ n z) =
      (show C.X n →ₗ[ℤ] A from a.val) (C.iCycles n z) := by
  obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (C.sc n).moduleCatCyclesIso.inv).mp inferInstance z
  rw [← cycleClass_eq,evaluation_formula]
  exact congrArg (show C.X n →ₗ[ℤ] A from a.val)
    (congrArg (fun f => f w) (C.sc n).moduleCatCyclesIso_inv_iCycles).symm

lemma normalForm {x : X} (hx : x ∈ skeleton X 0) (hL : L.carrier = {x})
    (M : Model A r Y) (hs : HEM.Spec.sparse M)
    (f : C(X,Y)) (hf : f x = M.point) :
    ∃ g : C(X,Y), Nonempty (f.HomotopyRel g {x}) ∧
      (∀ n, Set.MapsTo g (skeletonLT X n) (skeletonLT Y n)) ∧
      ∀ t ∈ stage L (r+1), g t = M.point := by
  obtain ⟨g,hg,hxg,H⟩ := P202.Topology.basedCellularApproximation f x M.point hx M.vertex hf
  have cell : ∀ n, Set.MapsTo g (skeletonLT X n) (skeletonLT Y n) := by
    rintro (_|n)
    · simp [skeletonLT]
    · rw [← P202.Topology.skeletonIndexing,← P202.Topology.skeletonIndexing]
      exact hg n
  refine ⟨g,H,cell,?_⟩
  rintro t (ht|ht)
  · rw [hL, Set.mem_singleton_iff] at ht
    exact ht ▸ hxg
  have hv := M.vertex
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, P202.Topology.skeletonIndexing] at hv
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (cell _ ht)
  obtain ⟨hj,hc⟩ := Set.mem_iUnion.mp hj
  obtain ⟨c,w,hw⟩ := Set.mem_iUnion.mp hc
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hv
  obtain ⟨hk,hb⟩ := Set.mem_iUnion.mp hk
  obtain ⟨b,z,hz⟩ := Set.mem_iUnion.mp hb
  have : j = 0 := by
    by_contra h
    exact (hs.2 j (Nat.pos_of_ne_zero h) hj).false c
  subst j
  have : k = 0 := by omega
  subst k
  rw [← hw,← hz,hs.1.unique (show True from trivial) (show True from trivial) (y₁ := c) (y₂ := b),
    Subsingleton.elim w z]

open BCellCoh in
lemma factor {n : ℕ} (p : PartialMap L n y) (f : total L ⟶ boundaryPair Y {y})
    (h : ∀ t : stage L (n+1), f.map t.val = p.map t) (m : BCellCoh.Model L) :
    ∃ z : group L ℤ ℤ n ⟶ (red y).cycles (n : ℤ),
      z ≫ (red y).iCycles (n : ℤ) =
        (atNat (CCell L) n).inv ≫ (BCellCoh.compare m).f (n : ℤ) ≫
          (rel.map f).f (n : ℤ) ∧
      z ≫ (red y).homologyπ (n : ℤ) = homologyMap (rel.map p) (n : ℤ) := by
  obtain ⟨t,ht,z,hz,hπ⟩ := m.p.filtered n
  have eq : toUnion L (n+1) ≫ f = projLayer L n ≫ p := by
    apply PairMap.ext
    exact TopCat.hom_ext (ContinuousMap.ext h)
  refine ⟨z ≫ cyclesMap (rel.map p) (n : ℤ),?_,?_⟩
  · erw [Category.assoc,cyclesMap_i,← Category.assoc (atNat _ _).inv, compare_degree,ht]
    have comm := congrArg (fun k => (rel.map k).f (n : ℤ)) eq
    simp only [Functor.map_comp,comp_f] at comm
    change t ≫ (rel.map (projLayer L n)).f (n : ℤ) = z ≫ _ at hz
    simp only [Category.assoc,Iso.hom_inv_id_assoc]
    erw [comm,← Category.assoc t,hz]
    rfl
  · erw [Category.assoc,← homologyπ_naturality,← Category.assoc,hπ,Category.id_comp]

open BCellCoh in
lemma pullback (a : cohom A r y) (p : PartialMap L (r+1) y)
    (f : total L ⟶ boundaryPair Y {y}) (h : extendsMap p f.map.hom) :
    represents a (read a p) f := by
  intro m
  let n : ℤ := ((r+1 : ℕ) : ℤ)
  obtain ⟨b,rfl⟩ := cycleClass_surjective ℤ (dualChain ℤ A (red y)) n a
  unfold BCellCoh.comparison
  erw [cycleClass_map,cycleClass_map]
  refine ⟨_,?_,rfl⟩
  intro x
  obtain ⟨z,hz,hπ⟩ := factor p f h m
  change (show (red y).X n →ₗ[ℤ] A from b.val)
      (((atNat (CCell L) (r+1)).inv ≫ (BCellCoh.compare m).f n ≫ (rel.map f).f n) x) =
    evaluation ℤ A (red y) n (cycleClass ℤ _ _ b) (homologyMap (rel.map p) n x)
  erw [← hz,← hπ]
  exact (evalCycles (red y) n b (z x)).symm

lemma filled_zero (a : cohom A r y) (p : PartialMap L (r+1) y)
    (o : Orient.{u} (r+2)) (i : Index L (r+2)) (h : fills p i) :
    obstruction a p o i = 0 := by
  obtain ⟨f,hf⟩ := h
  let D := referenceDiskPair.{u} (r+2)
  have he : D.inclusion ≫ f = attaching p i :=
    TopCat.hom_ext (ContinuousMap.ext hf)
  have hz : pairConnecting ℤ ℤ D (r+1) ≫ (HDiskClass.Spec.H (r+1)).map D.inclusion = 0 := by
    let s := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ D
    rw [pairConnecting_eq ℤ ℤ D _ s]
    exact (HomologicalComplex.shortExact_of_degreewise_shortExact _ s).δ_comp _ _ _
  have hp : pairConnecting ℤ ℤ D (r+1) ≫ (HDiskClass.Spec.H (r+1)).map (attaching p i) = 0 := by
    rw [← he,Functor.map_comp,← Category.assoc,hz,Limits.zero_comp]
  have h0 := congrArg (fun k => k (o 1)) hp
  change (HDiskClass.Spec.H (r+1)).map (attaching p i)
    (pairConnecting ℤ ℤ (referenceDiskPair (r+2)) (r+1) (o 1)) = 0 at h0
  unfold obstruction
  rw [h0,map_zero,map_zero]

lemma extension_fills (p : PartialMap L (r+1) y) {f : C(X,Y)} (h : extendsMap p f)
    (i : Index L (r+2)) : fills p i := by
  refine ⟨(diskMap L (r+2) i).map ≫ (toUnion L (r+3)).map ≫ TopCat.ofHom f,?_⟩
  intro t
  exact h (lower L (r+2) ((diskMap L (r+2) i).restrict t))

lemma orientation (L : Subcomplex X) (n : ℕ) : Nonempty (Orient.{u} n) :=
  (CellChains.columns ℤ ℤ L n).2.1

lemma necessary (a : cohom A r y) (p : PartialMap L (r+1) y)
    {f : C(X,Y)} (h : extendsMap p f) : delta (read a p) = 0 := by
  obtain ⟨o⟩ := orientation L (r+2)
  apply (dataEquiv (A := A) (L := L) o).1
  funext i
  exact (incidence a p o i).symm.trans (filled_zero a p o i (extension_fills p h i))

lemma vertex_mem {n : ℕ} (hy : y ∈ skeleton Y 0) : y ∈ skeletonLT Y (n+1) := by
  apply skeletonLT_subset Y (show 0+1 ≤ n+1 by omega)
  rw [← P202.Topology.skeletonIndexing]
  exact hy

lemma sphere_norm {n : ℕ} (t : Sphere n) : ‖(boundaryInclusion n t).val‖ = 1 := by
  change ‖t.val‖ = 1
  simpa only [Metric.mem_sphere,dist_zero_right] using t.property

lemma smallDisk (a : cohom A r y) (hy : y ∈ skeleton Y 0)
    (o : Orient.{u} (r+1)) (hd : disks a o) (b : A) :
    ∃ g : C(Disk (r+1),Y), (∀ t, g (boundaryInclusion _ t) = y) ∧
      (∀ t, g t ∈ skeletonLT Y (r+2)) ∧
      ∃ q : referenceDiskPair.{u} (r+1) ⟶ boundaryPair Y {y},
        (∀ t : ULift.{u} (Disk (r+1)), q.map t = g t.down) ∧ read a q (o 1) = b := by
  obtain ⟨f,hf⟩ := hd.1 b
  let k : C(Disk (r+1),Y) := ⟨fun z => f.map (ULift.up z),
    f.map.hom.continuous.comp continuous_uliftUp⟩
  have hk (t) : k (boundaryInclusion _ t) = y :=
    f.mapsTo (x := ULift.up (boundaryInclusion _ t)) (sphere_norm t)
  have mem (t : ULift.{u} (Disk (r+1))) (h : ‖t.down.val‖ = 1) :
      t.down ∈ Set.range (boundaryInclusion (r+1)) :=
    ⟨⟨t.down.val,by simpa only [Metric.mem_sphere,dist_zero_right] using h⟩,rfl⟩
  obtain ⟨g,hg,⟨H⟩⟩ := diskIntoSkeleton (r+1) (r+1) le_rfl k (by
    intro t
    rw [hk,P202.Topology.skeletonIndexing]
    exact vertex_mem hy)
  let q : referenceDiskPair.{u} (r+1) ⟶ boundaryPair Y {y} :=
    ⟨TopCat.ofHom ⟨fun z => g z.down,g.continuous.comp continuous_uliftDown⟩,by
      intro z hz
      change g z.down = y
      rw [← H.fst_eq_snd (mem z hz)]
      exact f.mapsTo hz⟩
  have hp : P202Specs.PrismHomotopy.PairHomotopy f q :=
    ⟨H.toHomotopy.compContinuousMap ⟨ULift.down,continuous_uliftDown⟩,by
      intro t z
      change H (t,z.val.down) = y
      rw [H.eq_fst t (mem z.val z.property)]
      exact f.mapsTo z.property⟩
  refine ⟨g,fun t => (H.fst_eq_snd ⟨t,rfl⟩).symm.trans (hk t),?_,q,fun _ => rfl,?_⟩
  · intro t
    rw [← P202.Topology.skeletonIndexing]
    exact hg ⟨t,rfl⟩
  · unfold Spec.read HDiskClass.Spec.R at hf ⊢
    rw [← (P202.PrismHomotopy.relativeHomology ℤ ℤ hp _).1,hf]

lemma stageSubset {x : X} (hx : x ∈ skeleton X 0) (hL : L.carrier = {x}) (n : ℕ) :
    stage L (n+1) ⊆ skeletonLT X (n+1) := by
  rw [stage,hL]
  exact Set.union_subset (Set.singleton_subset_iff.mpr (vertex_mem hx)) Set.Subset.rfl

lemma glue {x : X} (hx : x ∈ skeleton X 0) (hL : L.carrier = {x})
    (a : cohom A r y) (hy : y ∈ skeleton Y 0)
    (o : Orient.{u} (r+1)) (hd : disks a o) (c : Data L A (r+1)) :
    ∃ p : PartialMap L (r+1) y, read a p = c ∧
      Set.MapsTo p.map Set.univ (skeletonLT Y (r+2)) := by
  classical
  let b (i : Cell X (r+1)) := if h : i ∈ L.cells (r+1) then (0 : A)
    else c (generator o (L := L) ⟨i,h⟩)
  choose g hb hr q hq hv using fun i => smallDisk a hy o hd (b i)
  let old : C(skeletonLT X (r+1),Y) := ContinuousMap.const _ y
  obtain ⟨k,⟨hk,hg⟩,_⟩ := P202.Topology.attachmentPushout (r+1) old g hb
  let p : PartialMap L (r+1) y :=
    ⟨TopCat.ofHom ⟨fun t => k ⟨t.val,stageSubset hx hL _ t.property⟩,
      k.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,by
        intro t ht
        exact hk ⟨t.val, stageSubset hx hL _ ht⟩⟩
  refine ⟨p,?_,?_⟩
  · apply (dataEquiv (L := L) (A := A) o).1
    funext i
    have eq : diskMap L (r+1) i ≫ p = q i.val := by
      apply PairMap.ext
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro t
      exact (hg i.val t.down).trans (hq i.val t).symm
    have hc : read a (diskMap L (r+1) i ≫ p) (o 1) = read a p (generator o i) := by
      unfold Spec.read
      rw [Functor.map_comp]
      rfl
    change read a p (generator o i) = c (generator o i)
    rw [← hc]
    rw [eq,hv]
    exact dite_eq_right i.property
  · intro t _
    change k ⟨t.val,stageSubset hx hL _ t.property⟩ ∈ _
    generalize (⟨t.val,stageSubset hx hL _ t.property⟩ : skeletonLT X (r+2)) = z
    obtain ⟨s,rfl⟩ := (CWStructure.attachment_quotient _).surjective z
    rcases s with z|⟨i,w⟩
    · exact (hk z).symm ▸ (show old z ∈ skeletonLT Y (r+2) from vertex_mem hy)
    · change k (diskToSkeleton X CWStructure.boundary_lands (r+1) i w) ∈ _
      rw [hg]
      exact hr i w

open P202.Topology P202.Topology.DiskBoundaryFilling P202Specs.Topology in
lemma higherFill [PathConnectedSpace Y] (M : Model A r Y) (j : ℕ) (hj : r < j)
    (b : C(Sphere (j+2),Y)) : ∃ g : C(Disk (j+2),Y), ∀ z, g (boundaryInclusion _ z) = b z := by
  let q := cubeSpherePresentation j
  let a : CubeMap (j+1) (b q.pole) :=
    ⟨b.comp q.map, fun z hz => congrArg b (q.boundary z hz)⟩
  obtain ⟨e,_⟩ := higherBasepointTransport j Y (b q.pole) M.point
    (PathConnectedSpace.somePath _ _)
  have ha : cubeClass a = cubeClass (GenLoop.const : CubeMap (j+1) (b q.pole)) :=
    e.injective ((M.vanishes j hj.ne').elim _ _)
  obtain ⟨H⟩ := (higherClassEquality _ _ _ _ _).mp ha
  obtain ⟨f,hf⟩ := sphere_filling_of_nullhomotopic q.pole b
    (sphere_null_of_cube_null q b a (fun _ => rfl) H)
  let d : C(Disk (j+2),ClosedDisk (j+2)) :=
    ⟨fun z => ⟨z.val,by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property⟩,
      continuous_subtype_val.subtype_mk (fun z => by simpa only [Metric.mem_closedBall,dist_zero_right] using z.property)⟩
  exact ⟨f.comp d,hf⟩

open P202.Topology in
lemma unionExtension (n : ℕ) (k : C(skeletonLT X n,Y))
    (step : ∀ m, n ≤ m → ∀ b : C(Sphere m,Y),
      ∃ d : C(Disk m,Y), ∀ z, d (boundaryInclusion _ z) = b z) :
    ∃ f : C(X,Y), ∀ t : skeletonLT X n, f t.val = k t := by
  classical
  have next (i : ℕ) (g : C(skeletonLT X (n+i),Y)) :
      ∃ h : C(skeletonLT X (n+i+1),Y), ∀ z, h (oldSkeletonInclusion X _ z) = g z := by
    choose d hd using fun c => step (n+i) (by omega) (g.comp (attachingMap (n+i) c))
    obtain ⟨h,hg,_⟩ := attachmentPushout _ g d hd
    exact ⟨h,hg.1⟩
  let F : ∀ i : ℕ, C(skeletonLT X (n+i),Y) :=
    Nat.rec (motive := fun i => C(skeletonLT X (n+i),Y)) k (fun i g => (next i g).choose)
  have agree (i j : ℕ) (hij : i ≤ j) (t : X) (hi : t ∈ skeletonLT X (n+i))
      (hj : t ∈ skeletonLT X (n+j)) : F j ⟨t,hj⟩ = F i ⟨t,hi⟩ := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j h ih =>
      have hj' := skeletonLT_subset X (Nat.add_le_add_left h n) hi
      exact ((next j (F j)).choose_spec ⟨t,hj'⟩).trans (ih hj')
  have cover (x : X) : ∃ i, x ∈ skeletonLT X (n+i) := by
    obtain ⟨i,hi⟩ := HomotopyExtension.mem_some_skeleton x
    exact ⟨i,skeletonLT_subset X (by omega) hi⟩
  let f := fun x => F (cover x).choose ⟨x,(cover x).choose_spec⟩
  have value (i : ℕ) (t : skeletonLT X (n+i)) : f t.val = F i t := by
    rcases le_total i (cover t.val).choose with h|h
    · exact agree _ _ h _ t.property (cover t.val).choose_spec
    · exact (agree _ _ h _ (cover t.val).choose_spec t.property).symm
  refine ⟨⟨f,(continuityTest f).mpr ?_⟩,value 0⟩
  intro m c
  let l : C(Disk m,skeletonLT X (n+(m+1))) :=
    ⟨fun z => ⟨characteristic X m c z,skeletonLT_subset X (show m+1 ≤ n+(m+1) by omega)
        (diskToSkeleton X CWStructure.boundary_lands m c z).property⟩,
      (characteristic X m c).continuous.subtype_mk _⟩
  exact ((F (m+1)).continuous.comp l.continuous).congr (fun z => (value _ (l z)).symm)

open P202.Topology P202.Topology.HomotopyExtension in
lemma extendFilled [PathConnectedSpace Y] (M : Model A r Y) {x : X}
    (hx : x ∈ skeleton X 0) (hL : L.carrier = {x})
    (p : PartialMap L (r+1) M.point) (fill : ∀ i, fills p i) :
    ∃ f : C(X,Y), f x = M.point ∧ extendsMap p f := by
  let k : C(skeletonLT X (r+2),Y) :=
    ⟨fun t => p.map ⟨t.val,Or.inr t.property⟩,
      p.map.hom.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have bd (c : Cell X (r+2)) :
      ∃ d : C(Disk (r+2),Y), ∀ z, d (boundaryInclusion _ z) = k (attachingMap _ c z) := by
    by_cases hc : c ∈ L.cells (r+2)
    · refine ⟨ContinuousMap.const _ M.point,fun z => ?_⟩
      symm
      exact p.mapsTo (x := ⟨_,Or.inr (attachingMap _ c z).property⟩)
        (Or.inl (selected_disk_mem closureOpenCell L c hc (boundaryInclusion _ z)))
    · obtain ⟨d,hd⟩ := fill ⟨c,hc⟩
      exact ⟨⟨fun z => d (ULift.up z),d.hom.continuous.comp continuous_uliftUp⟩,
        fun z => hd ⟨ULift.up (boundaryInclusion _ z),sphere_norm z⟩⟩
  choose d hd using bd
  obtain ⟨g,hg,_⟩ := attachmentPushout (r+2) k d hd
  obtain ⟨f,hf⟩ := unionExtension (r+3) g (by
    rintro (_|_|j) hj b
    · omega
    · omega
    · exact higherFill M j (by omega) b)
  have he : extendsMap p f := by
    intro t
    let z : skeletonLT X (r+2) := ⟨t.val,stageSubset hx hL _ t.property⟩
    exact (hf (oldSkeletonInclusion X _ z)).trans (hg.1 z)
  have hxL : x ∈ L.carrier := hL.symm ▸ Set.mem_singleton x
  refine ⟨f,?_,he⟩
  exact (he ⟨x,Or.inl hxL⟩).trans (p.mapsTo (x := ⟨x,Or.inl hxL⟩) (Or.inl hxL))

open private JointTopology.CWTopology.skeletonPair from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology

lemma cellularExtension (hy : y ∈ skeleton Y 0) {x : X}
    (hx : x ∈ skeleton X 0) (hL : L.carrier = {x})
    (p : PartialMap L (r+1) y) (hp : Set.MapsTo p.map Set.univ (skeletonLT Y (r+2)))
    (f : C(X,Y)) (hf : f x = y) (he : extendsMap p f) :
    ∃ g : CellularMap X Y, g.map x = y ∧ extendsMap p g.map := by
  obtain ⟨B,hB⟩ := JointTopology.CWTopology.skeletonPair X (r+2)
  obtain ⟨g,hg,⟨H⟩⟩ := relativeCellularApproximation B f (by
    intro n t ht
    rw [P202.Topology.skeletonIndexing]
    have h : t ∈ skeletonLT X (r+2) := hB ▸ ht.1
    rw [he ⟨t,Or.inr h⟩]
    by_cases hn : r+2 ≤ n+1
    · exact skeletonLT_subset Y hn (hp (Set.mem_univ _))
    · have lo := skeletonLT_subset X (show n+1 ≤ r+1 by omega)
        (show t ∈ skeletonLT X (n+1) by rw [← P202.Topology.skeletonIndexing]; exact ht.2)
      have eq : p.map ⟨t,Or.inr h⟩ = y := p.mapsTo (Or.inr lo)
      rw [eq]
      exact vertex_mem hy)
  refine ⟨⟨g,?_⟩,?_,?_⟩
  · rintro (_|j)
    · simp [skeletonLT]
    · rw [← P202.Topology.skeletonIndexing,← P202.Topology.skeletonIndexing]
      exact hg j
  · exact (H.fst_eq_snd (show x ∈ B.carrier by rw [hB]; exact vertex_mem hx)).symm.trans hf
  · intro t
    exact (H.fst_eq_snd (show t.val ∈ B.carrier by
      rw [hB]; exact stageSubset hx hL _ t.property)).symm.trans (he t)

open P202Specs.Topology
open scoped unitInterval
abbrev Dmap (n : ℕ) (y : Y) := referenceDiskPair.{u} n ⟶ boundaryPair Y {y}

structure Chart (n : ℕ) where
  e : UnitCube n ≃ₜ (referenceDiskPair.{u} n).space
  bd : ∀ t, e t ∈ (referenceDiskPair.{u} n).subspace ↔ t ∈ CubeBoundary n

def Chart.cube {n : ℕ} (E : Chart.{u} n) (f : Dmap n y) : CubeMap n y :=
  ⟨f.map.hom.comp ⟨E.e,E.e.continuous⟩,fun t ht => f.mapsTo ((E.bd t).mpr ht)⟩

lemma Chart.inv_bd {n : ℕ} (E : Chart.{u} n) {z : (referenceDiskPair.{u} n).space}
    (h : z ∈ (referenceDiskPair.{u} n).subspace) : E.e.symm z ∈ CubeBoundary n :=
  (E.bd _).mp (by rw [Homeomorph.apply_symm_apply]; exact h)

lemma Chart.surj {n : ℕ} (E : Chart.{u} n) (q : HigherPi n Y y) :
    ∃ f : Dmap n y, cubeClass (E.cube f) = q := by
  obtain ⟨b,hb⟩ := Quotient.exists_rep q.unop
  let f : Dmap n y := ⟨TopCat.ofHom (b.val.comp ⟨E.e.symm,E.e.symm.continuous⟩),
    fun _ h => b.property _ (E.inv_bd h)⟩
  have he : E.cube f = b := by
    apply Subtype.ext
    ext t
    exact congrArg b.val (E.e.symm_apply_apply t)
  exact ⟨f,by rw [he]; exact congrArg MulOpposite.op hb⟩

lemma Chart.rel {n : ℕ} (E : Chart.{u} n) (f g : Dmap n y)
    (h : cubeClass (E.cube f) = cubeClass (E.cube g)) :
    Nonempty (f.map.hom.HomotopyRel g.map.hom (referenceDiskPair n).subspace) := by
  obtain ⟨H⟩ := (P202.Topology.higherClassEquality _ _ _ _ _).mp h
  refine ⟨{ toFun := fun p => H (p.1,E.e.symm p.2)
            continuous_toFun := H.continuous.comp
              (continuous_fst.prodMk (E.e.symm.continuous.comp continuous_snd))
            map_zero_left := fun z => (H.apply_zero _).trans
              (congrArg f.map.hom (E.e.apply_symm_apply z))
            map_one_left := fun z => (H.apply_one _).trans
              (congrArg g.map.hom (E.e.apply_symm_apply z))
            prop' := fun t z hz => (H.eq_fst t (E.inv_bd hz)).trans
              (congrArg f.map.hom (E.e.apply_symm_apply z)) }⟩

lemma diskCriterion (M : Model A r Y) (a : cohom A r M.point)
    (E : Chart.{u} (r+1)) (v : Orient.{u} (r+1))
    (hv : ∀ f : Dmap (r+1) M.point,
      read a f (v 1) = (M.label (cubeClass (E.cube f))).toAdd)
    (o : Orient.{u} (r+1)) : disks a o := by
  have scale (f : Dmap (r+1) M.point) (w : Orient.{u} (r+1)) (k : ℤ) :
      read a f (w k) = k • read a f (w 1) := by
    rw [← map_zsmul,← map_zsmul]
    simp
  constructor
  · intro b
    obtain ⟨f,hf⟩ := E.surj (M.label.symm (Multiplicative.ofAdd (o.symm (v 1) • b)))
    refine ⟨f,?_⟩
    have hmul : v.symm (o 1) * o.symm (v 1) = 1 := by
      apply o.injective
      rw [show v.symm (o 1) * o.symm (v 1) = v.symm (o 1) • o.symm (v 1) from rfl,
        map_zsmul,LinearEquiv.apply_symm_apply,← map_zsmul]
      simp
      exact v.apply_symm_apply _
    rw [← v.apply_symm_apply (o 1),scale,hv,hf,MulEquiv.apply_symm_apply]
    change v.symm (o 1) • o.symm (v 1) • b = b
    rw [← mul_smul,hmul,one_smul]
  · intro f g
    constructor
    · intro h
      apply E.rel
      apply M.label.injective
      apply Multiplicative.toAdd.injective
      rw [← hv,← hv,← o.apply_symm_apply (v 1),scale f,scale g,h]
    · rintro ⟨H⟩
      have hp : P202Specs.PrismHomotopy.PairHomotopy f g :=
        ⟨H.toHomotopy,fun t z => by
          change H (t,z.val) = M.point
          rw [H.eq_fst t z.property]
          exact f.mapsTo z.property⟩
      unfold Spec.read HDiskClass.Spec.R
      rw [(P202.PrismHomotopy.relativeHomology ℤ ℤ hp _).1]

open P202.Topology.DiskCylinder in
def standardChart (n : ℕ) : Chart.{u} n where
  e := (cube n).symm.trans (referenceDiskHomeomorph n).symm
  bd t := by
    change ‖((cube n).symm t).val‖ = 1 ↔ _
    rw [← cube_boundary,Homeomorph.apply_symm_apply]

def appendHomeo (n : ℕ) : (UnitCube n × I) ≃ₜ UnitCube (n+1) where
  toEquiv := (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => I))
  continuous_toFun := Continuous.finSnoc (A := fun _ => I) continuous_fst continuous_snd
  continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
    (continuous_apply (Fin.last n))

lemma append_bd (n : ℕ) (t : UnitCube n × I) :
    appendHomeo n t ∈ CubeBoundary (n+1) ↔ t ∈ HRel.Spec.J n ∪ HRel.Spec.T n := by
  change (∃ i, (Fin.snoc (α := fun _ => I) t.1 t.2 i = 0 ∨
    Fin.snoc (α := fun _ => I) t.1 t.2 i = 1)) ↔
    ((∃ i, t.1 i = 0 ∨ t.1 i = 1) ∨ t.2 = 0) ∨ t.2 = 1
  constructor
  · rintro ⟨i,h⟩
    cases i using Fin.lastCases with
    | last => simp only [Fin.snoc_last] at h; tauto
    | cast i => exact Or.inl (Or.inl ⟨i,by simpa only [Fin.snoc_castSucc] using h⟩)
  · rintro ((⟨i,hi⟩|h)|h)
    · exact ⟨i.castSucc,by simpa only [Fin.snoc_castSucc] using hi⟩
    · exact ⟨Fin.last n,Or.inl ((Fin.snoc_last ..).trans h)⟩
    · exact ⟨Fin.last n,Or.inr ((Fin.snoc_last ..).trans h)⟩

def diskIso (n : ℕ) (E : Chart.{u} (n+1)) :
    HDiskClass.Spec.disk.{u} n ≅ referenceDiskPair.{u} (n+1) := by
  let d : (HDiskClass.Spec.disk.{u} n).space ≃ₜ (referenceDiskPair.{u} (n+1)).space :=
    Homeomorph.ulift.trans ((appendHomeo n).trans E.e)
  have h (t : (HDiskClass.Spec.disk.{u} n).space) :
      d t ∈ (referenceDiskPair.{u} (n+1)).subspace ↔ t ∈ (HDiskClass.Spec.disk.{u} n).subspace :=
    (E.bd _).trans (append_bd n t.down)
  refine ⟨⟨TopCat.ofHom ⟨d,d.continuous⟩,fun t => (h t).mpr⟩,
    ⟨TopCat.ofHom ⟨d.symm,d.symm.continuous⟩,fun t ht => (h _).mp ?_⟩,?_,?_⟩
  · change d (d.symm t) ∈ (referenceDiskPair.{u} (n+1)).subspace
    rw [Homeomorph.apply_symm_apply]
    exact ht
  · exact PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext d.symm_apply_apply))
  · exact PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext d.apply_symm_apply))

lemma disksHigher [PathConnectedSpace Y] {h : Hure.{u}} (hn : normalized h)
    (M : Model A (r+1) Y) (a : cohom A (r+1) M.point) (ha : realizes h M a)
    (o : Orient.{u} (r+2)) : disks a o := by
  obtain ⟨z,g,f,hz,hg,hf,_,hh⟩ := hn.2.2
  obtain ⟨e,he⟩ := hz r
  let E := standardChart.{u} (r+2)
  let d := diskIso (r+1) E
  let v := e.symm.trans ((HDiskClass.Spec.R (r+2)).mapIso d).toLinearEquiv
  apply diskCriterion M a E v _ o
  intro k
  let b := E.cube k
  obtain ⟨t,ht,ht'⟩ := (hf r Y M.point).2.2 b
  have ht'' : HDiskClass.Spec.rep t = d.hom ≫ k := by
    apply PairMap.ext
    exact TopCat.hom_ext (ContinuousMap.ext (fun s => ht s.down))
  rw [← ha,hh,ht',hg,ht'',Functor.map_comp]
  have h1 : e.symm 1 = z r := e.symm_apply_eq.mpr he.symm
  change evaluation ℤ A _ _ a ((HDiskClass.Spec.R (r+2)).map k
    ((HDiskClass.Spec.R (r+2)).map d.hom (e.symm 1))) = _
  rw [h1]
  rfl

open P202.Topology P202.Topology.DiskBoundaryFilling
open P202.Homology.CellularDegrees.ConnectingBridge

lemma movePole [PathConnectedSpace Y] (q : CubeSpherePresentation r)
    (b : C(Sphere (r+2),Y)) (y : Y) :
    ∃ k : C(Sphere (r+2),Y), k q.pole = y ∧ b.Homotopic k := by
  let a : CubeMap (r+1) (b q.pole) :=
    ⟨b.comp q.map,fun z hz => congrArg b (q.boundary z hz)⟩
  let d := PathConnectedSpace.somePath (b q.pole) y
  obtain ⟨c,⟨H⟩⟩ := movingCubeLift r Y _ _ d a
  let Q : C(I × UnitCube (r+1),I × Sphere (r+2)) :=
    ⟨fun p => (p.1,q.map p.2),continuous_fst.prodMk (q.map.continuous.comp continuous_snd)⟩
  have hQ : Topology.IsQuotientMap Q := .of_surjective_continuous (fun p => by
    obtain ⟨z,hz⟩ := q.surjective p.2
    exact ⟨(p.1,z),Prod.ext rfl hz⟩) Q.continuous
  have hf : Function.FactorsThrough H.toHomotopy.toContinuousMap Q := by
    intro s t e
    have ht : s.1 = t.1 := congrArg (Prod.fst : I × Sphere (r+2) → I) e
    rcases q.fibers s.2 t.2 (congrArg (Prod.snd : I × Sphere (r+2) → _) e) with he|⟨hs,hr⟩
    · exact congrArg H.toHomotopy (Prod.ext ht he)
    · exact (H.boundary _ _ hs).trans ((congrArg d ht).trans (H.boundary _ _ hr).symm)
  let K := hQ.lift H.toHomotopy.toContinuousMap hf
  have hK (t : I) (z) : K (t,q.map z) = H.toHomotopy (t,z) :=
    DFunLike.congr_fun (hQ.lift_comp _ hf) (t,z)
  refine ⟨⟨fun z => K (1,z),K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ?_,⟨⟨K,?_,fun _ => rfl⟩⟩⟩
  · have h0 : (0 : UnitCube (r+1)) ∈ CubeBoundary (r+1) := ⟨0,Or.inl rfl⟩
    change K (1,q.pole) = y
    rw [← q.boundary _ h0,hK,H.boundary _ _ h0,d.target]
  · intro z
    obtain ⟨w,rfl⟩ := q.surjective z
    exact (hK 0 w).trans (H.toHomotopy.apply_zero w)

lemma detect [PathConnectedSpace Y] {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z]
    {h : Hure.{u}} (hn : normalized h) (M : Model A r Y) (a : cohom A r M.point)
    (ha : realizes h M a) (z : Z) (k : PointedMap Z Y z M.point)
    (hz : ∀ w, evaluation ℤ A (red M.point) ((r+1 : ℕ) : ℤ) a
      (project r M.point ((HDiskClass.Spec.H (r+1)).map (TopCat.ofHom k.map) w)) = 0)
    (b : CubeMap (r+1) z) :
    cubeClass (cubeMap k b) = cubeClass (GenLoop.const : CubeMap (r+1) M.point) := by
  let P := boundaryPair Z {z}
  letI : Nonempty P.sub := ⟨⟨z,rfl⟩⟩
  letI : Subsingleton P.sub := ⟨fun x y => Subtype.ext
    ((show x.val = z from x.property).trans (show y.val = z from y.property).symm)⟩
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective (project r z)).mp
    (singletonSubspace_projection_epi ℤ ℤ P _) (h r Z z (cubeClass b))
  rw [← higherInducedFormula]
  apply M.label.injective
  apply Multiplicative.toAdd.injective
  change (M.label (HPi.Spec.induced r k (cubeClass b))).toAdd = (M.label 1).toAdd
  rw [map_one,← ha,hn.1,← hw]
  let p : P ⟶ boundaryPair Y {M.point} :=
    ⟨TopCat.ofHom k.map,by intro t ht; change t = z at ht; rw [ht]; exact k.point⟩
  have eq := congrArg (fun f => homologyMap f ((r+1 : ℕ) : ℤ)) (projection_map HDiskClass.Spec.K p)
  simp only [homologyMap_comp] at eq
  exact (congrArg (evaluation ℤ A (red M.point) ((r+1 : ℕ) : ℤ) a)
    (congrArg (fun f => f w) eq)).trans (hz w)

lemma zero_fill [PathConnectedSpace Y] {h : Hure.{u}} (hn : normalized h)
    (M : Model A r Y) (a : cohom A r M.point) (ha : realizes h M a)
    (p : PartialMap L (r+1) M.point) (o : Orient.{u} (r+2)) (i : Index L (r+2))
    (hz : obstruction a p o i = 0) : fills p i := by
  let D := referenceDiskPair.{u} (r+2)
  let e := (referenceBoundarySphereHomeomorph.{u} (r+1)).trans Homeomorph.ulift
  letI : PathConnectedSpace (Sphere (r+2)) := P202.SpheresDisks.sphere_pathConnected r
  letI : PathConnectedSpace D.sub := e.symm.pathConnectedSpace
  let b : C(Sphere (r+2),Y) := (attaching p i).hom.comp ⟨e.symm,e.symm.continuous⟩
  let q := cubeSpherePresentation r
  obtain ⟨k,hk,⟨H⟩⟩ := movePole q b M.point
  let m : PointedMap D.sub Y (e.symm q.pole) M.point :=
    ⟨k.comp ⟨e,e.continuous⟩,(congrArg k (e.apply_symm_apply _)).trans hk⟩
  have he : TopCat.Homotopy (attaching p i) (TopCat.ofHom m.map) := by
    have h0 : b.comp ⟨e,e.continuous⟩ = (attaching p i).hom :=
      ContinuousMap.ext (fun z => congrArg (attaching p i).hom (e.symm_apply_apply z))
    change ContinuousMap.Homotopy (attaching p i).hom (k.comp ⟨e,e.continuous⟩)
    rw [← h0]
    exact H.compContinuousMap _
  have zero (w) : evaluation ℤ A (red M.point) ((r+1 : ℕ) : ℤ) a
      (project r M.point ((HDiskClass.Spec.H (r+1)).map (TopCat.ofHom m.map) w)) = 0 := by
    let v := o.trans (referenceDiskConnectingIso ℤ ℤ (r+1) (by omega)).toLinearEquiv
    obtain ⟨l,rfl⟩ := v.surjective w
    have hmap := (P202.PrismHomotopy.homology ℤ ℤ he ((r+1 : ℕ) : ℤ)).1
    have hlin : v l = l • v 1 := by rw [← map_zsmul]; simp
    unfold HDiskClass.Spec.H
    rw [← hmap,hlin,map_zsmul,map_zsmul,map_zsmul]
    exact (congrArg (fun z : A => l • z) hz).trans (smul_zero _)
  let c : CubeMap (r+1) (e.symm q.pole) :=
    ⟨⟨fun z => e.symm (q.map z),e.symm.continuous.comp q.map.continuous⟩,
      fun z h => congrArg e.symm (q.boundary z h)⟩
  have hc := detect hn M a ha _ m zero c
  obtain ⟨G⟩ := (higherClassEquality _ _ _ _ _).mp hc
  let k' := m.map.comp (⟨e.symm,e.symm.continuous⟩ : C(Sphere (r+2),D.sub))
  have hnul : k'.Nullhomotopic := by
    have aux (y : Y) (hy : k' q.pole = y) (b : CubeMap (r+1) y)
        (hb : ∀ z, b z = k' (q.map z))
        (H : CubeHomotopy b (GenLoop.const : CubeMap (r+1) y)) : k'.Nullhomotopic := by
      subst y
      exact sphere_null_of_cube_null q k' b hb H
    exact aux M.point m.point (cubeMap m c) (fun _ => rfl) G
  have heq : k' = k := ContinuousMap.ext fun z => congrArg k (e.apply_symm_apply z)
  rw [heq] at hnul
  obtain ⟨w,hw⟩ := hnul
  obtain ⟨f,hf⟩ := sphere_filling_of_nullhomotopic q.pole b ⟨w,⟨H.trans hw.some⟩⟩
  let d : C(D.space,ClosedDisk (r+2)) :=
    ⟨fun z => ⟨z.down.val,by simpa only [Metric.mem_closedBall,dist_zero_right] using z.down.property⟩,
      (continuous_subtype_val.comp continuous_uliftDown).subtype_mk
        (fun z => by simpa only [Function.comp_apply,Metric.mem_closedBall,dist_zero_right] using z.down.property)⟩
  exact ⟨TopCat.ofHom (f.comp d),fun t => (hf (e t)).trans
    (congrArg (attaching p i).hom (e.symm_apply_apply t))⟩

open P202Specs.SingularChains P202Specs.CellularDegrees P202Specs.SpheresDisks
open P202.Homology.CellularDegrees

def intervalCube : UnitCube 1 ≃ₜ I where
  toFun t := t 0
  invFun t _ := t
  left_inv t := funext fun i => congrArg t (Subsingleton.elim _ _)
  right_inv _ := rfl
  continuous_toFun := continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_id

open Convexity.StdSimplex in
def edgeChart (j : IntervalParametrization) : Chart.{u} 1 where
  e := intervalCube.trans (homeomorphI.symm.trans j.referenceHomeomorph)
  bd t := by
    change ‖(j.homeomorph (homeomorphI.symm (t 0))).val‖ = 1 ↔ _
    rw [← j.boundary]
    constructor
    · rintro ⟨i,h⟩
      refine ⟨0,?_⟩
      change t 0 = 0 ∨ t 0 = 1
      fin_cases i
      · right
        apply Subtype.ext
        have hh : 1 - (t 0).val = 0 := by simpa [homeomorphI,equivIcc] using h
        exact (sub_eq_zero.mp hh).symm
      · left
        apply Subtype.ext
        simpa [homeomorphI,equivIcc] using h
    · rintro ⟨i,hi⟩
      rw [Subsingleton.elim i 0] at hi
      rcases hi with h|h
      · exact ⟨1,by simp [h]⟩
      · exact ⟨0,by simp [h]⟩

lemma oneRepresentative (Z : TopCat.{u}) (c : Chains ℤ Z 1)
    (hc : P202Specs.SingularChains.boundary ℤ ℤ Z 0 c = 0) :
    ∃ z : (ordinaryComplex ℤ ℤ Z).cycles 1,
      (ordinaryComplex ℤ ℤ Z).iCycles 1 z = (ordinaryNonnegativeIso ℤ ℤ Z 1).inv c ∧
      (ordinaryComplex ℤ ℤ Z).homologyπ 1 z = P202Specs.HurewiczOne.cycleClass Z c hc := by
  let K := P202Specs.SingularChains.complex ℤ ℤ Z
  let S := K.sc' 2 1 0
  let z : LinearMap.ker S.g.hom := ⟨c,hc⟩
  let e := K.isoSc' 2 1 0 (by simp) (by simp)
  let w := ShortComplex.cyclesMap e.inv (S.moduleCatCyclesIso.inv z)
  let d := degreeEmbedding 0
  let h : d.f 1 = 1 := rfl
  refine ⟨(K.extendCyclesIso d h).inv w,?_,?_⟩
  · change ((K.extendCyclesIso d h).inv ≫ (K.extend d).iCycles 1) w = _
    rw [extendCyclesIso_inv_iCycles]
    have hw : K.iCycles 1 w = c := by
      change (ShortComplex.cyclesMap e.inv ≫ (K.sc 1).iCycles) (S.moduleCatCyclesIso.inv z) = _
      rw [ShortComplex.cyclesMap_i,ModuleCat.comp_apply,← ModuleCat.comp_apply S.moduleCatCyclesIso.inv,
        S.moduleCatCyclesIso_inv_iCycles]
      rfl
    rw [ModuleCat.comp_apply,hw]
    rfl
  · change ((K.extendCyclesIso d h).inv ≫ (K.extend d).homologyπ 1) w = _
    rw [← homologyπ_extendHomologyIso_inv,ModuleCat.comp_apply]
    have hw : K.homologyπ 1 w = (ShortComplex.homologyMap e.inv)
        (S.moduleCatHomologyIso.inv (S.moduleCatLeftHomologyData.π z)) := by
      change (ShortComplex.cyclesMap e.inv ≫ (K.sc 1).homologyπ) (S.moduleCatCyclesIso.inv z) = _
      rw [← ShortComplex.homologyπ_naturality,ModuleCat.comp_apply,
        ← ModuleCat.comp_apply S.moduleCatCyclesIso.inv,S.moduleCatCyclesIso_inv_π]
      rfl
    rw [hw]
    rfl

lemma compareCycle {C D B : ChainComplex (ModuleCat.{u} ℤ) ℤ}
    (f : C ⟶ B) (g : D ⟶ B) (x : C.X 1) (hx : C.d 1 (1-1) x = 0)
    (z : D.cycles 1) (he : f.f 1 x = g.f 1 (D.iCycles 1 z)) :
    homologyMap f 1 (classOf ℤ C 1 x hx) = homologyMap g 1 (D.homologyπ 1 z) := by
  let w := C.cyclesMk (i := 1) x (1-1) ((ComplexShape.down ℤ).next_eq' (by simp)) hx
  have hw : C.iCycles 1 w = x := HomologicalComplex.i_cyclesMk C (i := 1) x (1-1) ((ComplexShape.down ℤ).next_eq' (by simp)) hx
  change (C.homologyπ 1 ≫ homologyMap f 1) w = (D.homologyπ 1 ≫ homologyMap g 1) z
  rw [homologyπ_naturality,homologyπ_naturality,ModuleCat.comp_apply,ModuleCat.comp_apply]
  apply congrArg (B.homologyπ 1)
  apply (ModuleCat.mono_iff_injective (B.iCycles 1)).mp inferInstance
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,cyclesMap_i,cyclesMap_i,
    ModuleCat.comp_apply,ModuleCat.comp_apply,hw,he]

open P202Specs.HurewiczOne in
lemma diskOne [PathConnectedSpace Y] {h : Hure.{u}} (hn : normalized h)
    (M : Model A 0 Y) (a : cohom A 0 M.point) (ha : realizes h M a)
    (o : Orient.{u} 1) : disks a o := by
  obtain ⟨j⟩ := intervalParametrization_nonempty
  obtain ⟨v,hv⟩ := interval_generator.{0,0,u} ℤ ℤ j
  apply diskCriterion M a (edgeChart j) v _ o
  intro f
  let b := (edgeChart.{u} j).cube f
  let l := genLoopEquivOfUnique (Fin 1) b
  obtain ⟨hc,hc'⟩ := hn.2.1 Y M.point b
  obtain ⟨z,hz,hπ⟩ := oneRepresentative (TopCat.of Y) (pathChain l) hc
  erw [← ha,hc',← hπ,hv]
  apply congrArg (evaluation ℤ A (red M.point) _ a)
  apply compareCycle (relativeMap (ordinaryFunctor ℤ ℤ) f)
    (projection (ordinaryFunctor ℤ ℤ) (boundaryPair Y {M.point}))
  erw [hz]
  have hs : (TopCat.toSSet.map f.map).app (Opposite.op (SimplexCategory.mk 1)) j.simplex =
      pathSimplex (X := TopCat.of Y) l := by
    apply (simplexEquiv (TopCat.of Y) 1).injective
    unfold pathSimplex
    erw [Equiv.apply_symm_apply]
    apply ContinuousMap.ext
    intro s
    change f.map (j.referenceHomeomorph s) =
      f.map (j.referenceHomeomorph (Convexity.StdSimplex.homeomorphI.symm
        (Convexity.StdSimplex.homeomorphI s)))
    rw [Homeomorph.symm_apply_apply]
  erw [relativeSimplexChain_map,hs]
  rfl

lemma classifyDisks [PathConnectedSpace Y] {h : Hure.{u}} (hn : normalized h)
    (M : Model A r Y) (a : cohom A r M.point) (ha : realizes h M a)
    (o : Orient.{u} (r+1)) : disks a o := by
  cases r with
  | zero => exact diskOne hn M a ha o
  | succ r => exact disksHigher hn M a ha o

lemma assemble [PathConnectedSpace Y] {h : Hure.{u}} (hn : normalized h)
    (M : Model A r Y) (hs : HEM.Spec.sparse M) (a : cohom A r M.point)
    (ha : realizes h M a) {x : X} (hx : x ∈ skeleton X 0) (hL : L.carrier = {x}) :
    statement x L M a := by
  obtain ⟨v⟩ := orientation L (r+1)
  obtain ⟨d⟩ := orientation L (r+2)
  refine ⟨normalForm hx hL M hs,⟨v⟩,⟨d⟩,
    fun o => ⟨classifyDisks hn M a ha o,dataEquiv o⟩,
    glue hx hL a M.vertex v (classifyDisks hn M a ha v),?_⟩
  intro p
  have ext (hc : Spec.delta (Spec.read a p) = 0) :
      ∃ f : C(X,Y), f x = M.point ∧ extendsMap p f := by
    apply extendFilled M hx hL p
    intro i
    apply zero_fill hn M a ha p d i
    rw [incidence,hc]
    rfl
  refine ⟨fun o i => ⟨incidence a p o i,filled_zero a p o i,zero_fill hn M a ha p o i⟩,
    ⟨?_,ext⟩,?_,pullback a p⟩
  · rintro ⟨f,_,he⟩
    exact necessary a p he
  · intro hp hc
    obtain ⟨f,hf,he⟩ := ext hc
    exact cellularExtension M.vertex hx hL p hp f hf he

theorem representCells_conditional.{w,t} :
    HUniversal.Spec.universal.{w,t} → Spec.representCells.{w,t} := by
  rintro ⟨h,hn,hu,_⟩
  refine ⟨h,hn,?_⟩
  intro A _ r Y _ _ M hs
  obtain ⟨hy,a,ha,_⟩ := hu A r Y M
  letI := hy
  refine ⟨hy,a,ha,?_⟩
  intro X _ _ x hx
  refine ⟨P202.Topology.CellularApproximation.exists_vertexSubcomplex x hx,?_⟩
  intro L hL
  refine ⟨assemble hn M hs a ha hx hL,?_⟩
  intro e p o d i
  exact wordFormula _ p o d i

end JointTopology.Homotopy.HRepresentCells

universe v8_closure_6f4314ab808db0cc_u0 v8_closure_6f4314ab808db0cc_u1
theorem _root_.«JointTopology».«Homotopy».«HRepresentCells».«representCells» : _root_.«JointTopology».«Homotopy».«HRepresentCells».«Spec».«representCells».{v8_closure_6f4314ab808db0cc_u0, v8_closure_6f4314ab808db0cc_u1} :=
  @_root_.«JointTopology».«Homotopy».«HRepresentCells».«representCells_conditional».{v8_closure_6f4314ab808db0cc_u0, v8_closure_6f4314ab808db0cc_u1} (@_root_.«JointTopology».«Homotopy».«HUniversal».«universal».{v8_closure_6f4314ab808db0cc_u0, v8_closure_6f4314ab808db0cc_u1})
