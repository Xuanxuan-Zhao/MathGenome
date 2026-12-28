import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BObLoops
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLoopCochain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HHureOne
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.WhiteheadSubcomplexRetraction
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees

noncomputable section
namespace JointTopology.Bundles.Loop
open P202.Cellular P202Specs.Topology unitInterval Incidence CategoryTheory
open P202.Topology P202.Homology.CellLocalization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u

theorem presentations : presentationsType.{u} := by
  intro X _ _ d
  let := skeletalCWStructure (X := X) 3
  let L := skeletalSubcomplex (skeletonLT X 3) 2
  have dim : ∀ k, ∀ c : Cell (skeletonLT X 3) k, c ∉ L.cells k → k = 2 := by
    intro k c h
    change ¬ k < 2 at h
    have hk : k < 3 := c.property
    omega
  obtain ⟨G,n,A,c,h0,_,hr,he⟩ := normalization 2 (by decide) _ L dim (spherePair 2)
    (.inl rfl) (attachingMap 3 d) (fun _ h => False.elim h)
  obtain ⟨s,hu,ho,_⟩ := sourceSigns.{0,0} 2 (by decide) _ (.inl rfl) n A
  let g : C(Sphere 3 × I,X) := ⟨fun z => (G z).val,continuous_subtype_val.comp G.continuous⟩
  obtain ⟨H,_,hH⟩ := diskCylinderExtension 3 (characteristic X 3 d) g
    (fun z => congrArg Subtype.val (h0 z))
  refine ⟨⟨⟨fun z => H (z,1),H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    G,h0,fun z => (hH z 1).symm,n,A,fun i => (c i).val,s,hu,ho,?_,?_⟩⟩
  · intro z hz
    have h := hr z hz
    unfold L at h
    rw [skeletalSubcomplex_carrier] at h
    have hs : skeletonLT (skeletonLT X 3) 2 =
        (Subtype.val : skeletonLT X 3 → X) ⁻¹' skeletonLT X 2 := skeletal_skeletonLT 3 2
    rw [hs] at h
    exact (hH z 1).symm ▸ (show g (z,1) ∈ skeletonLT X 2 from h)
  · intro i z
    exact (hH _ 1).trans (congrArg Subtype.val ((he i).2 z))

open P202Specs.RelativeSingularChains P202Specs.SingularChains P202Specs.CellularChains
open P202Specs.HurewiczOne P202.HurewiczOne

namespace Boundary
open P202.Homology.CellularDegrees.ConnectingBridge
abbrev B := referenceDiskPair.{0} 2
abbrev S := upPair.{0} (spherePair 2)
abbrev H1 := homologyFunctor.{0,0,0} ℤ ℤ 1

lemma natural {P Q : Pair.{0}} (f : P ⟶ Q) (z : (H 2).obj P) :
    pairConnecting ℤ ℤ Q 1 ((H 2).map f z) =
      H1.map f.restrict (pairConnecting ℤ ℤ P 1 z) := by
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (P202.Homology.pairConnecting_natural ℤ ℤ f 1).symm) z

/-- Apply the connecting map to the orientation formula. Its source term
vanishes because the original sphere is relative to the empty set. Every
boundary class is available since the disk connecting map is invertible. -/
lemma cancel {n : ℕ} {R : Pair.{0}} (j : S ⟶ R) (a : Fin n → (B ⟶ R))
    (s : Fin n → ℤ) (o : (H 2).obj S ≃ₗ[ℤ] (H 2).obj B)
    (e : ∀ z, (H 2).map j z = ∑ i, s i • (H 2).map (a i) (o z))
    (v : H1.obj B.sub) :
    ∑ i, s i • H1.map (a i).restrict v = 0 := by
  let : IsEmpty S.sub := ⟨fun z => z.property⟩
  have hz := P202.SingularDegreeZero.emptyOrdinary ℤ ℤ S.sub 1
  let := reference_pairConnecting_isIso.{0,0,0} ℤ ℤ 1 (by decide)
  obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (pairConnecting ℤ ℤ B 1)).mp inferInstance v
  obtain ⟨z,rfl⟩ := o.surjective w
  have h := congrArg (fun y => pairConnecting ℤ ℤ R 1 y) (e z)
  dsimp only at h
  rw [natural, map_sum] at h
  have zero : pairConnecting ℤ ℤ S 1 = 0 := hz.eq_of_tgt _ _
  have hzero : pairConnecting ℤ ℤ S 1 z = 0 := by rw [zero]; rfl
  rw [hzero,map_zero] at h
  simpa only [map_zsmul,natural] using h.symm

def point : C(Sphere 2,B.sub) :=
  ⟨fun z => ⟨ULift.up (boundaryInclusion 2 z),mem_sphere_zero_iff_norm.mp z.property⟩,
   (continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

def turn {Y : TopCat.{0}} (f : C(Sphere 2,Y)) : H1.obj Y :=
  cycleClass Y (pathChain (X := Y) (around f)) (loop_is_cycle _ _)

lemma turn_map {Y Z : TopCat.{0}} (g : Y ⟶ Z) (f : C(Sphere 2,Y)) :
    H1.map g (turn f) = turn (Y := Z) (g.hom.comp f) := by
  apply Homotopy.HHureOne.cycle_map g
    ⟨_,loop_is_cycle _ (around f)⟩ ⟨_,loop_is_cycle _ (around (g.hom.comp f))⟩
  exact P202.SingularChains.chainMap_single ℤ ℤ g 1 _ _

end Boundary

variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
  {D : X → Type} [∀ x, TopologicalSpace (D x)] {inc : ∀ x, D x → E}

def readLoop (M : Coefficients inc) {x : X} (f : C(Sphere 2,D x)) : Coeff M.L x :=
  (M.identify _ _ (cls (around f))).toAdd

/-- The source uses traversal order. Removing the opposite reverses the
product, which is harmless in the abelian coefficient group. -/
def readHom (M : Coefficients inc) (x : X) (a : D x) :
    Pi1 (D x) a →* Multiplicative (Coeff M.L x) where
  toFun g := M.identify x a g.unop
  map_one' := map_one (M.identify x a)
  map_mul' g h := by rw [MulOpposite.unop_mul,map_mul,mul_comm]

/-- Use the inverse Hurewicz map with connectors to one basepoint. -/
def readH (M : Coefficients inc) (x : X) (a : D x) (l : ∀ b, Path a b) :
    Boundary.H1.obj (TopCat.of (D x)) →+ Coeff M.L x :=
  (Abelianization.lift (readHom M x a)).toAdditiveLeft.comp
    (inverseOnHomology (X := TopCat.of (D x)) l).toAddMonoidHom

lemma readH_turn (M : Coefficients inc) (x : X) (a : D x) (l : ∀ b, Path a b)
    (f : C(Sphere 2,D x)) :
    readH M x a l (Boundary.turn (Y := TopCat.of (D x)) f) = readLoop M f := by
  unfold readH Boundary.turn
  rw [AddMonoidHom.comp_apply]
  refine (congrArg (Abelianization.lift (readHom M x a)).toAdditiveLeft (inverseOnHomology_cycleClass (X := TopCat.of (D x)) l _ _)).trans ?_
  rw [connectorChain_pathChain]
  let p := l (f (positive 0))
  have e : FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm (cls (around f)) =
      cls ((p.trans (around f)).trans p.symm) := by
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.trans ⟦p.symm.symm⟧ (Path.Homotopic.Quotient.trans ⟦around f⟧ ⟦p.symm⟧) = _
    rw [Path.symm_symm]
    exact (Path.Homotopic.Quotient.trans_assoc ⟦p⟧ ⟦around f⟧ ⟦p.symm⟧).symm
  change (M.identify x a (cls ((p.trans (around f)).trans p.symm))).toAdd = _
  rw [← e,M.change]
  rfl

def Chart.atPoint {F : C(Disk 3,X)} (T : Chart inc F)
    (f : C(Sphere 2,D (F (center 3)))) (y : Disk 3) : C(Sphere 2,D (F y)) :=
  ⟨fun z => (T.e y).symm (f z),(T.e y).symm.continuous.comp f.continuous⟩

lemma along_chart (M : Coefficients inc) {F : C(Disk 3,X)} (T : Chart inc F)
    (f : C(Sphere 2,D (F (center 3)))) {y : Disk 3} (p : Path (center 3) y) :
    lifted M.L ⟦p.map F.continuous⟧ (readLoop M (T.atPoint f y)) = readLoop M f := by
  have h := M.move (F.comp p.toContinuousMap)
    (fun t => T.atPoint f (p t) (positive 0)) (fun t => around (T.atPoint f (p t)))
    (T.backward (p.toContinuousMap.comp ⟨Prod.fst,continuous_fst⟩)
      (f.comp ⟨fun z => positive z.2,positive_continuous.comp continuous_snd⟩))
  have aux (x z : Disk 3) (e : x = p 0) (e' : z = p 1) :
      lifted M.L ⟦(p.map F.continuous).cast
        (congrArg F (e.trans p.source)) (congrArg F (e'.trans p.target))⟧
        (readLoop M (T.atPoint f z)) = readLoop M (T.atPoint f x) := by
    subst x z
    unfold lifted
    apply LinearEquiv.injective (LocalSystems.transport (X := TopCat.of X) M.L _)
    rw [LinearEquiv.apply_symm_apply]
    exact h.symm
  have he : T.atPoint f (center 3) = f := by
    ext z
    exact (T.e _).injective ((Homeomorph.apply_symm_apply _ _).trans (T.normalized _).symm)
  exact (aux _ _ p.source.symm p.target.symm).trans (congrArg (readLoop M) he)

open Boundary

abbrev complement {n : ℕ} (A : Family (spherePair 2) 2 n) :=
  upPair.{0} ⟨(spherePair 2).space,A.rest⟩

def rim {n : ℕ} (A : Family (spherePair 2) 2 n) (i : Fin n) :
    C(Sphere 2,(complement A).sub) :=
  ⟨fun z => ⟨ULift.up (A.param i (boundaryInclusion 2 z)),
    A.bd i _ (mem_sphere_zero_iff_norm.mp z.property)⟩,
    (continuous_uliftUp.comp ((A.param i).continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩

lemma sum_read (M : Coefficients inc) {x : X} [PathConnectedSpace (D x)]
    {n : ℕ} (A : Family (spherePair 2) 2 n) (s : Fin n → ℤ)
    (h : ∃ o, Oriented.{0} A s o) (g : C((complement A).sub,D x)) :
    ∑ i, s i • readLoop M (g.comp (rim A i)) = 0 := by
  obtain ⟨o,hj,ha,e⟩ := h
  let R := complement A
  let j : S ⟶ R := fromSmall (P := spherePair 2) (Q := R) ⟨ULift.up,continuous_uliftUp⟩ hj
  let a : Fin n → (B ⟶ R) := fun i => fromDisk (m := 2) (Q := R)
    ⟨fun z => ULift.up (A.param i z),continuous_uliftUp.comp (A.param i).continuous⟩ (ha i)
  have eq := cancel j a s o e (turn (Y := B.sub) point)
  let t : R.sub ⟶ TopCat.of (D x) := TopCat.ofHom g
  let b : D x := Classical.choice (inferInstance : Nonempty (D x))
  let l := fun y => PathConnectedSpace.somePath b y
  have h' := congrArg (fun v => readH M x b l (H1.map t v)) eq
  dsimp only at h'
  simp only [map_sum,map_zsmul,map_zero,turn_map,readH_turn] at h'
  exact h'

def Chart.restrictDisk {F : C(Disk 3,X)} (T : Chart inc F) (a : C(Disk 2,Disk 3)) :
    Chart inc (F.comp a) where
  e z := (T.e (a z)).trans (T.e (a (center 2))).symm
  normalized v := Homeomorph.symm_apply_apply _ v
  forward z v h := (T.e _).symm.continuous.comp (T.forward (a.comp z) v h)
  backward z v := T.backward (a.comp z)
    ⟨fun t => T.e (a (center 2)) (v t),(T.e _).continuous.comp v.continuous⟩

variable [CWStructure X]

def traceLoop (s : Section inc 1) (f : C(Disk 2,X))
    (h : ∀ z, f (boundaryInclusion 2 z) ∈ skeletonLT X 2) (U : Chart inc f) :
    C(Sphere 2,D (f (center 2))) :=
  ⟨fun z => U.e _ (s.val ⟨_,h z⟩),U.forward
    ⟨boundaryInclusion 2,continuous_subtype_val.subtype_mk _⟩
    (fun z => s.val ⟨_,h z⟩)
    (s.cont.comp ((f.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk h))⟩

/-- Restrict the large chart and renormalize at the incidence disk center.
The cylinder of loops in this chart computes the required transport. -/
lemma compare_disk (M : Coefficients inc) (s : Section inc 1)
    {F : C(Disk 3,X)} (T : Chart inc F) (a : C(Disk 2,Disk 3))
    (g : C(Sphere 2,D (F (center 3))))
    (h : ∀ z, F (a (boundaryInclusion 2 z)) ∈ skeletonLT X 2)
    (hg : ∀ z, g z = T.e (a (boundaryInclusion 2 z)) (s.val ⟨_,h z⟩))
    (f : C(Disk 2,X)) (e : f = F.comp a)
    (hf : ∀ z, f (boundaryInclusion 2 z) ∈ skeletonLT X 2)
    (v : Coeff M.L (f (center 2)))
    (hv : ∀ U, v = readLoop M (traceLoop s f hf U)) :
    lifted M.L ⟦((radial (a (center 2))).map F.continuous).cast rfl
      (congrArg (fun k : C(Disk 2,X) => k (center 2)) e)⟧ v = readLoop M g := by
  subst f
  rw [hv (T.restrictDisk a)]
  have he : traceLoop s (F.comp a) hf (T.restrictDisk a) = T.atPoint g (a (center 2)) := by
    ext z
    exact congrArg (T.e (a (center 2))).symm (hg z).symm
  rw [he]
  exact along_chart M T g (radial _)

omit [CWStructure X] in
lemma lifted_trans (L : LocalSystems.integral.{0,u} X) {b x y : X}
    (p : Path.Homotopic.Quotient b x) (q : Path.Homotopic.Quotient x y)
    (v : Coeff L y) : lifted L (p.trans q) v = lifted L p (lifted L q v) := by
  apply (LocalSystems.transport (X := TopCat.of X) L (p.trans q)).injective
  rw [lifted,LinearEquiv.apply_symm_apply]
  have h (w : Coeff L b) :
      LocalSystems.transport (X := TopCat.of X) L (p.trans q) w =
      LocalSystems.transport (X := TopCat.of X) L q
        (LocalSystems.transport (X := TopCat.of X) L p w) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (L.map_comp (FundamentalGroupoid.fromPath p) (FundamentalGroupoid.fromPath q))) w
  rw [h,lifted,LinearEquiv.apply_symm_apply,lifted,LinearEquiv.apply_symm_apply]

/-- Signed cellular coboundary evaluated after any choice of reference path. -/
theorem cocycle : cocycleType.{u} := by
  intro X E _ _ _ D _ inc simple charts M s w hw d P b p
  obtain ⟨T⟩ := charts 3 P.F
  let r : C((complement P.disks).sub,Disk 3) :=
    ⟨fun z => boundaryInclusion 3 z.val.down,
      (continuous_subtype_val.subtype_mk _).comp (continuous_uliftDown.comp continuous_subtype_val)⟩
  let v : C((complement P.disks).sub,skeletonLT X 2) :=
    ⟨fun z => ⟨P.F (r z), P.rest z.val.down z.property⟩,
      (P.F.continuous.comp r.continuous).subtype_mk _⟩
  let g : C((complement P.disks).sub,D (P.F (center 3))) :=
    ⟨fun z => T.e (r z) (s.val (v z)),T.forward r _ (s.cont.comp v.continuous)⟩
  have term (i : Fin P.n) :
      lifted M.L ⟦P.route i⟧ (w (P.cell i)) = readLoop M (g.comp (rim P.disks i)) := by
    let a : C(Disk 2,Disk 3) :=
      ⟨fun z => boundaryInclusion 3 (P.disks.param i z),
        (continuous_subtype_val.subtype_mk _).comp (P.disks.param i).continuous⟩
    exact compare_disk M s T a (g.comp (rim P.disks i))
      (fun z => (v (rim P.disks i z)).property) (fun z => rfl)
      (characteristic X 2 (P.cell i)) (ContinuousMap.ext fun z => (P.onDisk i z).symm)
      (fun z => (attachingMap 2 (P.cell i) z).property) (w (P.cell i)) (hw (P.cell i))
  let := (simple (P.F (center 3))).1
  have h := sum_read M P.disks P.sign P.oriented g
  simp only [lifted_trans,term]
  unfold lifted
  simp only [← map_zsmul, ← map_sum, h, map_zero]

end JointTopology.Bundles.Loop
