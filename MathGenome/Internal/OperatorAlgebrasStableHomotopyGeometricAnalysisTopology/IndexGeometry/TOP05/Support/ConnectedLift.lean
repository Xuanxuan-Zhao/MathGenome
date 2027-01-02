import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ConnectedLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cellular
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEquivLift
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
open scoped unitInterval
open JointGeometry.Spectra.Specs JointTopology JointTopology.Homotopy
open HCG HReplacements P202.Cellular P202Specs.Topology P202.Topology
open HTransport.Spec (bd Fiber)
open HPrism.Spec (Cube)
open private sectionMap from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HTransport
open private paste endpointWeak diskLift contRun from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HEquivLift
namespace IndexGeometry.TOP05.ConnectedLift
open Spaces

-- Dimension-restricted form of HEquivLift.fillCube and diskLift.
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
open DiskBoundaryFilling in
private theorem fillBounded {k n : ℕ} (hn : n ≤ k)
    (hw : connected ((k : ℤ)-1) (TopCat.of X)) (b : C(↥(bd n),X)) :
    ∃ l : C(Cube n,X), ∀ z : bd n, l z.val = b z := by
  match n with
  | 0 =>
    obtain ⟨x⟩ := hw.1 (by omega)
    refine ⟨ContinuousMap.const _ x,fun z => ?_⟩
    obtain ⟨i,_⟩ := z.property
    exact Fin.elim0 i
  | 1 =>
    let a : bd 1 := ⟨fun _ => 0,0,Or.inl rfl⟩
    let c : bd 1 := ⟨fun _ => 1,0,Or.inr rfl⟩
    let : PathConnectedSpace X := hw.2.1 (by omega)
    have j : Joined (b a) (b c) := PathConnectedSpace.joined _ _
    obtain ⟨p⟩ := j
    refine ⟨⟨fun x => p (x 0),p.continuous.comp (continuous_apply 0)⟩,fun z => ?_⟩
    obtain ⟨i,h|h⟩ := z.property
    · have hz : z = a := Subtype.ext (funext fun k => (congrArg z.val
        (Subsingleton.elim k i)).trans h)
      subst z
      exact p.source
    · have hz : z = c := Subtype.ext (funext fun k => (congrArg z.val
        (Subsingleton.elim k i)).trans h)
      subst z
      exact p.target
  | n+2 =>
    let e := DiskCylinder.cube (n+2)
    let d : C(Sphere (n+2),↥(bd (n+2))) :=
      ⟨fun s => ⟨e (boundaryInclusion _ s), (DiskCylinder.cube_boundary _ _).mpr
        (mem_sphere_zero_iff_norm.mp s.property)⟩,
        (e.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
    let m := b.comp d
    let q := cubeSpherePresentation n
    let a : CubeMap (n+1) (m q.pole) :=
      ⟨m.comp q.map, fun z hz => congrArg m (q.boundary z hz)⟩
    let : Subsingleton (HomotopyGroup.Pi (n+1) X (m q.pole)) :=
      hw.2.2 (n+1) (by omega) (by omega) _
    have he := Subsingleton.elim (cubeClass a)
      (cubeClass (GenLoop.const : CubeMap (n+1) (m q.pole)))
    obtain ⟨H⟩ := (higherClassEquality _ _ _ _ _).mp he
    obtain ⟨g,hg⟩ := sphere_filling_of_nullhomotopic q.pole m
      (sphere_null_of_cube_null q m a (fun _ => rfl) H)
    refine ⟨g.comp ⟨_, (cellularDiskHomeomorph _).continuous.comp e.symm.continuous⟩,
      fun z => ?_⟩
    have hz : ‖(e.symm z.val).val‖ = 1 := (DiskCylinder.cube_boundary _ _).mp
      (show e (e.symm z.val) ∈ CubeBoundary _ by rw [e.apply_symm_apply]; exact z.property)
    let s : Sphere (n+2) := ⟨_,mem_sphere_zero_iff_norm.mpr hz⟩
    exact (hg s).trans (congrArg b (Subtype.ext (e.apply_symm_apply z.val)))


variable {V W : BasedSpace.{u}} (p : Maps V W)
private def endpoint : C(mappingPath p.hom,W) :=
  ⟨_,continuous_pathProj p.hom⟩

private abbrev Raw (y : W) := {q : V × C(I,W) // q.2 0 = p q.1 ∧ q.2 1 = y}

private def toRaw (y : W) : HTransport.Spec.Fiber (endpoint p) y → K (Raw p y) :=
  fun z => forgetK.symm ⟨(pathSource p.hom (forgetK z).val,
    forgetK (forgetK (forgetK z).val).val.2),
    (forgetK (forgetK z).val).property,(forgetK z).property⟩

private def fromRaw (y : W) : K (Raw p y) → HTransport.Spec.Fiber (endpoint p) y :=
  fun z => forgetK.symm ⟨forgetK.symm ⟨((forgetK z).val.1,forgetK.symm (forgetK z).val.2),
    (forgetK z).property.1⟩,(forgetK z).property.2⟩

private theorem toRaw_cont (y : W) : Continuous (toRaw p y) := by
  have c : Continuous (fun z : HTransport.Spec.Fiber (endpoint p) y => (forgetK z).val) :=
    continuous_subtype_val.comp continuous_forgetK
  apply (HCGMaps.liftMap _).mpr
  exact (((continuous_pathSource p.hom).comp c).prodMk
    (continuous_forgetK.comp (continuous_subtype_val.comp (continuous_forgetK.comp c)).snd)).subtype_mk _

private theorem fromRaw_cont (y : W) : Continuous (fromRaw p y) := by
  have c : Continuous (fun z : K (Raw p y) => (forgetK z).val) :=
    continuous_subtype_val.comp continuous_forgetK
  apply (HCGMaps.liftMap _).mpr
  exact (HCGMaps.liftContinuous ((c.fst.prodMk (HCGMaps.liftContinuous c.snd)).subtype_mk
    (fun z => (forgetK z).property.1))).subtype_mk _

private theorem disk [CompactlyGeneratedSpace V] [CompactlyGeneratedSpace W]
    (n : ℕ) (hn : HPi.Spec.weakEquivalence p.hom ∨ ∃ k, connectedMap k p ∧ n ≤ k)
    (b : C(Disk n,W)) (a : C(Sphere n,mappingPath p.hom))
    (ha : ∀ s, endpoint p (a s) = b (boundaryInclusion n s)) :
    ∃ l : C(Disk n,mappingPath p.hom), (∀ x, endpoint p (l x) = b x) ∧
      ∀ s, l (boundaryInclusion n s) = a s := by
  obtain ⟨_,_,hp⟩ := HPathFib.endpoint p.hom
  rcases hn with hw | ⟨k,hw,le⟩
  · exact diskLift (endpoint p) hp (endpointWeak p.hom hw) n b a ha
  let q := endpoint p
  let e := DiskCylinder.cube n
  let B := b.comp ⟨_, e.symm.continuous⟩
  let d : C(↥(bd n),Sphere n) :=
    ⟨fun z => ⟨(e.symm z.val).val,mem_sphere_zero_iff_norm.mpr
      ((DiskCylinder.cube_boundary _ _).mp (show e (e.symm z.val) ∈ CubeBoundary n by
        rw [e.apply_symm_apply]; exact z.property))⟩,
      (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let c : Cube n := fun _ => 0
  obtain ⟨f,hf⟩ := HTransport.disk q hp B c
  have hs (z : bd n) : q ((a.comp d) z) = B z.val := ha (d z)
  let := HCGMaps.raiseProbes.{0,u} ↥(bd n)
  let s := sectionMap (p := q) (a := B) (a.comp d) ⟨Subtype.val,continuous_subtype_val⟩ hs
  obtain ⟨l,hl,he⟩ := (HTransport.extension q hp B c f hf (a.comp d) hs).mpr
    (by
      let t : C(↥(bd n), K (Raw p (B c))) := ⟨_, (toRaw_cont p _).comp (f.comp s).continuous⟩
      obtain ⟨g,hg⟩ := fillBounded (X := K (Raw p (B c))) le (hw (B c)) t
      exact ⟨⟨_, (fromRaw_cont p _).comp g.continuous⟩,fun z => congrArg (fromRaw p _) (hg z)⟩)
  refine ⟨l.comp ⟨_,e.continuous⟩,fun x => (hl (e x)).trans
    (congrArg b (e.symm_apply_apply x)),fun x => ?_⟩
  let z : bd n := ⟨e (boundaryInclusion _ x),(DiskCylinder.cube_boundary _ _).mpr
    (mem_sphere_zero_iff_norm.mp x.property)⟩
  exact (he z).trans (congrArg a (Subtype.ext (congrArg (fun u : Disk n => u.val)
    (e.symm_apply_apply (boundaryInclusion n x)))))

private def Stage {Z : Type u} [TopologicalSpace Z] (b : C(Z,W)) (U : Set Z) :=
  {a : C(U,mappingPath p.hom) // ∀ x, endpoint p (a x) = b x.val}

private theorem step [CompactlyGeneratedSpace V] [CompactlyGeneratedSpace W]
    {Z : Type u} [TopologicalSpace Z] {A : Set Z} (R : RelativeCWAttachment Z A)
    (hp : HPi.Spec.weakEquivalence p.hom ∨
      ∃ k, connectedMap k p ∧ ∀ n, Nonempty (R.layer n).Index → n ≤ k)
    (b : C(Z,W)) (n : ℕ) (a : Stage p b (R.stage n)) :
    ∃ l : Stage p b (R.stage (n+1)), ∀ x, l.val (Set.inclusion (R.layer n).le x) = a.val x := by
  let D := R.layer n
  let d (i : D.Index) : C(Disk n,W) :=
    ⟨_, b.continuous.comp (continuous_subtype_val.comp (D.disk i).continuous)⟩
  have hn (i : D.Index) : HPi.Spec.weakEquivalence p.hom ∨ ∃ k, connectedMap k p ∧ n ≤ k :=
    hp.imp_right fun ⟨k,h,h'⟩ => ⟨k,h,h' n ⟨i⟩⟩
  choose L hL hS using fun i => disk p n (hn i) (d i) (a.val.comp (D.attach i))
    (fun s => (a.property _).trans (congrArg b (congrArg Subtype.val (D.boundary i s)).symm))
  obtain ⟨l,hl,hd⟩ := paste D a.val L hS
  refine ⟨⟨l,?_⟩,hl⟩
  intro x
  obtain ⟨x|⟨i,z⟩,rfl⟩ := D.quotient_map.surjective x
  · exact (congrArg (endpoint p) (hl x)).trans (a.property x)
  · exact (congrArg (endpoint p) (hd i z)).trans (hL i z)

theorem relative : ConnectedLiftSpec.relative.{u} := by
  intro V W p hv hw Z _ A R hp b a' ha
  let : CompactlyGeneratedSpace V := hv.1
  let : CompactlyGeneratedSpace W := hw.1
  let a : Stage p b A := ⟨a',ha⟩
  classical
  have init (U : Set Z) (e : U = A) : ∃ l : Stage p b U,
      ∀ (x : U) (y : A), x.val = y.val → l.val x = a.val y := by
    subst U
    exact ⟨a,fun x y h => congrArg a.val (Subtype.ext h)⟩
  obtain ⟨a₀,ha₀⟩ := init _ R.initial
  let L : ∀ n, Stage p b (R.stage n) :=
    Nat.rec (motive := fun n => Stage p b (R.stage n)) a₀
      (fun n l => (step p R hp b n l).choose)
  have nextL (n) (x : R.stage n) :
      (L (n+1)).val (Set.inclusion (R.layer n).le x) = (L n).val x :=
    (step p R hp b n (L n)).choose_spec x
  have mono : Monotone R.stage := monotone_nat_of_le_succ fun n => (R.layer n).le
  have compat {n m : ℕ} (h : n ≤ m) (x : R.stage n) :
      (L m).val (Set.inclusion (mono h) x) = (L n).val x := by
    induction h with
    | refl => rfl
    | @step m h ih => exact (nextL m (Set.inclusion (mono h) x)).trans ih
  have mem (x : Z) : ∃ n, x ∈ R.stage n := Set.mem_iUnion.mp (by
    rw [R.exhaustive]; exact Set.mem_univ _)
  choose N hN using mem
  let f (x : Z) := (L (N x)).val ⟨x,hN x⟩
  have ef (n) (x : R.stage n) : f x.val = (L n).val x := by
    exact (compat (le_max_left (N x.val) n) ⟨x.val,hN x.val⟩).symm.trans
      (compat (le_max_right (N x.val) n) x)
  have cf : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro S hS
    apply (R.final_topology _).mpr
    intro n
    rw [← Set.preimage_comp,show f ∘ (Subtype.val : R.stage n → Z) = (L n).val from
      funext (ef n)]
    exact hS.preimage (L n).val.continuous
  refine ⟨⟨f,cf⟩,?_,fun x => (L (N x)).property ⟨x,hN x⟩⟩
  · intro x
    let y : R.stage 0 := ⟨x.val,by rw [R.initial]; exact x.property⟩
    exact (ef 0 y).trans (ha₀ y x rfl)

theorem subcomplex : ConnectedLiftSpec.subcomplex.{u} := by
  intro V W p hv hw Z _ _ A hp
  obtain ⟨R,_,hd⟩ := CWTopology.relativeStages A
  apply relative p hv hw Z _ R
  refine hp.imp_right fun ⟨k,hk,h⟩ => ⟨k,hk,?_⟩
  rintro n ⟨i⟩
  obtain ⟨e,_⟩ := hd n
  exact h n (e.symm i).val (e.symm i).property

private theorem liftMap [CompactlyGeneratedSpace V] [CompactlyGeneratedSpace W]
    {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (h : ConnectedLiftSpec.extendsOver p Z A)
    (b : C(Z,W)) (a : C(A,V)) (ha : ∀ x, p (a x) = b x.val) :
    ∃ g : C(Z,V), (∀ x : A, g x.val = a x) ∧ (p.hom.comp g).HomotopicRel b A := by
  obtain ⟨l,hl,hb⟩ := h b ⟨_,(continuous_constantPath p.hom).comp a.continuous⟩ ha
  let g : C(Z,V) := ⟨_,(continuous_pathSource p.hom).comp l.continuous⟩
  refine ⟨g,fun x => congrArg (pathSource p.hom) (hl x),⟨?_⟩⟩
  refine { toFun := fun z => forgetK (forgetK (l z.2)).val.2 z.1
           continuous_toFun := (contRun p.hom).comp
             ((l.continuous.comp continuous_snd).prodMk continuous_fst)
           map_zero_left := fun x => (forgetK (l x)).property
           map_one_left := hb
           prop' := ?_ }
  intro t x hx
  exact (congrArg (fun z : mappingPath p.hom => forgetK (forgetK z).val.2 t)
    (hl ⟨x,hx⟩)).trans (congrArg (fun z : mappingPath p.hom => p (pathSource p.hom z))
      (hl ⟨x,hx⟩)).symm

open P202.Topology.CellularApproximation.Cylinder

private theorem cylinderBound {Z : Type u} [TopologicalSpace Z] [CWStructure Z]
    {d k : ℕ} (lt : d < k) (dim : ∀ n, Nonempty (Cell Z n) → n ≤ d) :
    letI := cylinderCWStructure Z
    ∀ n, Nonempty (Cell (I × Z) n) → n ≤ k := by
  let := cylinderCWStructure Z
  rintro n ⟨e⟩
  change CylinderCell Z n at e
  cases e with
  | horizontal n _ c => exact (dim n ⟨c⟩).trans lt.le
  | prism n c => exact Nat.succ_le_of_lt (lt_of_le_of_lt (dim n ⟨c⟩) lt)

-- Relative cylinder argument, following HWeakLift.reflectRel.
private theorem reflect (hv : IsCGWH V) (hw : IsCGWH W)
    {Z : Type u} [TopologicalSpace Z] [CWStructure Z] (A : Subcomplex Z)
    (hp : HPi.Spec.weakEquivalence p.hom ∨ ∃ k, connectedMap k p ∧
      ∃ d, d < k ∧ ∀ n, Nonempty (Cell Z n) → n ≤ d)
    {f g : C(Z,V)} (agree : Set.EqOn f g A.carrier)
    (H : (p.hom.comp f).HomotopicRel (p.hom.comp g) A.carrier) :
    f.HomotopicRel g A.carrier := by
  let : CompactlyGeneratedSpace V := hv.1
  let : CompactlyGeneratedSpace W := hw.1
  obtain ⟨D⟩ := H
  let := cylinderCWStructure Z
  obtain ⟨B,hB⟩ := cylinderCW_relativeSubcomplex Z A
  have faces (z : B) : z.val.1 = 0 ∨ z.val.1 = 1 ∨ z.val.2 ∈ A.carrier :=
    show z.val ∈ cylinderRelativeSet A from hB ▸ z.property
  obtain ⟨t,ht,ht'⟩ := exists_between (zero_lt_one : (0 : I) < 1)
  let a : C(B,V) :=
    { toFun := fun z => if z.val.1 ≤ t then f z.val.2 else g z.val.2
      continuous_toFun := by
        apply Continuous.if_le (f.continuous.comp continuous_subtype_val.snd)
          (g.continuous.comp continuous_subtype_val.snd) continuous_subtype_val.fst continuous_const
        intro z he
        rcases faces z with h|h|h
        · exact (ht.ne (h.symm.trans he)).elim
        · exact (ht'.ne (he.symm.trans h)).elim
        · exact agree h }
  have a0 (z : B) (hz : z.val.1 = 0) : a z = f z.val.2 :=
    ite_eq_left (hz.trans_le ht.le)
  have a1 (z : B) (hz : z.val.1 = 1) : a z = g z.val.2 :=
    ite_eq_right (not_le.mpr (ht'.trans_eq hz.symm))
  have side (z : B) (hz : z.val.2 ∈ A.carrier) : a z = f z.val.2 := by
    change (if z.val.1 ≤ t then f z.val.2 else g z.val.2) = _
    rw [agree hz, ite_self]
  have lifts (z : B) : p (a z) = D.toHomotopy.toContinuousMap z.val := by
    change p (a z) = D (z.val.1,z.val.2)
    rcases faces z with h|h|h
    · rw [a0 z h,h,D.apply_zero]; rfl
    · rw [a1 z h,h,D.apply_one]; rfl
    · rw [side z h,D.eq_fst _ h]; rfl
  have ext := subcomplex p hv hw _ B (hp.imp_right fun ⟨k,hk,d,lt,dim⟩ =>
    ⟨k,hk,fun n e _ => cylinderBound lt dim n ⟨e⟩⟩)
  obtain ⟨G,hG,_⟩ := liftMap p ext _ a lifts
  have mem {z : I × Z} (hz : z ∈ cylinderRelativeSet A) : z ∈ B.carrier := by
    rwa [hB]
  exact ⟨{ toFun := G
           continuous_toFun := G.continuous
           map_zero_left := fun x =>
             (hG ⟨(0,x),mem (Or.inl rfl)⟩).trans (a0 _ rfl)
           map_one_left := fun x =>
             (hG ⟨(1,x),mem (Or.inr (Or.inl rfl))⟩).trans (a1 _ rfl)
           prop' := fun s x hx =>
             (hG ⟨(s,x),mem (Or.inr (Or.inr hx))⟩).trans (side _ hx) }⟩

open ConnectedLiftSpec (post)

theorem classes : ConnectedLiftSpec.classes.{u} := by
  intro V W p hv hw X C₀
  let : CWStructure X := C₀.val
  let : CompactlyGeneratedSpace V := hv.1
  let : CompactlyGeneratedSpace W := hw.1
  obtain ⟨A,hA⟩ := C2_3.vertexPair X.point (Cellular.point_mem_zero X C₀)
  have mem : X.point ∈ A.carrier := hA.ge (Set.mem_singleton _)
  have surj (hp : HPi.Spec.weakEquivalence p.hom ∨
      ∃ k, connectedMap k p ∧ dimensionLE X C₀ k) : Function.Surjective (post p X) := by
    intro y
    obtain ⟨f,rfl⟩ := Quotient.exists_rep y
    have ext := subcomplex p hv hw X A (hp.imp_right fun ⟨k,hk,h⟩ =>
      ⟨k,hk,fun n e _ => h n ⟨e⟩⟩)
    obtain ⟨g,hg,H⟩ := liftMap p ext f.hom (ContinuousMap.const _ V.point) (by
      intro z
      have e : z.val = X.point := hA.le z.property
      rw [e,f.point_eq]
      exact p.point_eq)
    refine ⟨Quotient.mk _ (⟨g,hg ⟨_,mem⟩⟩ : Maps X V), Quotient.sound ?_⟩
    rw [hA] at H
    exact H
  have inj (hp : HPi.Spec.weakEquivalence p.hom ∨ ∃ k, connectedMap k p ∧
      ∃ d, d < k ∧ dimensionLE X C₀ d) : Function.Injective (post p X) := by
    intro x y
    obtain ⟨f,rfl⟩ := Quotient.exists_rep x
    obtain ⟨g,rfl⟩ := Quotient.exists_rep y
    intro e
    have H : (p.hom.comp f.hom).HomotopicRel (p.hom.comp g.hom) {X.point} :=
      Quotient.exact e
    rw [← hA] at H
    have h := reflect p hv hw A hp (f := f.hom) (g := g.hom) (by
      intro z hz
      have eq : z = X.point := hA.le hz
      rw [eq,f.point_eq,g.point_eq]) H
    rw [hA] at h
    exact Quotient.sound h
  exact ⟨fun k hk => ⟨fun h => surj (.inr ⟨k,hk,h⟩),
    fun d lt h => inj (.inr ⟨k,hk,d,lt,h⟩)⟩,
    fun h => ⟨inj (.inl h),surj (.inl h)⟩⟩

end IndexGeometry.TOP05.ConnectedLift
