import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HMoore
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWGlue
import Mathlib.GroupTheory.QuotientGroup.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
open P202.Cellular P202Specs.Topology P202.Topology Set Topology Function
open P202.Attachments KTheoryFoundations.Topology.DiskFamily
open scoped unitInterval
namespace JointTopology.Homotopy.HMoore
open HRel.Spec C1_2.Spec HMarkedDisk.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private attachment_cases interior_eq
  interior_neq_base boundary_chart
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PlusCellModel

open private incBij low from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_8
open private vertices from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2

section
variable {X B : Type u} [TopologicalSpace X] {m : ℕ} (a : B → C(Sphere m,X))
local notation "dim" => (fun _ : B => m)
local notation "i₀" => (P202.Attachments.inclusion dim a)
local notation "Y₀" => (Attached dim a)

/-- The adjunction quotient as a single relative CW layer. -/
def disks : CellAttachment (range i₀) univ m where
  le := subset_univ _
  Index := B
  attach b := ⟨fun z => ⟨i₀ (a b z),mem_range_self _⟩,
    ((i₀).continuous.comp (a b).continuous).subtype_mk _⟩
  disk b := ⟨fun z => ⟨cellMap dim a b z,trivial⟩,(cellMap dim a b).continuous.subtype_mk _⟩
  boundary b z := Subtype.ext (boundary_chart a b z)
  interior_distinct := by
    rintro ⟨b,z⟩ ⟨c,w⟩ h
    obtain ⟨rfl,rfl⟩ := interior_eq a (j := b) (k := c) (z := z) (w := w)
      (congrArg Subtype.val h)
    rfl
  interior_new := by
    rintro b z ⟨x,h⟩
    exact interior_neq_base a b z x h.symm
  quotient_map := by
    apply isQuotientMap_iff_isClosed.mpr
    constructor
    · intro y
      rcases attachment_cases a y.val with ⟨x,h⟩|⟨b,z,h⟩
      · exact ⟨.inl ⟨_,mem_range_self x⟩,Subtype.ext h⟩
      · exact ⟨.inr ⟨b,interiorInclusion m z⟩,Subtype.ext h⟩
    intro S
    constructor
    · intro h
      exact h.preimage (continuous_sum_dom.mpr ⟨continuous_subtype_val.subtype_mk _,
        continuous_sigma fun b => (cellMap dim a b).continuous.subtype_mk _⟩)
    intro h
    let F : Set Y₀ := (fun y => (⟨y,trivial⟩ : (univ : Set Y₀))) ⁻¹' S
    have hc : IsClosed F := by
      apply (KTheoryFoundations.Topology.DiskFamily.isClosed_iff dim a F).mpr
      exact ⟨h.preimage (continuous_inl.comp ((i₀).continuous.subtype_mk (fun x => mem_range_self x))),
        fun b => h.preimage (continuous_inr.comp (continuous_sigmaMk (i := b)))⟩
    exact hc.preimage continuous_subtype_val
end

variable {X Y B : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- On the top face use the given cube, and collapse the remaining faces. -/
lemma attaching {n : ℕ} {x : X} (q : CubeMap n x) {d : Chart n} (hd : good d) :
    ∃ a : C(Sphere (n+1),X),
      (∀ p (h : p ∈ J n), a ⟨(d p).val,(hd p).mpr (.inl h)⟩ = x) ∧
      ∀ z, a ⟨(d (z,1)).val,(hd _).mpr (.inr rfl)⟩ = q.val z := by
  classical
  let f : Box n → X := fun p => if p.2 = 1 then q.val p.1 else x
  have hj : EqOn f (fun _ => x) (J n) := by
    intro p hp
    dsimp [f]
    split
    · rename_i h
      exact GenLoop.boundary q _ (hp.resolve_right (fun t => zero_ne_one (t.symm.trans h)))
    · rfl
  have hc : IsClosed (CubeBoundary n) := by
    rw [show CubeBoundary n = ⋃ i : Fin n, {p : UnitCube n | p i = 0 ∨ p i = 1} by
      ext; simp [CubeBoundary,Cube.boundary]]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  have cf : ContinuousOn f (J n ∪ T n) := by
    apply (continuousOn_union_iff_of_isClosed
      ((hc.preimage continuous_fst).union (isClosed_eq continuous_snd continuous_const))
      (isClosed_eq continuous_snd continuous_const)).mpr
    refine ⟨continuousOn_const.congr hj,(q.val.continuous.comp continuous_fst).continuousOn.congr ?_⟩
    exact fun p hp => ite_eq_left hp
  let g : ↥(Sphere (n+1)) → Box n := fun z => d.symm (boundaryInclusion _ z)
  have cg : Continuous g := d.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have mg : MapsTo g univ (J n ∪ T n) := by
    intro z _
    apply (hd _).mp
    dsimp [g]
    rw [d.apply_symm_apply]
    exact z.property
  refine ⟨⟨f ∘ g,continuousOn_univ.mp (cf.comp cg.continuousOn mg)⟩,?_,?_⟩
  · intro p hp
    change f (d.symm (d p)) = x
    rw [d.symm_apply_apply]
    exact hj hp
  · intro z
    change f (d.symm (d (z,1))) = _
    rw [d.symm_apply_apply]
    exact ite_eq_left rfl

lemma extendCells [CWStructure X] {m : ℕ} (a : B → C(Sphere m,X))
    (small : ∀ j, m ≤ j → IsEmpty (Cell X j)) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y)
      (U : Set Y) (e : X ≃ₜ U) (L : CellAttachment U univ m) (t : B ≃ L.Index),
      (∀ b z, L.attach (t b) z = e (a b z)) ∧
      (∀ j, j ≠ m → IsEmpty (Cell X j) → IsEmpty (Cell Y j)) ∧
      (∀ j : ℕ, j < m → skeleton Y j = (fun x => (e x).val) '' skeleton X j) ∧
      CWSpec.lowerBound Y U m := by
  have allX : skeletonLT X m = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨j,c,hc⟩ := mem_iUnion₂.mp (show x ∈ ⋃ j, ⋃ c : Cell X j, openCell X j c by
      rw [CWStructure.cover]; trivial)
    exact mem_iUnion₂.mpr ⟨j,lt_of_not_ge (fun h => (small _ h).false c),mem_iUnion.mpr ⟨c,hc⟩⟩
  obtain ⟨W,hW⟩ := HCWGlue.attach (TopCat.of X) B m a (by rw [allX]; exact fun _ => subset_univ _)
  let i := P202.Attachments.inclusion (fun _ : B => m) a
  let Y := Attached (fun _ : B => m) a
  let _ := W.cw
  have old (j : ℕ) (hj : j ≠ m) (c : Cell Y j) : ∃ d, W.labels j c = .inl d := by
    cases h : W.labels j c with
    | inl d => exact ⟨d,rfl⟩
    | inr b => exact (hj b.property.symm).elim
  refine ⟨Y,_,W.cw,range i,W.oldEmbedding.isEmbedding.toHomeomorph,disks a,Equiv.refl B,
    fun _ _ => rfl,fun j hj h => ⟨fun c => h.false (old j hj c).choose⟩,?_,?_⟩
  · intro j hj
    apply low i hW (d := m) _ hj
    intro y hy
    obtain ⟨l,hl,h⟩ := mem_iUnion₂.mp hy
    obtain ⟨c,z,rfl⟩ := mem_iUnion.mp h
    obtain ⟨d,hd⟩ := old l hl.ne c
    exact ⟨interiorMap X l d z,(DFunLike.congr_fun (W.old_chart l c d hd) _).symm⟩
  · change CWSpec.lowerBound Y (range i) m
    rw [show range i = W.old.carrier from W.old_carrier.symm]
    obtain ⟨R,_,hR⟩ := CWTopology.relativeStages W.old
    refine ⟨R,fun j hj => ?_⟩
    obtain ⟨t,_⟩ := hR j
    exact ⟨fun b => (t.symm b).property ((W.old_label j _).mpr (old j hj.ne _))⟩

lemma evalSurj {A : Type u} [AddCommGroup A] {ι : Type u} (t : A ≃ ι) :
    ∃ f : (ι →₀ ℤ) →+ A, Surjective f := by
  refine ⟨Finsupp.liftAddHom (fun i => zmultiplesHom A (t.symm i)),fun a =>
    ⟨Finsupp.single (t a) 1,?_⟩⟩
  rw [Finsupp.liftAddHom_apply_single,zmultiplesHom_apply,one_zsmul,t.symm_apply_apply]

lemma onBasis {A ι : Type u} [AddCommGroup A] (f : (ι →₀ ℤ) →+ A)
    (h : ∀ i, f (Finsupp.single i 1) = 0) : f = 0 := by
  apply Finsupp.addHom_ext'
  intro i
  apply (zmultiplesHom A).symm.injective
  exact h i

lemma sameQuotient {A P Q : Type u} [AddCommGroup A] [AddCommGroup P] [AddCommGroup Q]
    (f : P →+ A) (g : P →+ Q) (hf : Surjective f) (hg : Surjective g)
    (he : ∀ a, g a = 0 ↔ f a = 0) : Nonempty (Q ≃+ A) := by
  have h : g.ker = f.ker := SetLike.ext fun a => he a
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq h).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hf))⟩

lemma pointSkeleton [CWStructure X] [Subsingleton X] (x : X) (h : skeleton X 0 = univ)
    (j : ℕ) : skeleton X j = {x} := by
  apply Subset.antisymm (fun y _ => Subsingleton.elim y x)
  apply singleton_subset_iff.mpr
  obtain ⟨m,hm,hc⟩ := mem_iUnion₂.mp (show x ∈ skeleton X 0 by rw [h]; trivial)
  exact mem_iUnion₂.mpr ⟨m,by omega,hc⟩

lemma vertex [CWStructure X] (x : X) (h : skeleton X 0 = {x}) :
    ∃ v : Cell X 0, (∀ w : Cell X 0, w = v) ∧ openCell X 0 v = {x} := by
  have singleCell (w : Cell X 0) : openCell X 0 w = {x} := by
    have sub : openCell X 0 w ⊆ {x} := by
      rw [← h]
      exact fun _ hw => mem_iUnion₂.mpr ⟨0,by simp,mem_iUnion.mpr ⟨w,hw⟩⟩
    let z : OpenDisk 0 := ⟨0,by simp⟩
    exact Subset.antisymm sub (singleton_subset_iff.mpr ⟨z,sub (mem_range_self z)⟩)
  obtain ⟨m,hm,hc⟩ := mem_iUnion₂.mp (show x ∈ skeleton X 0 by rw [h]; rfl)
  obtain rfl : m = 0 := by omega
  obtain ⟨v,hv⟩ := mem_iUnion.mp hc
  refine ⟨v,fun w => ?_,singleCell v⟩
  have hw : x ∈ openCell X 0 w := by rw [singleCell]; rfl
  have eq : (⟨0,w⟩ : Σ j, Cell X j) = ⟨0,v⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x hw hv
  cases eq
  rfl

lemma quotientByRelations {A P Q R ι : Type u} [AddCommGroup A] [AddCommGroup P]
    [AddCommGroup Q] [AddGroup R] (f : P →+ A) (hf : Surjective f)
    (g : P →+ Q) (hg : Surjective g) (r : R →+ P)
    (hex : ∀ a, a ∈ range r ↔ g a = 0)
    (E : R ≃+ (ι →₀ ℤ)) (t : f.ker ≃ ι)
    (hr : ∀ b : f.ker, ∃ v, E v = Finsupp.single (t b) 1 ∧ r v = b.val) :
    Nonempty (Q ≃+ A) := by
  apply sameQuotient f g hf hg
  have h0 : (f.comp r).comp E.symm.toAddMonoidHom = 0 := by
    apply onBasis
    intro i
    obtain ⟨b,rfl⟩ := t.surjective i
    obtain ⟨v,hv,he⟩ := hr b
    change f (r (E.symm _)) = 0
    rw [← hv,E.symm_apply_apply,he]
    exact b.property
  intro a
  rw [← hex]
  constructor
  · rintro ⟨v,rfl⟩
    have h := DFunLike.congr_fun h0 (E v)
    change f (r (E.symm (E v))) = 0 at h
    rwa [E.symm_apply_apply] at h
  · intro ha
    obtain ⟨v,_,hv⟩ := hr ⟨a,ha⟩
    exact ⟨v,hv⟩

/-- The relative boundary of this characteristic disk is the chosen cube class. -/
lemma representsCube {n : ℕ} {U : Set Y} (L : CellAttachment U univ (n+2))
    {x : X} (e : X ≃ₜ U) (q : CubeMap (n+1) x) {d : Chart (n+1)} (hd : good d)
    (i : L.Index)
    (hj : ∀ p (h : p ∈ J (n+1)), L.attach i ⟨(d p).val,(hd p).mpr (.inl h)⟩ = e x)
    (ht : ∀ z, L.attach i ⟨(d (z,1)).val,(hd _).mpr (.inr rfl)⟩ = e (q.val z)) :
    ∃ b, HHureLayer.Spec.represents L (e x) d i b ∧
      boundary n b = higherInduced n (⟨e,rfl⟩ : PointedMap X U x (e x)) (cubeClass q) := by
  let f := HHureLayer.Spec.characteristic L i
  have hb (p : Box (n+1)) (hp : p ∈ J (n+1) ∨ p ∈ T (n+1)) :
      f (d p) = (L.attach i ⟨(d p).val,(hd p).mpr hp⟩).val :=
    congrArg Subtype.val (L.boundary i ⟨(d p).val,(hd p).mpr hp⟩)
  let a : relativeCube (n+1) U (e x) :=
    ⟨f.comp ⟨d,d.continuous⟩,fun p h => (hb p (.inl h)).trans (congrArg Subtype.val (hj p h)),
      fun {p} h => (hb p (.inr h)).symm ▸ (L.attach i ⟨_,(hd p).mpr (.inr h)⟩).property⟩
  refine ⟨cls a,?_,?_⟩
  · obtain ⟨E,hE,_⟩ := (C1_3.existence.2 Y U (e x) (e x) (Path.refl _) (n+1)).1
    refine ⟨e x,a,Path.refl _,Equiv.refl _,?_,
      ((C1_3.action Y (n+1)).2 U _ _ _ _ _ E E hE hE).1,rfl⟩
    have he : forget d a = f := ContinuousMap.ext fun z => congrArg f (d.apply_symm_apply z)
    change ContinuousMap.HomotopicWith f _ _
    rw [← he]
    exact ContinuousMap.HomotopicWith.refl _ ((HMarkedDisk.comparison _ d hd Y U (e x)).1 a)
  · change cubeClass (topFace a) = cubeClass (cubeMap (⟨e,rfl⟩ : PointedMap X U x (e x)) q)
    apply congrArg cubeClass
    exact Subtype.ext (ContinuousMap.ext fun z => Subtype.ext
      ((hb (z,1) (.inr rfl)).trans (congrArg Subtype.val (ht z))))

abbrev PiA (k : ℕ) (X : Type u) [TopologicalSpace X] (x : X) :=
  Additive (HigherPi (k+2) X x)

lemma freeStage (A : Type u) [AddCommGroup A] (k : ℕ) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CWStructure X) (x : X),
      (∀ j : ℕ, j < k+2 → skeleton X j = {x}) ∧
      (∀ j, j ≠ 0 → j ≠ k+2 → IsEmpty (Cell X j)) ∧
      ∃ f : PiA k X x →+ A, Surjective f := by
  let P := ULift.{u} Unit
  let p : P := ⟨()⟩
  obtain ⟨W,h⟩ := vertices P
  have small (j : ℕ) (hj : j ≠ 0) : IsEmpty (Cell P j) := by
    refine ⟨fun c => hj (HCWCylinder.vertexDim (x := interiorMap P j c ⟨0,by simp⟩)
      (by rw [h]; trivial) (c := c) ⟨_,rfl⟩)⟩
  obtain ⟨X,T,D,U,e,L,t,_,empty,sk,_⟩ := extendCells
    (fun _ : A => (ContinuousMap.const _ p : C(Sphere (k+2),P))) (fun j hj => small j (by omega))
  let x := e p
  refine ⟨X,T,D,x.val,?_,fun j hj hj' => empty j hj' (small j hj),?_⟩
  · intro j hj
    rw [sk j hj,pointSkeleton p h j,image_singleton]
  have : Subsingleton U := e.symm.injective.subsingleton
  obtain ⟨C,hC⟩ := vertices U
  obtain ⟨d,hd⟩ := HMarkedDisk.charts (k+1)
  obtain ⟨G,hG,_⟩ := C1_2.groups X U x k
  let _ := G
  obtain ⟨E,hE,_⟩ := HHureLayer.layer X U x (fun j _ => pointSkeleton x hC j) k L d hd G hG
  obtain ⟨i,hi⟩ := (C1_2.inclusion X U x).2 k G hG
  have bi : Bijective i := by
    rw [C1_2.incUnique hi]
    exact incBij x k
  let b : PiA k X x.val →+ (L.Index →₀ ℤ) :=
    AddMonoidHom.mk' (fun a => E (i a.toMul)) fun a b =>
      (congrArg E (i.map_mul a.toMul b.toMul)).trans (hE _ _)
  obtain ⟨f,hf⟩ := evalSurj t
  exact ⟨f.comp b,hf.comp (E.surjective.comp (bi.2.comp Additive.toMul.surjective))⟩

/-- Attach one disk for each element of the kernel of the free presentation.
The relative layer basis and the pair sequence compute the quotient directly. -/
theorem moore : Spec.moore.{u} := by
  intro A _ k
  obtain ⟨X,T,C,x,sk,empty,f,hf⟩ := freeStage A k
  obtain ⟨d,hd⟩ := HMarkedDisk.charts (k+2)
  choose q hq using fun b : f.ker => cubeClass_surjective b.val.toMul
  choose a hj ht using fun b => attaching (q b) hd
  obtain ⟨Y,T',C',U,e,L,t,ha,empty',sk',lower⟩ := extendCells a
    (fun j h => empty j (by omega) (by omega))
  let y := e x
  have lowY (j : ℕ) (h : j < k+2) : skeleton Y j = {y.val} := by
    rw [sk' j (by omega),sk j h,image_singleton]
  obtain ⟨v,hv,ov⟩ := vertex y.val (lowY 0 (by omega))
  refine ⟨Y,T',C',y.val,v,hv,ov,fun j h₀ h₁ h₂ => empty' j h₂ (empty j h₀ h₁),
    HSphereConn.connectedOfSkeleton y.val (by omega) lowY,?_⟩
  obtain ⟨D,_,he⟩ := HCWCylinder.transfer e
  have lowU (j : ℕ) (h : j < 2) : skeleton U j = {y} := by
    rw [low _ he (d := 2) (fun z _ => e.surjective z) h,sk j (by omega),image_singleton]
    rfl
  obtain ⟨G,hG,_,_,_,_,_,_,_,hb⟩ := C1_2.groups Y U y (k+1)
  let _ := G
  obtain ⟨E,hE,basis⟩ := HHureLayer.layer Y U y lowU (k+1) L d hd G hG
  let R := relativePi (k+2) U y
  let F : Additive R ≃+ (L.Index →₀ ℤ) :=
    { toEquiv := Additive.toMul.trans E
      map_add' := fun a b => hE a.toMul b.toMul }
  let p : PiA k X x ≃+ PiA k U y :=
    AddEquiv.ofBijective (MonoidHom.toAdditive
      (higherInduced (k+1) (⟨e,rfl⟩ : PointedMap X U x y)))
      ((homeomorph_weakHomotopyEquivalence e).2 (k+1) x)
  let j := higherInduced (k+1) (C1_4.Spec.incl y)
  let g : PiA k X x →+ PiA k Y y.val := (MonoidHom.toAdditive j).comp p.toAddMonoidHom
  have hg : Surjective g :=
    ((HAttConn.comparison (by omega) lower).2.2 y (k+1)).1 (by omega) |>.comp p.surjective
  let r : Additive R →+ PiA k U y :=
    AddMonoidHom.mk' (fun a => Additive.ofMul (boundary (k+1) a.toMul))
      (fun a b => congrArg Additive.ofMul (hb a.toMul b.toMul))
  apply quotientByRelations f hf g hg (p.symm.toAddMonoidHom.comp r) _ F t
  · intro b
    obtain ⟨v,hv,ev⟩ := representsCube L e (q b) hd (t b)
      (fun z h => (ha b _).trans (congrArg e (hj b z h)))
      (fun z => (ha b _).trans (congrArg e (ht b z)))
    refine ⟨Additive.ofMul v,(basis _ _).mp hv,?_⟩
    change p.symm (r (Additive.ofMul v)) = b.val
    apply p.symm_apply_eq.mpr
    rw [hq] at ev
    exact congrArg Additive.ofMul ev
  · intro a
    change (∃ v : Additive R, p.symm (r v) = a) ↔ j (p a).toMul = 1
    simp only [AddEquiv.symm_apply_eq]
    exact (C1_4.exactGroups Y U y (k+1)).1 (p a).toMul

end JointTopology.Homotopy.HMoore
