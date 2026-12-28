import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCells
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HPrism

noncomputable section
open P202.Cellular P202.Topology P202.Topology.HomotopyExtension Topology
open scoped unitInterval
universe u v w
namespace JointTopology.Homotopy.C1_6
open HCG HCGMaps

theorem relativeDiskLift : Spec.disk.{u,v} := HPrism.relativeDiskLift

lemma cwGenerated (X : Type u) [TopologicalSpace X] [CWStructure X] :
    CompactlyGeneratedSpace X := by
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro Z _ f hf
  apply (continuityTest f).2
  intro n c
  apply continuous_from_uCompactlyGeneratedSpace.{u}
  intro S g
  exact hf S ((characteristic X n c).comp g)

theorem subcomplexCofibration : Spec.cofibration.{u,v} := by
  intro X _ _ A
  obtain ⟨a, _⟩ := CWTopology.induced A
  let := cwGenerated X
  let := cwGenerated A
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · let e : A ≃ₜ Set.range (CWSpec.inclusion X A) :=
      (show IsEmbedding (CWSpec.inclusion X A) from IsEmbedding.subtypeVal).toHomeomorph
    exact ⟨{ toEquiv := e.toEquiv.trans forgetK.symm
             continuous_toFun := liftContinuous (X := ↥(Set.range (CWSpec.inclusion X A))) e.continuous
             continuous_invFun := e.symm.continuous.comp forgetContinuous }, fun _ => rfl⟩
  intro Z _ _ f h h0
  let := generatedProduct A I
  let k : C(A × I,Z) := ⟨_, h.continuous.comp (liftContinuous continuous_id)⟩
  let g : C(A,Z) := ⟨fun a => k (a,1), k.continuous.comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨_, H, he⟩ := cwHomotopyExtension X Z A f g
    { toFun := fun z => k (z.2,z.1)
      continuous_toFun := k.continuous.comp continuous_swap
      map_zero_left := h0
      map_one_left := fun _ => rfl }
  exact ⟨⟨_,H.continuous.comp (continuous_swap.comp forgetContinuous)⟩,
    H.apply_zero,fun a t => he t a⟩

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B]
  {p : C(E,B)} (hp : C1_5.Spec.IsSerreFibration p)

private lemma chartSide (q : HCells.Chart) (hq : HCells.Good q) {n} (x : Disk n) :
    (∃ i, q n x i = 0 ∨ q n x i = 1) ↔ ‖x.val‖ = 1 := by
  rw [HCells.rim, ← hq, not_forall]
  apply exists_congr
  intro i
  generalize q n x i = t
  constructor
  · rintro (rfl|rfl) <;> simp
  · intro h
    by_cases hz : (t : ℝ) = 0
    · exact Or.inl (Subtype.ext hz)
    exact Or.inr (Subtype.ext (le_antisymm t.property.2
      (le_of_not_gt fun ht => h ⟨lt_of_le_of_ne t.property.1 (Ne.symm hz), ht⟩)))

include hp in
private lemma liftBall (n : ℕ) (h : C(Disk n × I,B)) (f : C(Disk n,E))
    (b : C(Sphere n × I,E)) (hb : ∀ z, b (z,0) = f (boundaryInclusion n z))
    (hf : ∀ x, p (f x) = h (x,0))
    (hs : ∀ z t, p (b (z,t)) = h (boundaryInclusion n z,t)) :
    ∃ F : C(Disk n × I,E), (∀ x, F (x,0) = f x) ∧
      (∀ z t, F (boundaryInclusion n z,t) = b (z,t)) ∧ ∀ z, p (F z) = h z := by
  obtain ⟨q,hq,_⟩ := HCells.disks
  obtain ⟨k,k0,ks⟩ := diskHomotopyExtension n f b hb
  let e := (q n).prodCongr (Homeomorph.refl I)
  have face (x : Disk n) (t : I) :
      e (x,t) ∈ HPrism.Spec.faces n ↔ t = 0 ∨ ‖x.val‖ = 1 :=
    or_congr Iff.rfl (chartSide q hq x)
  have ok (z : HPrism.Spec.faces n) :
      p (k (e.symm z.val)) = h (e.symm z.val) := by
    have hz := z.property
    generalize z.val = y at *
    obtain ⟨⟨x,t⟩,rfl⟩ := e.surjective y
    rw [e.symm_apply_apply]
    rcases (face x t).mp hz with rfl|hx
    · rw [k0, hf]
    · let a : Sphere n := ⟨x.val, by simpa [Metric.mem_sphere] using hx⟩
      exact (congrArg p (ks a t)).trans (hs a t)
  obtain ⟨F,hF,hpF⟩ := HPrism.relativeDiskLift p hp n
    (h.comp ⟨_,e.symm.continuous⟩)
    ⟨fun z => k (e.symm z.val), k.continuous.comp (e.symm.continuous.comp continuous_subtype_val)⟩ ok
  have eq (z : Disk n × I) (hz : e z ∈ HPrism.Spec.faces n) : F (e z) = k z :=
    (hF ⟨e z,hz⟩).trans (congrArg k (e.symm_apply_apply z))
  refine ⟨F.comp ⟨_,e.continuous⟩, fun x =>
    (eq (x,0) ((face x 0).2 (.inl rfl))).trans (k0 x), ?_, fun z =>
      (hpF (e z)).trans (congrArg h (e.symm_apply_apply z))⟩
  intro z t
  refine (eq _ ((face (boundaryInclusion n z) t).2 (.inr ?_))).trans (ks z t)
  simp [boundaryInclusion]

variable {X : Type w} [TopologicalSpace X] [CWStructure X]

/-- A pointwise constraint on a map can be imposed cell by cell when
every allowed boundary map admits an allowed extension. -/
lemma constrainedMap {Y : Type u} [TopologicalSpace Y] (P : X → Y → Prop)
    (extend : ∀ n (c : Cell X n) (b : C(Sphere n,Y)),
      (∀ z, P (boundaryMap X n c z) (b z)) →
      ∃ d : C(Disk n,Y), (∀ z, d (boundaryInclusion n z) = b z) ∧
        ∀ x, P (characteristic X n c x) (d x)) :
    ∃ f : C(X,Y), ∀ x, P x (f x) := by
  classical
  let S (n : ℕ) := {f : C(skeletonLT X n,Y) // ∀ x, P x.val (f x)}
  have empty (x : skeletonLT X 0) : False := by
    simpa only [skeletonLT_zero, Set.mem_empty_iff_false] using x.property
  let start : S 0 := ⟨⟨fun x => (empty x).elim,
    continuous_iff_continuousAt.mpr fun x => (empty x).elim⟩, fun x => (empty x).elim⟩
  have step (n : ℕ) (s : S n) :
      ∃ t : S (n+1), ∀ x, t.val (oldSkeletonInclusion X n x) = s.val x := by
    choose d bd good using fun c => extend n c (s.val.comp (attachingMap n c))
      (fun z => s.property (attachingMap n c z))
    obtain ⟨k,⟨ko,kd⟩,_⟩ := attachmentPushout n s.val d bd
    refine ⟨⟨k,?_⟩,ko⟩
    intro x
    obtain ⟨a,rfl⟩ := (CWStructure.attachment_quotient n).surjective x
    rcases a with y|⟨c,z⟩
    · change P y.val (k (oldSkeletonInclusion X n y))
      rw [ko]
      exact s.property y
    · change P (characteristic X n c z) (k (diskToSkeleton X CWStructure.boundary_lands n c z))
      rw [kd]
      exact good c z
  let seq : ∀ n, S n := Nat.rec start (fun n s => (step n s).choose)
  have agree {m n : ℕ} (h : m ≤ n) (x : X) (hx : x ∈ skeletonLT X m) :
      (seq n).val ⟨x,HomotopyExtension.skeletonLT_mono h hx⟩ = (seq m).val ⟨x,hx⟩ := by
    induction n,h using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      exact ((step n (seq n)).choose_spec ⟨x,HomotopyExtension.skeletonLT_mono h hx⟩).trans ih
  choose level mem using (mem_some_skeleton (X := X))
  let f (x : X) := (seq (level x)).val ⟨x,mem x⟩
  refine ⟨⟨f, (continuityTest f).2 ?_⟩,fun x => (seq (level x)).property ⟨x,mem x⟩⟩
  intro n c
  have hd : Continuous (diskToSkeleton X CWStructure.boundary_lands n c) :=
    (characteristic X n c).continuous.subtype_mk _
  apply ((seq (n+1)).val.continuous.comp hd).congr
  intro z
  let x := diskToSkeleton X CWStructure.boundary_lands n c z
  exact (agree (le_max_left (n+1) (level x.val)) x.val x.property).symm.trans
    (agree (le_max_right (n+1) (level x.val)) x.val (mem x.val))

theorem relativeCWLift : Spec.cw.{u,v,w} := by
  intro E B _ _ _ _ p hp X _ _ A h g hg
  let P (x : X) (a : C(I,E)) : Prop :=
    (∀ t, p (a t) = h (x,t)) ∧ ∀ t (hz : (x,t) ∈ Spec.faces A), a t = g ⟨(x,t),hz⟩
  suffices ∃ F : C(X,C(I,E)), ∀ x, P x (F x) by
    obtain ⟨F,hF⟩ := this
    exact ⟨F.uncurry,fun z => (hF z.val.1).2 z.val.2 z.property,
      fun z => (hF z.1).1 z.2⟩
  apply constrainedMap P
  intro n c b hb
  let d := characteristic X n c
  by_cases hc : c ∈ A.cells n
  · let j : C(Disk n × I,↥(Spec.faces A)) :=
      ⟨fun z => ⟨(d z.1,z.2), Or.inr (selected_disk_mem closureOpenCell A c hc z.1)⟩,
        ((d.continuous.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩
    refine ⟨(g.comp j).curry, ?_, fun x => ⟨fun t => hg (j (x,t)), fun _ _ => rfl⟩⟩
    intro z
    ext t
    exact ((hb z).2 t (j (boundaryInclusion n z,t)).property).symm
  · let f : C(Disk n,E) := ⟨fun x => g ⟨(d x,0),Or.inl rfl⟩,
      g.continuous.comp ((d.continuous.prodMk continuous_const).subtype_mk _)⟩
    let k : C(Disk n × I,B) :=
      ⟨fun z => h (d z.1,z.2), h.continuous.comp
        ((d.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    obtain ⟨F,h0,hs,hl⟩ := liftBall hp n k f b.uncurry
      (fun z => (hb z).2 0 (Or.inl rfl))
      (fun x => hg ⟨(d x,0),Or.inl rfl⟩) (fun z => (hb z).1)
    refine ⟨F.curry, fun z => ContinuousMap.ext (hs z), fun x => ⟨fun t => hl (x,t),?_⟩⟩
    intro t ht
    change F (x,t) = _
    rcases ht with ht|ha
    · change t = 0 at ht
      subst t
      exact h0 x
    rcases disk_point_alternative x with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact (hs z t).trans ((hb z).2 t (Or.inr ha))
    · exact (hc (selected_of_openCell_mem A c ⟨z,rfl⟩ ha)).elim

end JointTopology.Homotopy.C1_6
