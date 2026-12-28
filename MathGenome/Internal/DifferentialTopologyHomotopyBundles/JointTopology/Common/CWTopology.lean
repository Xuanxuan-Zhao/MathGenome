import Mathlib.Topology.UrysohnsLemma
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CWTopology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellTopology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension

noncomputable section
open P202.Cellular P202.Topology P202.Topology.HomotopyExtension Set Topology
universe u v
namespace JointTopology.CWTopology
open CWTopologySpec

theorem closed_conditional : CWTopologySpec.closed.{u} := subcomplexClosed
theorem weak_conditional : weak.{u} := subcomplexWeakTopology
theorem compact_conditional : CWTopologySpec.compact.{u} := compactContainedInFiniteSubcomplex
theorem compactMap_conditional : compactMap.{u,v} := compactImageFiniteSupport
theorem finiteClosure_conditional : finiteClosure.{u} := by
  intro X _ _ n c
  rw [closureOpenCell n c]
  exact compactContainedInFiniteSubcomplex _ (isCompact_range (characteristic X n c).continuous)

theorem stages_conditional : stages.{u} := by
  intro X _ _
  exact ⟨negativeSkeleton, skeletonLT_zero, skeletonIndexing, CWStructure.attachment_quotient⟩

variable {X : Type u} [TopologicalSpace X] [CWStructure X]

@[instance_reducible] private def restricted (A : Subcomplex X) : CellStructure A where
  Cell n := A.cells n
  characteristic n c := ⟨fun z => ⟨characteristic X n c.val z,
    selected_disk_mem closureOpenCell A c.val c.property z⟩,
    (characteristic X n c.val).continuous.subtype_mk _⟩

theorem induced_conditional : induced.{u} := by
  classical
  intro X _ _ A
  let _ := restricted A
  have liftCell (x : A) (n : ℕ) (c : A.cells n) :
      x ∈ openCell A n c ↔ x.val ∈ openCell X n c.val :=
    ⟨fun ⟨z,h⟩ => ⟨z, congrArg Subtype.val h⟩, fun ⟨z,h⟩ => ⟨z, Subtype.ext h⟩⟩
  have h : ∃ C : CWStructure A, C.toCellStructure = restricted A := by
    apply weakCWConstructor
    · intro n c
      exact IsEmbedding.of_comp (f := interiorMap A n c) (g := Subtype.val)
        ((characteristic A n c).continuous.comp (continuous_subtype_val.subtype_mk _))
        continuous_subtype_val (CWStructure.interior_embedding n c.val)
    · rintro ⟨n,c⟩ _ ⟨m,d⟩ _ h
      apply Set.disjoint_left.mpr
      intro x hx hy
      have he : (⟨n,c.val⟩ : Σ k, Cell X k) = ⟨m,d.val⟩ :=
        CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) x.val
          ((liftCell x n c).mp hx) ((liftCell x m d).mp hy)
      apply h
      rcases c with ⟨c,hc⟩
      rcases d with ⟨d,hd⟩
      cases he
      rfl
    · apply eq_univ_of_forall
      intro x
      obtain ⟨n,h⟩ := mem_iUnion.mp x.property
      obtain ⟨c,hc⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨c,(liftCell x n c).mpr hc⟩⟩
    · intro n c z _
      let x := boundaryMap A n c z
      have hx : x.val ∈ skeletonLT X n := CWStructure.boundary_lands n c.val (mem_univ z)
      obtain ⟨m,hm,d,hd⟩ := by simpa only [skeletonLT, mem_iUnion] using hx
      let e : A.cells m := ⟨d,selected_of_openCell_mem A d hd x.property⟩
      exact mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hm,mem_iUnion.mpr ⟨e,(liftCell x m e).mpr hd⟩⟩⟩
    · intro n c
      obtain ⟨F,hF⟩ := CWStructure.closure_finite n c.val
      let j : (Σ n, Cell A n) → Σ n, Cell X n := fun p => ⟨p.1,p.2.val⟩
      have hj : Function.Injective j := by
        rintro ⟨i,⟨a,ha⟩⟩ ⟨k,⟨b,hb⟩⟩ h
        change Sigma.mk i a = (⟨k,b⟩ : Σ n, Cell X n) at h
        cases h
        rfl
      refine ⟨F.preimage j hj.injOn, ?_⟩
      rintro _ ⟨z,rfl⟩
      let x := characteristic A n c z
      obtain ⟨⟨m,d⟩,hd,hm⟩ := mem_iUnion₂.mp (hF ⟨z,rfl⟩)
      let e : A.cells m := ⟨d,selected_of_openCell_mem A d hm x.property⟩
      exact mem_iUnion₂.mpr ⟨⟨m,e⟩, Finset.mem_preimage.mpr hd,(liftCell x m e).mpr hm⟩
    · intro B
      refine ⟨fun h n c => h.preimage (characteristic A n c).continuous, fun h => ?_⟩
      have k := (subcomplexWeakTopology A (Subtype.val '' B) (by rintro _ ⟨x,_,rfl⟩; exact x.2)).mpr
      rw [Set.preimage_image_eq _ Subtype.val_injective] at k
      apply k
      intro n c hc
      let d : A.cells n := ⟨c,hc⟩
      change IsClosed ((Subtype.val ∘ characteristic A n d) ⁻¹' (Subtype.val '' B))
      rw [Set.preimage_comp, Set.preimage_image_eq _ Subtype.val_injective]
      exact h n d
  obtain ⟨C,he⟩ := h
  let e : ∀ n, A.cells n ≃ @Cell A _ C.toCellStructure n :=
    fun n => Equiv.cast (congrArg (fun S => @Cell A _ S n) he.symm)
  refine ⟨C,e,?_⟩
  intro n c z
  change (@characteristic A _ C.toCellStructure n
    (Equiv.cast (congrArg (fun S => @Cell A _ S n) he.symm) c) z).val = _
  generalize C.toCellStructure = T at he ⊢
  subst T
  rfl

private abbrev stage (A : Subcomplex X) (n : ℕ) := A.carrier ∪ skeletonLT X n

private def layer (A : Subcomplex X) (n : ℕ) :
    CellAttachment (stage A n) (stage A (n+1)) n := by
  classical
  let J := {c : Cell X n // c ∉ A.cells n}
  have le : stage A n ⊆ stage A (n+1) :=
    union_subset_union_right _ (HomotopyExtension.skeletonLT_mono n.le_succ)
  let d (c : J) : C(Disk n,stage A (n+1)) :=
    ⟨fun z => ⟨characteristic X n c.val z, Or.inr
      (diskToSkeleton X CWStructure.boundary_lands n c.val z).property⟩,
     (characteristic X n c.val).continuous.subtype_mk _⟩
  refine ⟨le,J,fun c => ⟨fun z => ⟨boundaryMap X n c.val z, Or.inr
    (attachingMap n c.val z).property⟩,
    (continuous_subtype_val.comp (attachingMap n c.val).continuous).subtype_mk _⟩,
    d,fun _ _ => rfl,?_,?_,?_⟩
  · rintro ⟨⟨c,hc⟩,x⟩ ⟨⟨b,hb⟩,y⟩ h
    have he : interiorMap X n c x = interiorMap X n b y := congrArg Subtype.val h
    have eq : (⟨n,c⟩ : Σ k, Cell X k) = ⟨n,b⟩ :=
      CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
        ⟨x,he⟩ ⟨y,rfl⟩
    cases eq
    cases (CWStructure.interior_embedding n c).injective he
    rfl
  · rintro c z (ha|hs)
    · exact c.property (selected_of_openCell_mem A c.val ⟨z,rfl⟩ ha)
    · exact disjoint_left.mp (openCellDisjointSkeletonLT n c.val) ⟨z,rfl⟩ hs
  · apply isQuotientMap_iff_isClosed.mpr
    constructor
    · intro x
      by_cases hx : x.val ∈ stage A n
      · exact ⟨Sum.inl ⟨_,hx⟩,Subtype.ext rfl⟩
      have hs := x.property.resolve_left (fun ha => hx (Or.inl ha))
      obtain ⟨m,hm,c,z,hz⟩ := by
        simpa only [skeletonLT,mem_iUnion,openCell,mem_range] using hs
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with h|h
      · exact (hx (Or.inr (mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨h,mem_iUnion.mpr
          ⟨c,⟨z,hz⟩⟩⟩⟩))).elim
      subst m
      have hn : c ∉ A.cells n := fun h => hx (Or.inl
        (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨c,h⟩,⟨z,hz⟩⟩⟩))
      exact ⟨Sum.inr ⟨⟨c,hn⟩,interiorInclusion n z⟩,Subtype.ext hz⟩
    intro B
    constructor
    · intro h
      apply h.preimage
      exact continuous_sum_dom.mpr ⟨continuous_subtype_val.subtype_mk _,
        continuous_sigma (fun c => (d c).continuous)⟩
    intro h
    have hold : IsClosed (Set.inclusion le ⁻¹' B) := h.preimage continuous_inl
    obtain ⟨T,hT,eT⟩ := isClosed_induced_iff.mp hold
    let S : Set X := Subtype.val '' B
    have mem (x : stage A (n+1)) : x.val ∈ S ↔ x ∈ B := by
      change x ∈ Subtype.val ⁻¹' (Subtype.val '' B) ↔ _
      rw [preimage_image_eq _ Subtype.val_injective]
    have old (x : X) (hx : x ∈ stage A n) : x ∈ T ↔ x ∈ S := by
      exact (Set.ext_iff.mp eT ⟨x,hx⟩).trans (mem (Set.inclusion le ⟨x,hx⟩)).symm
    have hs : IsClosed (S ∩ skeletonLT X (n+1)) := by
      apply isClosed_of_skeleton_cellwise CWStructure.disjoint_interiors
        CWStructure.closure_finite CWStructure.weak_topology _ _ inter_subset_right
      intro m hm c
      have hsk (z : Disk m) : characteristic X m c z ∈ skeletonLT X (n+1) :=
        HomotopyExtension.skeletonLT_mono hm
          (diskToSkeleton X CWStructure.boundary_lands m c z).property
      rw [show characteristic X m c ⁻¹' (S ∩ skeletonLT X (n+1)) =
        characteristic X m c ⁻¹' S from Set.ext fun z => and_iff_left (hsk z)]
      by_cases ho : ∀ z, characteristic X m c z ∈ stage A n
      · rw [show characteristic X m c ⁻¹' S = characteristic X m c ⁻¹' T from
          Set.ext fun z => (old _ (ho z)).symm]
        exact hT.preimage (characteristic X m c).continuous
      have eq : m = n := by
        by_contra hne
        exact ho fun z => Or.inr (HomotopyExtension.skeletonLT_mono (by omega : m+1 ≤ n)
          (diskToSkeleton X CWStructure.boundary_lands m c z).property)
      subst m
      let j : J := ⟨c,fun hc => ho fun z => Or.inl (selected_disk_mem closureOpenCell A c hc z)⟩
      rw [show characteristic X n c ⁻¹' S = d j ⁻¹' B from Set.ext fun z => mem (d j z)]
      exact h.preimage (continuous_inr.comp continuous_sigmaMk)
    apply isClosed_induced_iff.mpr
    refine ⟨(T ∩ A.carrier) ∪ (S ∩ skeletonLT X (n+1)),
      (hT.inter (subcomplexClosed A)).union hs,?_⟩
    ext x
    rw [← mem x]
    exact ⟨fun h => h.elim (fun h => (old _ (Or.inl h.2)).mp h.1) And.left,
      fun h => x.property.elim (fun a => Or.inl ⟨(old _ (Or.inl a)).mpr h,a⟩)
        (fun b => Or.inr ⟨h,b⟩)⟩

theorem relativeStages_conditional : relativeStages.{u} := by
  intro X _ _ A
  have initial : stage A 0 = A.carrier := by simp [stage,skeletonLT_zero]
  have ex : ⋃ n, stage A n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,h⟩ := mem_some_skeleton x
    exact mem_iUnion.mpr ⟨n,Or.inr h⟩
  refine ⟨⟨stage A,initial,layer A,ex,?_⟩,fun _ => rfl,fun n => ⟨Equiv.refl _,fun _ _ => rfl⟩⟩
  intro F
  refine ⟨fun h n => h.preimage continuous_subtype_val,fun h => (CWStructure.weak_topology F).mpr ?_⟩
  intro n c
  let g : Disk n → stage A (n+1) := fun z => ⟨_,Or.inr
    (diskToSkeleton X CWStructure.boundary_lands n c z).property⟩
  have hg : Continuous g := (characteristic X n c).continuous.subtype_mk _
  exact (h (n+1)).preimage hg

/-- A positive second coordinate records that the deformation has reached x. -/
private abbrev Whisker (x : X) := {p : X × ℝ // 0 < p.2 → p.1 = x}

private def base (x : X) : C(X,Whisker x) :=
  ⟨fun y => ⟨(y,0),fun h => (lt_irrefl _ h).elim⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

private lemma diskMove {n : ℕ} (c : Cell X n) (z : OpenDisk n) :
    let x := interiorMap X n c z
    ∃ g : C(Disk n,C(Interval,Whisker x)),
      (∀ y, g y 0 = base x (characteristic X n c y)) ∧
      (∀ b t, g (boundaryInclusion n b) t = base x (boundaryMap X n c b)) ∧
      (∀ t, (g (interiorInclusion n z) t).val.1 = x) ∧
      0 < (g (interiorInclusion n z) 1).val.2 := by
  let x := interiorMap X n c z
  let a := interiorInclusion n z
  let B : Set (Disk n) := {y | ‖y.val‖ = 1}
  have hB : IsClosed B := isClosed_eq continuous_subtype_val.norm continuous_const
  have ha : a ∉ B := ne_of_lt (by
    simpa only [Metric.mem_ball,dist_zero_right] using z.property : ‖z.val‖ < 1)
  obtain ⟨f,hf,hfa,hf'⟩ := exists_continuous_zero_one_of_isClosed hB
    (isClosed_singleton (x := a)) (disjoint_singleton_right.mpr ha)
  have fa : f a = 1 := hfa (mem_singleton a)
  let r (p : Disk n × Interval) : ℝ := 2 * p.2.val * f p.1
  let s (p : Disk n × Interval) := min (r p) 1
  have hr : Continuous r := by unfold r; fun_prop
  have hs : Continuous s := hr.min continuous_const
  let y (p : Disk n × Interval) : Disk n :=
    ⟨(1 - s p) • p.1.val + s p • a.val,
      convex_closedBall _ _ p.1.property a.property
        (sub_nonneg.mpr (min_le_right _ _))
        (le_min (mul_nonneg (mul_nonneg (by norm_num) p.2.property.1)
          (hf' p.1).1) zero_le_one) (sub_add_cancel _ _)⟩
  have hy : Continuous y := ((continuous_const.sub hs).smul
    (continuous_subtype_val.comp continuous_fst) |>.add (hs.smul continuous_const)).subtype_mk _
  let G : C(Disk n × Interval,Whisker x) :=
    ⟨fun p => ⟨(characteristic X n c (y p), max 0 (r p - 1)),by
      intro h
      have h1 : 1 < r p := by simpa using h
      have e : y p = a := by
        apply Subtype.ext
        change (1 - s p) • p.1.val + s p • a.val = a.val
        rw [show s p = 1 from min_eq_right h1.le]
        simp
      exact congrArg (characteristic X n c) e⟩,
      by apply Continuous.subtype_mk; exact (((characteristic X n c).continuous.comp hy).prodMk
        (continuous_const.max (hr.sub continuous_const)))⟩
  have h0 (p : Disk n × Interval) (h : r p = 0) :
      G p = base x (characteristic X n c p.1) := by
    have e : y p = p.1 := by
      apply Subtype.ext
      change (1 - s p) • p.1.val + s p • a.val = p.1.val
      simp [s,h]
    apply Subtype.ext
    exact Prod.ext (congrArg (characteristic X n c) e)
      (show max 0 (r p - 1) = 0 by simp [h])
  refine ⟨G.curry,fun y => h0 (y,0) (by simp [r]),?_,?_,?_⟩
  · intro b t
    have hb : f (boundaryInclusion n b) = 0 := hf (show boundaryInclusion n b ∈ B from by
      simpa only [B,mem_ofPred_eq,boundaryInclusion,Metric.mem_sphere,dist_zero_right] using b.property)
    exact h0 (_,t) (by simp [r,hb])
  · intro t
    apply congrArg (characteristic X n c)
    apply Subtype.ext
    change (1 - s (a,t)) • a.val + s (a,t) • a.val = a.val
    rw [← add_smul,sub_add_cancel,one_smul]
  · change 0 < max 0 (r (a,1) - 1)
    norm_num [r,fa]

private lemma skeletonPair (X : Type u) [TopologicalSpace X] [CWStructure X] (n : ℕ) :
    CWSpec.pair X (skeletonLT X n) := by
  have h : (⋃ m, ⋃ c : {c : Cell X m // m < n}, openCell X m c.val) = skeletonLT X n := by
    ext x
    simp only [skeletonLT,mem_iUnion,Subtype.exists]
    exact exists_congr fun m => ⟨fun ⟨c,h,hc⟩ => ⟨h,c,hc⟩,fun ⟨h,c,hc⟩ => ⟨c,h,hc⟩⟩
  refine ⟨⟨fun m => { _c | m < n },?_⟩,h⟩
  intro m c hm
  rw [closureOpenCell m c]
  rintro _ ⟨z,rfl⟩
  apply h.ge
  exact HomotopyExtension.skeletonLT_mono (Nat.succ_le_of_lt hm)
    (diskToSkeleton X CWStructure.boundary_lands m c z).property

private lemma extendPair {Y : Type u} [TopologicalSpace Y] (S : Set X)
    (hp : CWSpec.pair X S) (f : C(X,Y)) (k : C(S,C(Interval,Y)))
    (hk : ∀ a, k a 0 = f a.val) :
    ∃ H : C(X × Interval,Y), (∀ x, H (x,0) = f x) ∧
      ∀ (a : S) t, H (a.val,t) = k a t := by
  obtain ⟨A,rfl⟩ := hp
  exact extendOverAllSkeleta A f k.uncurry closureOpenCell attachmentPushout continuityTest hk

private lemma movePoint (x : X) :
    ∃ H : C(X × Interval, Whisker x), (∀ y, H (y,0) = base x y) ∧
      (∀ t, (H (x,t)).val.1 = x) ∧ 0 < (H (x,1)).val.2 := by
  classical
  have hx : x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c := by rw [CWStructure.cover]; exact mem_univ x
  obtain ⟨n,c,z,rfl⟩ := by simpa only [mem_iUnion,openCell,mem_range] using hx
  let a := interiorMap X n c z
  obtain ⟨g,hg,hb,hz,hp⟩ := diskMove c z
  let fixed : C(X,C(Interval,Whisker a)) :=
    (⟨fun p => base a p.1,(base a).continuous.comp continuous_fst⟩ :
      C(X × Interval,Whisker a)).curry
  let old : C(skeletonLT X n,C(Interval,Whisker a)) :=
    ⟨fun x => fixed x.val,fixed.continuous.comp continuous_subtype_val⟩
  let disks (d : Cell X n) := if d = c then g else fixed.comp (characteristic X n d)
  have bd (d : Cell X n) (b : Sphere n) :
      disks d (boundaryInclusion n b) = old (attachingMap n d b) := by
    by_cases h : d = c
    · subst d
      rw [show disks c = g from ite_eq_left rfl]
      exact ContinuousMap.ext (hb b)
    · rw [show disks d = _ from ite_eq_right h]
      rfl
  obtain ⟨k,hk,_⟩ := attachmentPushout n old disks bd
  have start (y) : k y 0 = base a y.val := by
    obtain ⟨p,rfl⟩ := (CWStructure.attachment_quotient n).surjective y
    rcases p with y|⟨d,w⟩
    · exact congrArg (fun l : C(Interval,Whisker a) => l 0) (hk.1 y)
    change k (diskToSkeleton X CWStructure.boundary_lands n d w) 0 =
      base a (characteristic X n d w)
    rw [hk.2]
    unfold disks
    split
    · subst d
      exact hg w
    · rfl
  obtain ⟨H,H0,HA⟩ := extendPair _ (skeletonPair X (n+1)) (base a) k start
  have eq (t) : H (a,t) = g (interiorInclusion n z) t := by
    refine (HA (diskToSkeleton X CWStructure.boundary_lands n c (interiorInclusion n z)) t).trans ?_
    rw [hk.2,show disks c = g from ite_eq_left rfl]
  refine ⟨H,H0,fun t => ?_,?_⟩
  · rw [show H (_,t) = _ from eq t]
    exact hz t
  · rw [show H (_,1) = _ from eq 1]
    exact hp

/-- Extend the disk motion into the whisker, then project away its height.
The positive heights at time one detect an open set collapsed to x. -/
private lemma shrink (x : X) (U : Set X) (hu : U ∈ 𝓝 x) :
    ∃ (V : Set X) (F : C(X × Interval,X)), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      (∀ y, F (y,0) = y) ∧ (∀ t, F (x,t) = x) ∧
      (∀ y ∈ V, F (y,1) = x) ∧ ∀ y ∈ V, ∀ t, F (y,t) ∈ U := by
  obtain ⟨W,hWU,hw,hx⟩ := mem_nhds_iff.mp hu
  obtain ⟨H,h0,hfix,hpos⟩ := movePoint x
  let F : C(X × Interval,X) :=
    ⟨fun p => (H p).val.1,(continuous_subtype_val.comp H.continuous).fst⟩
  have start (y) : F (y,0) = y := congrArg (fun z : Whisker x => z.val.1) (h0 y)
  let V := {y : X | 0 < (H (y,1)).val.2} ∩
    F.curry ⁻¹' {f : C(Interval,X) | MapsTo f univ W}
  have hv : IsOpen V := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const (continuous_subtype_val.comp
        (H.continuous.comp (continuous_id.prodMk continuous_const))).snd
    · exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hw).preimage F.curry.continuous
  have stays (y) (hy : y ∈ V) (t) : F (y,t) ∈ U := hWU (hy.2 (mem_univ t))
  refine ⟨V,F,hv,⟨hpos,?_⟩,?_,start,hfix,fun y hy => (H (y,1)).property hy.1,stays⟩
  · intro t _
    change F (x,t) ∈ W
    exact (show F (x,t) = x from hfix t).symm ▸ hx
  · intro y hy
    simpa only [start] using stays y hy 0

theorem localContractibility_conditional : localContractibility.{u} := by
  intro X _ _ x U hU
  obtain ⟨V,F,hv,hx,hvu,h0,_,h1,hs⟩ := shrink x U hU
  refine ⟨V,hvu,hv.mem_nhds hx,⟨x,hvu hx⟩,⟨?_⟩⟩
  exact {
    toFun := fun p => ⟨F (p.2.val,p.1),hs _ p.2.property p.1⟩
    continuous_toFun := (F.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).subtype_mk _
    map_zero_left := fun y => Subtype.ext (h0 y.val)
    map_one_left := fun y => Subtype.ext (h1 _ y.property) }

theorem localPaths_conditional : localPaths.{u} := by
  intro X _ _
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro x U hu hx
  obtain ⟨V,F,hv,hx',_,h0,_,h1,hs⟩ := shrink x U (hu.mem_nhds hx)
  apply Filter.mem_of_superset (hv.mem_nhds hx')
  intro y hy
  apply JoinedIn.symm
  exact ⟨⟨⟨fun t => F (y,t),F.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    h0 y,h1 y hy⟩,hs y hy⟩

theorem semilocal_conditional : semilocal.{u} := by
  intro X _ _ x
  obtain ⟨V,F,hv,hx,_,h0,hfix,h1,_⟩ := shrink x univ Filter.univ_mem
  refine ⟨V,hv,hx,?_⟩
  intro a ha
  have h : a.Homotopic (Path.refl x) := by
    refine ⟨{
      toFun := fun p => F (a p.2,p.1)
      continuous_toFun := F.continuous.comp
        ((a.continuous.comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun t => h0 (a t)
      map_one_left := fun t => h1 _ (ha t)
      prop' := ?_ }⟩
    intro t s hs
    change F (a s,t) = a s
    rcases hs with rfl|hs
    · rw [a.source,hfix]
    · rw [mem_singleton_iff.mp hs,a.target,hfix]
  exact congrArg P202Specs.Topology.ofClass (Path.Homotopic.Quotient.eq.mpr h)

end JointTopology.CWTopology

universe v8_closure_cf8e732ad2c76dd3_u0 v8_closure_cf8e732ad2c76dd3_u1
theorem _root_.«JointTopology».«CWTopology».«closed» : _root_.«JointTopology».«CWTopologySpec».«closed».{v8_closure_cf8e732ad2c76dd3_u0} :=
  @_root_.«JointTopology».«CWTopology».«closed_conditional».{v8_closure_cf8e732ad2c76dd3_u0}
theorem _root_.«JointTopology».«CWTopology».«compact» : _root_.«JointTopology».«CWTopologySpec».«compact».{v8_closure_cf8e732ad2c76dd3_u0} :=
  @_root_.«JointTopology».«CWTopology».«compact_conditional».{v8_closure_cf8e732ad2c76dd3_u0}
theorem _root_.«JointTopology».«CWTopology».«compactMap» : _root_.«JointTopology».«CWTopologySpec».«compactMap».{v8_closure_cf8e732ad2c76dd3_u0, v8_closure_cf8e732ad2c76dd3_u1} :=
  @_root_.«JointTopology».«CWTopology».«compactMap_conditional».{v8_closure_cf8e732ad2c76dd3_u0, v8_closure_cf8e732ad2c76dd3_u1}
theorem _root_.«JointTopology».«CWTopology».«finiteClosure» : _root_.«JointTopology».«CWTopologySpec».«finiteClosure».{v8_closure_cf8e732ad2c76dd3_u0} :=
  @_root_.«JointTopology».«CWTopology».«finiteClosure_conditional».{v8_closure_cf8e732ad2c76dd3_u0}
theorem _root_.«JointTopology».«CWTopology».«induced» : _root_.«JointTopology».«CWTopologySpec».«induced».{v8_closure_cf8e732ad2c76dd3_u0} :=
  @_root_.«JointTopology».«CWTopology».«induced_conditional».{v8_closure_cf8e732ad2c76dd3_u0}
theorem _root_.«JointTopology».«CWTopology».«localContractibility» : _root_.«JointTopology».«CWTopologySpec».«localContractibility».{v8_closure_cf8e732ad2c76dd3_u0} :=
  @_root_.«JointTopology».«CWTopology».«localContractibility_conditional».{v8_closure_cf8e732ad2c76dd3_u0}
theorem _root_.«JointTopology».«CWTopology».«localPaths» : _root_.«JointTopology».«CWTopologySpec».«localPaths».{v8_closure_cf8e732ad2c76dd3_u0} :=
  @_root_.«JointTopology».«CWTopology».«localPaths_conditional».{v8_closure_cf8e732ad2c76dd3_u0}
theorem _root_.«JointTopology».«CWTopology».«relativeStages» : _root_.«JointTopology».«CWTopologySpec».«relativeStages».{v8_closure_cf8e732ad2c76dd3_u0} :=
  @_root_.«JointTopology».«CWTopology».«relativeStages_conditional».{v8_closure_cf8e732ad2c76dd3_u0}
theorem _root_.«JointTopology».«CWTopology».«semilocal» : _root_.«JointTopology».«CWTopologySpec».«semilocal».{v8_closure_cf8e732ad2c76dd3_u0} :=
  @_root_.«JointTopology».«CWTopology».«semilocal_conditional».{v8_closure_cf8e732ad2c76dd3_u0}
theorem _root_.«JointTopology».«CWTopology».«stages» : _root_.«JointTopology».«CWTopologySpec».«stages».{v8_closure_cf8e732ad2c76dd3_u0} :=
  @_root_.«JointTopology».«CWTopology».«stages_conditional».{v8_closure_cf8e732ad2c76dd3_u0}
theorem _root_.«JointTopology».«CWTopology».«weak» : _root_.«JointTopology».«CWTopologySpec».«weak».{v8_closure_cf8e732ad2c76dd3_u0} :=
  @_root_.«JointTopology».«CWTopology».«weak_conditional».{v8_closure_cf8e732ad2c76dd3_u0}
