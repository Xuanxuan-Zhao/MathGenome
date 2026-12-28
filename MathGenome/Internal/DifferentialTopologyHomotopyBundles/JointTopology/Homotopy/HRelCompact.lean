import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRelCompact
open P202.Cellular Set Topology
universe u
namespace JointTopology.RelativeCWAttachment
variable {X : Type u} [TopologicalSpace X] {A : Set X} (R : RelativeCWAttachment X A)

private theorem casesDisk {n : ℕ} (z : Disk n) :
    (∃ x, interiorInclusion n x = z) ∨ ∃ x, boundaryInclusion n x = z := by
  rcases lt_or_eq_of_le (Metric.mem_closedBall.mp z.property) with h|h
  · exact .inl ⟨⟨z.val, Metric.mem_ball.mpr h⟩, rfl⟩
  · exact .inr ⟨⟨z.val, Metric.mem_sphere.mpr h⟩, rfl⟩

private theorem stageMono : Monotone R.stage :=
  monotone_nat_of_le_succ fun n => (R.layer n).le

private theorem onBoundary (c : R.Label) (x : Sphere c.1) :
    R.chart c (boundaryInclusion c.1 x) = ((R.layer c.1).attach c.2 x).val :=
  congrArg Subtype.val ((R.layer c.1).boundary c.2 x)

private theorem old (c : R.Label) (x : Sphere c.1) :
    R.chart c (boundaryInclusion c.1 x) ∈ R.stage c.1 := by
  rw [R.onBoundary]
  exact Subtype.property _

private theorem fresh {c : R.Label} {x : X} (h : x ∈ R.cell c) : x ∉ R.stage c.1 := by
  obtain ⟨y,rfl⟩ := h
  exact (R.layer c.1).interior_new c.2 y

private theorem lower {c : R.Label} {x : X} {n : ℕ}
    (h : x ∈ R.cell c) (hx : x ∈ R.stage n) : c.1 < n :=
  lt_of_not_ge fun hn => R.fresh h (R.stageMono hn hx)

private theorem nextStage {c : R.Label} {x : X} (h : x ∈ R.cell c) :
    x ∈ R.stage (c.1+1) := by
  obtain ⟨y,rfl⟩ := h
  exact Subtype.property ((R.layer c.1).disk c.2 (interiorInclusion _ y))

private theorem uniqueCell {c d : R.Label} {x : X} (h : x ∈ R.cell c) (k : x ∈ R.cell d) :
    c = d := by
  have e := Nat.le_antisymm (Nat.le_of_lt_succ (R.lower h (R.nextStage k)))
    (Nat.le_of_lt_succ (R.lower k (R.nextStage h)))
  rcases c with ⟨n,i⟩
  rcases d with ⟨m,j⟩
  change n = m at e
  subst m
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,hb⟩ := k
  have eq : (j,b) = (i,a) := (R.layer n).interior_distinct (Subtype.ext hb)
  exact congrArg (Sigma.mk n) (congrArg Prod.fst eq.symm)

private theorem partMem {S : Set R.Label} {c : R.Label} {x : X} (h : x ∈ R.cell c) :
    x ∈ R.part S ↔ c ∈ S := by
  constructor
  · rintro (hx|hx)
    · rw [← R.initial] at hx
      exact False.elim (Nat.not_lt_zero _ (R.lower h hx))
    obtain ⟨d,hd,k⟩ := mem_iUnion₂.mp hx
    exact R.uniqueCell h k ▸ hd
  · exact fun hc => Or.inr (mem_iUnion₂.mpr ⟨c,hc,h⟩)

private theorem cover (x : X) : x ∈ A ∨ ∃ c, x ∈ R.cell c := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, R.stage n by rw [R.exhaustive]; trivial)
  induction n with
  | zero => exact .inl (R.initial ▸ hn)
  | succ n ih =>
    obtain ⟨a,ha⟩ := (R.layer n).quotient_map.surjective ⟨x,hn⟩
    rcases a with y|⟨i,z⟩
    · apply ih
      exact (show y.val = x from congrArg Subtype.val ha) ▸ y.property
    have e : R.chart ⟨n,i⟩ z = x := congrArg Subtype.val ha
    rw [← e]
    rcases casesDisk z with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact .inr ⟨⟨n,i⟩,w,rfl⟩
    · rw [e]
      apply ih
      rw [← e]
      exact R.old ⟨n,i⟩ w

private theorem closedByStages (F : Set X)
    (ha : IsClosed ((Subtype.val : A → X) ⁻¹' F))
    (hd : ∀ c : R.Label, IsClosed (R.chart c ⁻¹' F) ∨
      IsClosed (range (interiorInclusion c.1) ∩ R.chart c ⁻¹' F)) : IsClosed F := by
  apply (R.final_topology F).mpr
  intro n
  induction n with
  | zero => rw [R.initial]; exact ha
  | succ n ih =>
    apply (R.layer n).quotient_map.isCoinducing.isClosed_preimage.mp
    refine isClosed_sum_iff.mpr ⟨ih, isClosed_sigma_iff.mpr ?_⟩
    intro i
    let c : R.Label := ⟨n,i⟩
    change IsClosed (R.chart c ⁻¹' F)
    rcases hd c with h|h
    · exact h
    have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hc : Continuous (boundaryInclusion n) :=
      continuous_subtype_val.subtype_mk _
    have hb := ((ih.preimage ((R.layer n).attach i).continuous).isCompact.image hc).isClosed
    convert h.union hb using 1
    ext z
    constructor
    · intro hz
      rcases casesDisk z with ⟨w,hw⟩|⟨w,rfl⟩
      · exact .inl ⟨⟨w,hw⟩,hz⟩
      · refine .inr ⟨w,?_,rfl⟩
        change R.chart c (boundaryInclusion n w) ∈ F at hz
        rw [R.onBoundary] at hz
        exact hz
    · rintro (⟨_,hz⟩|⟨w,hw,rfl⟩)
      · exact hz
      change R.chart c (boundaryInclusion n w) ∈ F
      rw [R.onBoundary]
      exact hw

private theorem interiorInj (c : R.Label) {x y : OpenDisk c.1}
    (h : R.chart c (interiorInclusion _ x) = R.chart c (interiorInclusion _ y)) : x = y :=
  congrArg Prod.snd (show (c.2,x) = (c.2,y) from
    (R.layer c.1).interior_distinct (Subtype.ext h))

private theorem finiteHits (K : Set X) (hk : IsCompact K) : (R.hits K).Finite := by
  classical
  have hex : ∀ i : R.hits K, ∃ x, x ∈ K ∧ x ∈ R.cell i.val := fun i => i.property
  choose f hf hf' using hex
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext (R.uniqueCell (hf' i) (e.symm ▸ hf' j : f i ∈ R.cell j.val))
  have cl : ∀ F : Set X, F ⊆ range f → IsClosed F := by
    intro F hF
    apply R.closedByStages
    · have he : (Subtype.val : A → X) ⁻¹' F = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨i,hi⟩ := hF hx
        have ha : f i ∈ R.stage 0 := by rw [R.initial,hi]; exact x.property
        exact Nat.not_lt_zero _ (R.lower (hf' i) ha)
      rw [he]
      exact isClosed_empty
    intro c
    right
    apply Set.Subsingleton.isClosed
    rintro _ ⟨⟨a,rfl⟩,ha⟩ _ ⟨⟨b,rfl⟩,hb⟩
    obtain ⟨i,hi⟩ := hF ha
    obtain ⟨j,hj⟩ := hF hb
    have ei : i.val = c := R.uniqueCell (hf' i) ⟨a,hi.symm⟩
    have ej : j.val = c := R.uniqueCell (hf' j) ⟨b,hj.symm⟩
    have e : i = j := Subtype.ext (ei.trans ej.symm)
    subst j
    exact congrArg (interiorInclusion _) (R.interiorInj c (hi.symm.trans hj))
  have hc := hk.of_isClosed_subset (cl _ Subset.rfl) (range_subset_iff.mpr hf)
  apply finite_coe_iff.mp
  apply (finite_range_iff inj).mp
  apply hc.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  refine ⟨(range f \ {x})ᶜ, (cl _ sdiff_subset).isOpen_compl, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_compl_iff, mem_sdiff, mem_singleton_iff]
  by_cases e : y = x
  · subst y; simp [hx]
  · simp [e]

private theorem covered {S : Set R.Label} {K : Set X} (h : R.hits K ⊆ S) :
    K ⊆ R.part S := by
  intro x hx
  rcases R.cover x with ha|⟨c,hc⟩
  · exact .inl ha
  exact (R.partMem hc).mpr (h (show c ∈ R.hits K from ⟨x,hx,hc⟩))

private theorem enlarge {s t : Set R.Label} (h : s ⊆ t) : R.part s ⊆ R.part t := by
  rintro x (ha|hx)
  · exact .inl ha
  obtain ⟨c,hc,k⟩ := mem_iUnion₂.mp hx
  exact (R.partMem k).mpr (h hc)

private theorem finiteHull (s : Set R.Label) (hs : s.Finite)
    (h : ∀ c ∈ s, ∃ t : Set R.Label, t.Finite ∧ R.stable t ∧ c ∈ t) :
    ∃ t : Set R.Label, t.Finite ∧ R.stable t ∧ s ⊆ t := by
  classical
  choose! t ht hu hv using h
  refine ⟨⋃ c ∈ s, t c, hs.biUnion ht, ?_, fun c hc => mem_iUnion₂.mpr ⟨c,hc,hv c hc⟩⟩
  intro d hd x
  obtain ⟨c,hc,k⟩ := mem_iUnion₂.mp hd
  exact R.enlarge (fun _ hy => mem_iUnion₂.mpr ⟨c,hc,hy⟩) (hu c hc d k x)

private theorem oneHull (c : R.Label) :
    ∃ t : Set R.Label, t.Finite ∧ R.stable t ∧ c ∈ t := by
  induction c using WellFounded.induction (measure (fun d : R.Label => d.1)).wf with
  | h c ih =>
    let b := R.chart c ∘ boundaryInclusion c.1
    have cb : Continuous b :=
      (continuous_subtype_val.comp ((R.layer c.1).disk c.2).continuous).comp
        (continuous_subtype_val.subtype_mk _)
    have : CompactSpace (Sphere c.1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    obtain ⟨t,ht,hu,hv⟩ := R.finiteHull _ (R.finiteHits _ (isCompact_range cb)) (by
      rintro d ⟨_,⟨x,rfl⟩,hd⟩
      exact ih d (R.lower hd (R.old c x)))
    refine ⟨insert c t,ht.insert c,?_,mem_insert _ _⟩
    intro d hd x
    apply R.enlarge (subset_insert c t)
    rcases mem_insert_iff.mp hd with rfl|k
    · exact R.covered hv (mem_range_self x)
    · exact hu d k x

theorem compactContainment_conditional : compactSpec.{u} := by
  intro X _ A R K hk
  have h := R.finiteHits K hk
  obtain ⟨t,ht,hu,hv⟩ := R.finiteHull _ h (fun c _ => R.oneHull c)
  exact ⟨h,t,ht,hu,hv,R.covered hv⟩

private theorem chartIn {S : Set R.Label} (hs : R.stable S) {c : R.Label} (hc : c ∈ S)
    (z : Disk c.1) : R.chart c z ∈ R.part S := by
  rcases casesDisk z with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact (R.partMem (show R.chart c _ ∈ R.cell c from ⟨x,rfl⟩)).mpr hc
  · exact hs c hc x

private theorem closedInSpace {S : Set R.Label} {F : Set X} (hf : F ⊆ R.part S)
    (ha : IsClosed ((Subtype.val : A → X) ⁻¹' F))
    (hd : ∀ c ∈ S, IsClosed (R.chart c ⁻¹' F)) : IsClosed F := by
  apply R.closedByStages F ha
  intro c
  by_cases h : c ∈ S
  · exact .inl (hd c h)
  right
  have he : range (interiorInclusion c.1) ∩ R.chart c ⁻¹' F = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    exact h ((R.partMem (show R.chart c _ ∈ R.cell c from ⟨x,rfl⟩)).mp (hf hx))
  rw [he]
  exact isClosed_empty

theorem closedTest_conditional : topologySpec.{u} := by
  intro X _ A R S hs F hf
  constructor
  · intro h
    constructor
    · let g : A → R.part S := fun a => ⟨a.val,.inl a.property⟩
      have hg : Continuous g := continuous_subtype_val.subtype_mk _
      exact h.preimage hg
    intro c hc
    let g : Disk c.1 → R.part S := fun z => ⟨R.chart c z,R.chartIn hs hc z⟩
    have hg : Continuous g :=
      (continuous_subtype_val.comp ((R.layer c.1).disk c.2).continuous).subtype_mk _
    exact h.preimage hg
  · rintro ⟨ha,hd⟩
    exact (R.closedInSpace hf ha hd).preimage continuous_subtype_val

private theorem closedPart {S : Set R.Label} (hs : R.stable S) : IsClosed (R.part S) := by
  apply R.closedInSpace (S := S) Subset.rfl
  · rw [eq_univ_of_forall (s := (Subtype.val : A → X) ⁻¹' R.part S) (fun x : A => show x.val ∈ R.part S from Or.inl x.property)]
    exact isClosed_univ
  intro c hc
  rw [eq_univ_of_forall (s := R.chart c ⁻¹' R.part S) (R.chartIn hs hc)]
  exact isClosed_univ

private theorem closedCoordinates (c : R.Label) (B : Set (Disk c.1)) (hb : IsClosed B)
    (hi : B ⊆ range (interiorInclusion c.1)) : IsClosed (R.chart c '' B) := by
  have sub : R.chart c '' B ⊆ R.cell c := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,rfl⟩ := hi hz
    exact ⟨x,rfl⟩
  apply R.closedByStages
  · have e : (Subtype.val : A → X) ⁻¹' (R.chart c '' B) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have ha : x.val ∈ R.stage 0 := by rw [R.initial]; exact x.property
      exact Nat.not_lt_zero _ (R.lower (sub hx) ha)
    rw [e]
    exact isClosed_empty
  intro d
  right
  by_cases h : d = c
  · subst d
    suffices range (interiorInclusion c.1) ∩ R.chart c ⁻¹' (R.chart c '' B) = B by
      rw [this]; exact hb
    apply Subset.antisymm
    · rintro _ ⟨⟨x,rfl⟩,z,hz,e⟩
      obtain ⟨y,rfl⟩ := hi hz
      have eq := R.interiorInj c e
      subst y
      exact hz
    · exact fun z hz => ⟨hi hz,z,hz,rfl⟩
  have he : range (interiorInclusion d.1) ∩ R.chart d ⁻¹' (R.chart c '' B) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    exact h (R.uniqueCell ⟨x,rfl⟩ (sub hx))
  rw [he]
  exact isClosed_empty

theorem lastCell_conditional : lastSpec.{u} := by
  intro X _ A R S _ c _ hs
  constructor
  · have he : (Subtype.val : R.part S → X) ⁻¹' R.cell c =
        (Subtype.val : R.part S → X) ⁻¹' (R.part (S \ {c}))ᶜ := by
      ext x
      change x.val ∈ R.cell c ↔ x.val ∉ R.part (S \ {c})
      constructor
      · intro hx h
        exact ((R.partMem hx).mp h).2 rfl
      intro hx
      rcases x.property with ha|h
      · exact False.elim (hx (.inl ha))
      obtain ⟨d,hd,k⟩ := mem_iUnion₂.mp h
      by_cases e : d = c
      · subst d; exact k
      exact False.elim (hx ((R.partMem k).mpr ⟨hd,e⟩))
    rw [he]
    exact (R.closedPart hs).isOpen_compl.preimage continuous_subtype_val
  · intro B hb hi
    exact (R.closedCoordinates c B hb hi).preimage continuous_subtype_val

/-- In reverse dimension order the remaining family stays stable at every deletion. -/
theorem stable_delete_max {S : Set R.Label} (hs : R.stable S) (c : R.Label)
    (hm : ∀ d ∈ S, d.1 ≤ c.1) : R.stable (S \ {c}) := by
  intro d hd x
  rcases hs d hd.1 x with ha|h
  · exact .inl ha
  obtain ⟨e,he,k⟩ := mem_iUnion₂.mp h
  apply (R.partMem k).mpr
  refine ⟨he,?_⟩
  intro eq
  change e = c at eq
  subst e
  exact (Nat.not_lt_of_ge (hm d hd.1)) (R.lower k (R.old d x))

/-- Euclidean closed balls lying inside the open disk give closed subsets even in X. -/
theorem closed_chart_ball (c : R.Label) (p : EuclideanSpace ℝ (Fin c.1)) (r : ℝ)
    (h : Metric.closedBall p r ⊆ OpenDisk c.1) :
    IsClosed (R.chart c '' ((Subtype.val : Disk c.1 → _) ⁻¹' Metric.closedBall p r)) := by
  apply R.closedCoordinates c _ (Metric.isClosed_closedBall.preimage continuous_subtype_val)
  intro z hz
  exact ⟨⟨z.val,h hz⟩,rfl⟩

end JointTopology.RelativeCWAttachment

theorem _root_.«JointTopology».«RelativeCWAttachment».«closedTest» : _root_.«JointTopology».«RelativeCWAttachment».«topologySpec» :=
  @_root_.«JointTopology».«RelativeCWAttachment».«closedTest_conditional»
theorem _root_.«JointTopology».«RelativeCWAttachment».«compactContainment» : _root_.«JointTopology».«RelativeCWAttachment».«compactSpec» :=
  @_root_.«JointTopology».«RelativeCWAttachment».«compactContainment_conditional»
theorem _root_.«JointTopology».«RelativeCWAttachment».«lastCell» : _root_.«JointTopology».«RelativeCWAttachment».«lastSpec» :=
  @_root_.«JointTopology».«RelativeCWAttachment».«lastCell_conditional»

namespace JointTopology.StagedAttachment
variable {X : Type u} [TopologicalSpace X] {A : Set X} (R : StagedAttachment X A)


private theorem uniqueCell {c d : R.Label} {x : X} (h : x ∈ R.cell c) (k : x ∈ R.cell d) :
    c = d := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,hb⟩ := k
  exact R.distinct _ _ a b hb.symm

private theorem outside {c : R.Label} {x : X} (h : x ∈ R.cell c) : x ∉ A := by
  obtain ⟨a,rfl⟩ := h
  exact R.fresh c a

private theorem partMem {S : Set R.Label} {c : R.Label} {x : X} (h : x ∈ R.cell c) :
    x ∈ R.part S ↔ c ∈ S := by
  constructor
  · rintro (hx|hx)
    · exact False.elim (R.outside h hx)
    obtain ⟨d,hd,k⟩ := mem_iUnion₂.mp hx
    exact R.uniqueCell h k ▸ hd
  · exact fun hc => Or.inr (mem_iUnion₂.mpr ⟨c,hc,h⟩)


theorem earlier {d c : R.Label} {x : X} (h : x ∈ R.cell d) (hx : x ∈ R.prior c) :
    R.before d c := by
  rw [R.prior_eq] at hx
  rcases hx with ha|hk
  · exact False.elim (R.outside h ha)
  obtain ⟨e,he,k⟩ := mem_iUnion₂.mp hk
  exact R.uniqueCell h k ▸ he

private theorem closedByStages (F : Set X)
    (ha : IsClosed ((Subtype.val : A → X) ⁻¹' F))
    (hd : ∀ c : R.Label, IsClosed (R.chart c ⁻¹' F) ∨
      IsClosed (range (interiorInclusion (R.dim c)) ∩ R.chart c ⁻¹' F)) : IsClosed F := by
  apply R.weak F ha
  intro c
  induction c using R.wf.induction with
  | h c ih =>
    rcases hd c with h|h
    · exact h
    let b : Sphere (R.dim c) → R.prior c :=
      fun w => ⟨R.chart c (boundaryInclusion _ w), R.boundary c w⟩
    have hc : Continuous (boundaryInclusion (R.dim c)) :=
      continuous_subtype_val.subtype_mk _
    have cb : Continuous b := ((R.chart c).continuous.comp hc).subtype_mk _
    have : CompactSpace (Sphere (R.dim c)) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hb := (((R.prior_weak c F ha ih).preimage cb).isCompact.image hc).isClosed
    convert h.union hb using 1
    ext z
    constructor
    · intro hz
      rcases JointTopology.RelativeCWAttachment.casesDisk z with ⟨w,hw⟩|⟨w,rfl⟩
      · exact .inl ⟨⟨w,hw⟩,hz⟩
      · exact .inr ⟨w,hz,rfl⟩
    · rintro (⟨_,hz⟩|⟨w,hw,rfl⟩)
      · exact hz
      exact hw

private theorem finiteHits (K : Set X) (hk : IsCompact K) : (R.hits K).Finite := by
  classical
  have hex : ∀ i : R.hits K, ∃ x, x ∈ K ∧ x ∈ R.cell i.val := fun i => i.property
  choose f hf hf' using hex
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext (R.uniqueCell (hf' i) (e.symm ▸ hf' j : f i ∈ R.cell j.val))
  have cl : ∀ F : Set X, F ⊆ range f → IsClosed F := by
    intro F hF
    apply R.closedByStages
    · have he : (Subtype.val : A → X) ⁻¹' F = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨i,hi⟩ := hF hx
        exact R.outside (hf' i) (by rw [hi]; exact x.property)
      rw [he]
      exact isClosed_empty
    intro c
    right
    apply Set.Subsingleton.isClosed
    rintro _ ⟨⟨a,rfl⟩,ha⟩ _ ⟨⟨b,rfl⟩,hb⟩
    obtain ⟨i,hi⟩ := hF ha
    obtain ⟨j,hj⟩ := hF hb
    have ei : i.val = c := R.uniqueCell (hf' i) ⟨a,hi.symm⟩
    have ej : j.val = c := R.uniqueCell (hf' j) ⟨b,hj.symm⟩
    have e : i = j := Subtype.ext (ei.trans ej.symm)
    subst j
    exact congrArg (interiorInclusion _) (R.inj c (hi.symm.trans hj))
  have hc := hk.of_isClosed_subset (cl _ Subset.rfl) (range_subset_iff.mpr hf)
  apply finite_coe_iff.mp
  apply (finite_range_iff inj).mp
  apply hc.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  refine ⟨(range f \ {x})ᶜ, (cl _ sdiff_subset).isOpen_compl, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_compl_iff, mem_sdiff, mem_singleton_iff]
  by_cases e : y = x
  · subst y; simp [hx]
  · simp [e]

private theorem covered {S : Set R.Label} {K : Set X} (h : R.hits K ⊆ S) :
    K ⊆ R.part S := by
  intro x hx
  rcases R.cover x with ha|⟨c,hc⟩
  · exact .inl ha
  exact (R.partMem hc).mpr (h (show c ∈ R.hits K from ⟨x,hx,hc⟩))

private theorem enlarge {s t : Set R.Label} (h : s ⊆ t) : R.part s ⊆ R.part t := by
  rintro x (ha|hx)
  · exact .inl ha
  obtain ⟨c,hc,k⟩ := mem_iUnion₂.mp hx
  exact (R.partMem k).mpr (h hc)

private theorem finiteHull (s : Set R.Label) (hs : s.Finite)
    (h : ∀ c ∈ s, ∃ t : Set R.Label, t.Finite ∧ R.stable t ∧ c ∈ t) :
    ∃ t : Set R.Label, t.Finite ∧ R.stable t ∧ s ⊆ t := by
  classical
  choose! t ht hu hv using h
  refine ⟨⋃ c ∈ s, t c, hs.biUnion ht, ?_, fun c hc => mem_iUnion₂.mpr ⟨c,hc,hv c hc⟩⟩
  intro d hd x
  obtain ⟨c,hc,k⟩ := mem_iUnion₂.mp hd
  exact R.enlarge (fun _ hy => mem_iUnion₂.mpr ⟨c,hc,hy⟩) (hu c hc d k x)

private theorem oneHull (c : R.Label) :
    ∃ t : Set R.Label, t.Finite ∧ R.stable t ∧ c ∈ t := by
  induction c using WellFounded.induction R.wf with
  | h c ih =>
    let b := R.chart c ∘ boundaryInclusion (R.dim c)
    have cb : Continuous b :=
      (R.chart c).continuous.comp (continuous_subtype_val.subtype_mk _)
    have : CompactSpace (Sphere (R.dim c)) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    obtain ⟨t,ht,hu,hv⟩ := R.finiteHull _ (R.finiteHits _ (isCompact_range cb)) (by
      rintro d ⟨_,⟨x,rfl⟩,hd⟩
      exact ih d (R.earlier hd (R.boundary c x)))
    refine ⟨insert c t,ht.insert c,?_,mem_insert _ _⟩
    intro d hd x
    apply R.enlarge (subset_insert c t)
    rcases mem_insert_iff.mp hd with rfl|k
    · exact R.covered hv (mem_range_self x)
    · exact hu d k x

theorem compactContainment : compactSpec.{u} := by
  intro X _ A R K hk
  have h := R.finiteHits K hk
  obtain ⟨t,ht,hu,hv⟩ := R.finiteHull _ h (fun c _ => R.oneHull c)
  exact ⟨h,t,ht,hu,hv,R.covered hv⟩

private theorem chartIn {S : Set R.Label} (hs : R.stable S) {c : R.Label} (hc : c ∈ S)
    (z : Disk (R.dim c)) : R.chart c z ∈ R.part S := by
  rcases JointTopology.RelativeCWAttachment.casesDisk z with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact (R.partMem (show R.chart c _ ∈ R.cell c from ⟨x,rfl⟩)).mpr hc
  · exact hs c hc x

private theorem closedInSpace {S : Set R.Label} {F : Set X} (hf : F ⊆ R.part S)
    (ha : IsClosed ((Subtype.val : A → X) ⁻¹' F))
    (hd : ∀ c ∈ S, IsClosed (R.chart c ⁻¹' F)) : IsClosed F := by
  apply R.closedByStages F ha
  intro c
  by_cases h : c ∈ S
  · exact .inl (hd c h)
  right
  have he : range (interiorInclusion (R.dim c)) ∩ R.chart c ⁻¹' F = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    exact h ((R.partMem (show R.chart c _ ∈ R.cell c from ⟨x,rfl⟩)).mp (hf hx))
  rw [he]
  exact isClosed_empty

theorem closedTest : topologySpec.{u} := by
  intro X _ A R S hs F hf
  constructor
  · intro h
    constructor
    · let g : A → R.part S := fun a => ⟨a.val,.inl a.property⟩
      have hg : Continuous g := continuous_subtype_val.subtype_mk _
      exact h.preimage hg
    intro c hc
    let g : Disk (R.dim c) → R.part S := fun z => ⟨R.chart c z,R.chartIn hs hc z⟩
    have hg : Continuous g :=
      (R.chart c).continuous.subtype_mk _
    exact h.preimage hg
  · rintro ⟨ha,hd⟩
    exact (R.closedInSpace hf ha hd).preimage continuous_subtype_val

private theorem closedPart {S : Set R.Label} (hs : R.stable S) : IsClosed (R.part S) := by
  apply R.closedInSpace (S := S) Subset.rfl
  · rw [eq_univ_of_forall (s := (Subtype.val : A → X) ⁻¹' R.part S) (fun x : A => show x.val ∈ R.part S from Or.inl x.property)]
    exact isClosed_univ
  intro c hc
  rw [eq_univ_of_forall (s := R.chart c ⁻¹' R.part S) (R.chartIn hs hc)]
  exact isClosed_univ

private theorem closedCoordinates (c : R.Label) (B : Set (Disk (R.dim c))) (hb : IsClosed B)
    (hi : B ⊆ range (interiorInclusion (R.dim c))) : IsClosed (R.chart c '' B) := by
  have sub : R.chart c '' B ⊆ R.cell c := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,rfl⟩ := hi hz
    exact ⟨x,rfl⟩
  apply R.closedByStages
  · have e : (Subtype.val : A → X) ⁻¹' (R.chart c '' B) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact R.outside (sub hx) x.property
    rw [e]
    exact isClosed_empty
  intro d
  right
  by_cases h : d = c
  · subst d
    suffices range (interiorInclusion (R.dim c)) ∩ R.chart c ⁻¹' (R.chart c '' B) = B by
      rw [this]; exact hb
    apply Subset.antisymm
    · rintro _ ⟨⟨x,rfl⟩,z,hz,e⟩
      obtain ⟨y,rfl⟩ := hi hz
      have eq := R.inj c e
      subst y
      exact hz
    · exact fun z hz => ⟨hi hz,z,hz,rfl⟩
  have he : range (interiorInclusion (R.dim d)) ∩ R.chart d ⁻¹' (R.chart c '' B) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    exact h (R.uniqueCell ⟨x,rfl⟩ (sub hx))
  rw [he]
  exact isClosed_empty

/-- In reverse attachment order the remaining family stays stable at every deletion. -/
theorem stable_delete_max {S : Set R.Label} (hs : R.stable S) (c : R.Label)
    (hm : ∀ d ∈ S, ¬ R.before c d) : R.stable (S \ {c}) := by
  intro d hd x
  rcases hs d hd.1 x with ha|h
  · exact .inl ha
  obtain ⟨e,he,k⟩ := mem_iUnion₂.mp h
  apply (R.partMem k).mpr
  refine ⟨he,?_⟩
  intro eq
  change e = c at eq
  subst e
  exact hm d hd.1 (R.earlier k (R.boundary d x))

theorem lastCell : lastSpec.{u} := by
  intro X _ A R S hS c _ hm
  have hs := R.stable_delete_max hS c hm
  constructor
  · have he : (Subtype.val : R.part S → X) ⁻¹' R.cell c =
        (Subtype.val : R.part S → X) ⁻¹' (R.part (S \ {c}))ᶜ := by
      ext x
      change x.val ∈ R.cell c ↔ x.val ∉ R.part (S \ {c})
      constructor
      · intro hx h
        exact ((R.partMem hx).mp h).2 rfl
      intro hx
      rcases x.property with ha|h
      · exact False.elim (hx (.inl ha))
      obtain ⟨d,hd,k⟩ := mem_iUnion₂.mp h
      by_cases e : d = c
      · subst d; exact k
      exact False.elim (hx ((R.partMem k).mpr ⟨hd,e⟩))
    rw [he]
    exact (R.closedPart hs).isOpen_compl.preimage continuous_subtype_val
  · intro B hb hi
    exact (R.closedCoordinates c B hb hi).preimage continuous_subtype_val

/-- Euclidean closed balls lying inside the open disk give closed subsets even in X. -/
theorem closed_chart_ball (c : R.Label) (p : EuclideanSpace ℝ (Fin (R.dim c))) (r : ℝ)
    (h : Metric.closedBall p r ⊆ OpenDisk (R.dim c)) :
    IsClosed (R.chart c '' ((Subtype.val : Disk (R.dim c) → _) ⁻¹' Metric.closedBall p r)) := by
  apply R.closedCoordinates c _ (Metric.isClosed_closedBall.preimage continuous_subtype_val)
  intro z hz
  exact ⟨⟨z.val,h hz⟩,rfl⟩

end JointTopology.StagedAttachment

