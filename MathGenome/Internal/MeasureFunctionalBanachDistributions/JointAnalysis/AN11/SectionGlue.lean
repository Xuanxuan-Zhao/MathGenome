import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SectionGlue
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FrameChange
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open TopologicalSpace Filter Function Set
open scoped ContDiff Distributions Topology Manifold
namespace JointAnalysis.AN11.SectionGlue
open ManifoldTestsSpec FrameChangeSpec FrameChange SectionGlueSpec
universe u

variable {ι : Type} {A : Atlas}

lemma partition (A : Atlas) (O : ι → Set A.M) (ho : ∀ a, IsOpen (O a))
    (hc : ∀ p, ∃ a, p ∈ O a) :
    ∃ w : ι → A.M → ℝ, LocallyFinite (fun a => support (w a)) ∧
      (∀ a, tsupport (w a) ⊆ O a) ∧ (∀ p, ∑ᶠ a, w a p = 1) ∧
      ∀ a i x, x ∈ (A.chart i).target →
        ContDiffAt ℝ ∞ (w a ∘ (A.chart i).symm) x := by
  let : ChartedSpace A.X A.M :=
    ⟨range A.chart, fun p => A.chart (A.cover p).choose,
      fun p => (A.cover p).choose_spec, fun p => mem_range_self _⟩
  let : IsManifold 𝓘(ℝ, A.X) ∞ A.M := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ x hx
    have h := A.smooth i j _ ((A.chart i).map_target hx.1.1) hx.1.2
    rw [(A.chart i).right_inv hx.1.1] at h
    exact h.contDiffWithinAt
  let : LocallyCompactSpace A.M := ChartedSpace.locallyCompactSpace A.X A.M
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,A.X)
    isClosed_univ O ho (fun p _ => mem_iUnion.mpr (hc p))
  refine ⟨fun a => w a, w.locallyFinite, hw, fun p => w.sum_eq_one (mem_univ p), ?_⟩
  intro a i x hx
  have h : A.chart i ∈ atlas A.X A.M := mem_range_self i
  exact contMDiffAt_iff_contDiffAt.mp (((w a).contMDiff _).comp x
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas h) hx))

section Algebra
variable {G : Type} [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
  {H : ι → Type} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  [∀ i, TopologicalSpace (H i)]
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

lemma assemble (L : ∀ i, H i →ₗ[ℂ] G) (P : ∀ i, G →ₗ[ℂ] H i)
    (T : ∀ i, H i →L[ℂ] E) (inj : ∀ i, Injective (L i))
    (agree : ∀ i j x y, L i x = L j y → T i x = T j y)
    (stable : ∀ i j x, ∃ y, L i (P i (L j x)) = L j y)
    (fin : ∀ f, {i | P i f ≠ 0}.Finite)
    (recov : ∀ f (s : Finset ι), (∀ i, i ∉ s → P i f = 0) →
      ∑ i ∈ s, L i (P i f) = f)
    (cont : ∀ S : G →ₗ[ℂ] E, (∀ f, S f = ∑ᶠ i, T i (P i f)) → Continuous S) :
    ∃! S : G →L[ℂ] E, ∀ i x, S (L i x) = T i x := by
  classical
  have hf (f : G) : HasFiniteSupport (fun i => T i (P i f)) :=
    (fin f).subset fun i hi h => hi (by simp [h])
  let S : G →ₗ[ℂ] E := {
    toFun f := ∑ᶠ i, T i (P i f)
    map_add' f g := by simp only [map_add]; exact finsum_add_distrib (hf f) (hf g)
    map_smul' c f := by simp only [map_smul, RingHom.id_apply]; exact (smul_finsum' c (hf f)).symm }
  have hs (f : G) : S f = ∑ i ∈ (fin f).toFinset, T i (P i f) :=
    finsum_eq_sum_of_support_subset _ fun i hi => ((fin f).mem_toFinset).mpr
      (show P i f ≠ 0 from fun h => hi (by simp [h]))
  have hr (f : G) := recov f (fin f).toFinset fun i hi =>
    by_contra fun h => hi (((fin f).mem_toFinset).mpr h)
  refine ⟨⟨S, cont S (fun _ => rfl)⟩, ?_, ?_⟩
  · intro j x
    choose y hy using fun i => stable i j x
    have he : ∑ i ∈ (fin (L j x)).toFinset, y i = x := by
      apply inj j
      rw [map_sum]
      simp_rw [← hy]
      exact hr _
    change S _ = _
    rw [hs]
    exact (Finset.sum_congr rfl fun i _ => agree i j _ _ (hy i)).trans
      ((map_sum (T j) y _).symm.trans (congrArg (T j) he))
  · intro F hF
    apply ContinuousLinearMap.ext
    intro f
    change F f = S f
    calc
      _ = F (∑ i ∈ (fin f).toFinset, L i (P i f)) := congrArg F (hr f).symm
      _ = _ := by rw [map_sum, hs]; simp_rw [hF]
end Algebra

section Cut
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {O : Set X} {U : Opens X}
  {c : X → ℝ} {v : X → V}

lemma makeTest (_ho : IsOpen O) (hu : (U : Set X) ⊆ O)
    (hc : ∀ x ∈ O, ContDiffAt ℝ ∞ c x) (hv : ∀ x ∈ O, ContDiffAt ℝ ∞ v x)
    {K : Set X} (hk : IsCompact K) (hku : K ⊆ U)
    (hz : ∀ x, x ∉ K → c x • v x = 0) :
    ∃ ψ : 𝓓(U,V), ∀ x, ψ x = c x • v x := by
  let f := fun x => c x • v x
  have ht : tsupport f ⊆ K :=
    closure_minimal (fun x hx => by_contra fun h => hx (hz x h)) hk.isClosed
  have hd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ K
    · exact (hc x (hu (hku h))).smul (hv x (hu (hku h)))
    · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds h] with y hy
      exact hz y hy
  exact ⟨⟨f,hd,hk.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hku⟩,fun _ => rfl⟩

lemma cutContinuous {P : Type} [TopologicalSpace P] (ho : IsOpen O) (hu : (U : Set X) ⊆ O)
    (hc : ∀ x ∈ O, ContDiffAt ℝ ∞ c x) {g : P → X → V}
    (hg : ∀ x ∈ O, Joint g x) {u : P → 𝓓(U,V)} (he : ∀ a x, u a x = c x • g a x)
    {K : Set X} (hk : IsCompact K) (hku : K ⊆ U)
    (hz : ∀ a x, x ∉ K → c x • g a x = 0) : Continuous u := by
  let L : Compacts X := ⟨K,hk⟩
  let t : P → 𝓓_{L}(X,V) := fun a => ⟨u a,(u a).contDiff,fun x hx => (he a x).trans (hz a x hx)⟩
  have ht : Continuous t := by
    apply continuous_fixed
    intro x
    by_cases h : x ∈ K
    · have hx := hu (hku h)
      have hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun z => c z • ContinuousLinearMap.id ℝ V) y :=
        (ho.eventually_mem hx).mono fun y hy => (hc y hy).smul contDiffAt_const
      apply ((hg x hx).weighted (F := id) (Eventually.of_forall fun _ => contDiffAt_id) hd).congr
      exact Eventually.of_forall fun y a => he a y
    · apply joint_zero.congr
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds h] with y hy a
      exact (he a y).trans (hz a y hy)
  exact (TestFunction.continuous_ofSupportedIn (K := L) hku).comp ht

lemma testMul (ho : IsOpen O) (hu : (U : Set X) ⊆ O)
    (hc : ∀ x ∈ O, ContDiffAt ℝ ∞ c x) (ψ : 𝓓(U,V)) :
    ∃ φ : 𝓓(U,V), ∀ x, φ x = c x • ψ x :=
  makeTest ho hu hc (v := ψ) (fun _ _ => ψ.contDiff.contDiffAt)
    ψ.hasCompactSupport ψ.tsupport_subset fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
end Cut

section Sum
variable {M : Type} [TopologicalSpace M] {w : ι → M → ℝ}
  {E : Type u} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

lemma contSum {P : Type} [TopologicalSpace P] (hw : LocallyFinite fun a => support (w a))
    {K : Set M} (hk : IsCompact K) (F : ι → P → E) (hf : ∀ i, Continuous (F i))
    (hz : ∀ i p, (∀ x ∈ K, w i x = 0) → F i p = 0) :
    Continuous (fun p => ∑ᶠ i, F i p) := by
  classical
  let t := hw.finite_nonempty_inter_compact hk
  apply (continuous_finsetSum t.toFinset fun i _ => hf i).congr
  intro p
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact t.mem_toFinset.mpr (by_contra fun h => hi (hz i p fun x hx =>
    by_contra fun hn => h ⟨x,hn,hx⟩))

lemma weightedSum {W : Type} [AddCommGroup W] [Module ℝ W]
    (hw : LocallyFinite fun a => support (w a)) (hs : ∀ p, ∑ᶠ a, w a p = 1)
    (s : Finset ι) (p : M) (v : W) (hz : ∀ i, i ∉ s → w i p • v = 0) :
    ∑ i ∈ s, w i p • v = v := by
  have ht : HasFiniteSupport (fun i => w i p) := hw.point_finite p
  rw [← finsum_eq_sum_of_support_subset _ (show support (fun i => w i p • v) ⊆ ↑s from
    fun i hi => by_contra fun h => hi (hz i h)), ← finsum_smul' ht, hs, one_smul]
end Sum

section Bundle
variable {R : Type} [Fintype R] [DecidableEq R] {D : Transitions A R}
  {j : A.I} {U : Opens A.X}

def insertTest (hd : IsBundle D) (hu : (U : Set A.X) ⊆ (A.chart j).target) :
    Local U R →ₗ[ℂ] tests D where
  toFun ψ := ⟨FrameChange.extend D j ψ,
    extend_mem (K := ⟨tsupport ψ,ψ.hasCompactSupport⟩) hd (ψ.tsupport_subset.trans hu)
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) ψ.contDiff⟩
  map_add' f g := by
    apply Subtype.ext
    funext i p
    change FrameChange.extend D j _ i p = FrameChange.extend D j f i p + FrameChange.extend D j g i p
    simp only [FrameChange.extend]
    split <;> simp [Matrix.mulVec_add]
  map_smul' c f := by
    apply Subtype.ext
    funext i p
    change FrameChange.extend D j _ i p = c • FrameChange.extend D j f i p
    simp only [FrameChange.extend]
    split <;> simp [Matrix.mulVec_smul]

lemma represents_iff (hd : IsBundle D) (hu : (U : Set A.X) ⊆ (A.chart j).target)
    (ψ : Local U R) (f : tests D) :
    (∀ p, (p ∈ (A.chart j).source → f.val j p = ψ (A.chart j p)) ∧
      (p ∉ (A.chart j).source → ∀ i, f.val i p = 0)) ↔ f = insertTest hd hu ψ := by
  constructor
  · intro h
    apply Subtype.ext
    funext i p
    change f.val i p = FrameChange.extend D j ψ i p
    unfold FrameChange.extend
    split
    next ht => rw [f.property.2.2.1 j i p ht.2 ht.1, (h p).1 ht.2]
    next ht =>
      by_cases hi : p ∈ (A.chart i).source
      · exact (h p).2 (fun hj => ht ⟨hi,hj⟩) i
      · exact f.property.1 _ _ hi
  · rintro rfl p
    change (p ∈ _ → FrameChange.extend D j ψ j p = _) ∧
      (p ∉ _ → ∀ i, FrameChange.extend D j ψ i p = 0)
    constructor
    · intro h
      simp [FrameChange.extend,h,hd.1 j p h]
    · intro h i
      simp [FrameChange.extend,h]

lemma insert_inj (hd : IsBundle D) (hu : (U : Set A.X) ⊆ (A.chart j).target) :
    Injective (insertTest hd hu) := by
  intro ψ φ h
  apply TestFunction.ext
  intro x
  by_cases hx : x ∈ (A.chart j).target
  · have e := ((represents_iff hd hu ψ _).mpr rfl _).1 ((A.chart j).map_target hx)
    rw [h, ((represents_iff hd hu φ _).mpr rfl _).1 ((A.chart j).map_target hx),
      (A.chart j).right_inv hx] at e
    exact e.symm
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hu (ψ.tsupport_subset h))),
      image_eq_zero_of_notMem_tsupport (fun h => hx (hu (φ.tsupport_subset h)))]

def weight (A : Atlas) (j : A.I) (w : A.M → ℝ) : A.X → ℝ :=
  (A.chart j).target.indicator (w ∘ (A.chart j).symm)

lemma weight_smooth {w : A.M → ℝ}
    (hs : ∀ x ∈ (A.chart j).target, ContDiffAt ℝ ∞ (w ∘ (A.chart j).symm) x) :
    ∀ x ∈ (A.chart j).target, ContDiffAt ℝ ∞ (weight A j w) x := by
  intro x hx
  apply (hs x hx).congr_of_eventuallyEq
  filter_upwards [(A.chart j).open_target.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

omit [DecidableEq R] in
lemma cutSupport {w : A.M → ℝ}
    (hw : tsupport w ⊆ (A.chart j).source ∩ A.chart j ⁻¹' (U : Set A.X))
    (K : Compacts A.M) :
    ∃ C : Set A.X, IsCompact C ∧ C ⊆ U ∧ ∀ (f : step D K) x, x ∉ C →
      weight A j w x • localColumn f.val.val j x = 0 := by
  let C := (K : Set A.M) ∩ tsupport w
  have h : C ⊆ (A.chart j).source := fun _ hp => (hw hp.2).1
  refine ⟨A.chart j '' C, (K.isCompact.inter_right (isClosed_tsupport w)).image_of_continuousOn
    ((A.chart j).continuousOn.mono h), ?_, ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (hw hp.2).2
  intro f x hx
  by_cases ht : x ∈ (A.chart j).target
  · simp only [weight,indicator_of_mem ht,comp_apply,localColumn]
    by_cases hk : (A.chart j).symm x ∈ K
    · rw [image_eq_zero_of_notMem_tsupport (fun ht' =>
        hx ⟨_,⟨hk,ht'⟩,(A.chart j).right_inv ht⟩), zero_smul]
    · rw [f.property _ hk j, smul_zero]
  · simp [weight, ht]

omit [DecidableEq R] in
lemma makeCut {w : A.M → ℝ}
    (hu : (U : Set A.X) ⊆ (A.chart j).target)
    (hw : tsupport w ⊆ (A.chart j).source ∩ A.chart j ⁻¹' (U : Set A.X))
    (hs : ∀ x ∈ (A.chart j).target, ContDiffAt ℝ ∞ (w ∘ (A.chart j).symm) x) :
    ∃ P : tests D →ₗ[ℂ] Local U R,
      (∀ f x, P f x = weight A j w x • localColumn f.val j x) ∧
      ∀ K, Continuous (P ∘ (step D K).subtype) := by
  have ex (f : tests D) : ∃ ψ : Local U R, ∀ x, ψ x = weight A j w x • localColumn f.val j x := by
    obtain ⟨K,hK⟩ := f.property.2.2.2
    obtain ⟨C,hc,hcu,hz⟩ := cutSupport (D := D) hw K
    exact makeTest (A.chart j).open_target hu (weight_smooth hs) (f.property.2.1 j)
      hc hcu (hz ⟨f,hK⟩)
  choose t ht using ex
  let P : tests D →ₗ[ℂ] Local U R := {
    toFun := t
    map_add' f g := by
      apply TestFunction.ext
      intro x
      change t _ x = t f x + t g x
      rw [ht,ht,ht]
      exact smul_add _ (localColumn f.val j x) (localColumn g.val j x)
    map_smul' c f := by
      apply TestFunction.ext
      intro x
      change t _ x = c • t f x
      rw [ht,ht]
      exact smul_comm _ c (localColumn f.val j x) }
  refine ⟨P,ht,fun K => ?_⟩
  obtain ⟨C,hc,hcu,hz⟩ := cutSupport (D := D) hw K
  apply cutContinuous (A.chart j).open_target hu (weight_smooth hs)
    (g := fun f : step D K => localColumn f.val.val j) _ (fun f => ht f.val) hc hcu hz
  intro x hx
  apply joint_of_jets (u := id) _ hx
  have h : Continuous (id : step D K → step D K) := continuous_id
  simp only [continuous_iInf_rng, continuous_induced_rng] at h
  exact h j

omit [DecidableEq R] in
lemma continuousTests {E : Type u} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] (S : tests D →ₗ[ℂ] E)
    (h : ∀ K, Continuous (S ∘ (step D K).subtype)) : Continuous S := by
  rw [continuous_iff_le_induced]
  apply sInf_le
  refine ⟨fun K => ?_, isTopologicalAddGroup_induced S, continuousSMul_induced S,
    LocallyConvexSpace.induced (S.restrictScalars ℝ)⟩
  rw [← continuous_iff_le_induced, continuous_coinduced_dom]
  exact h K

lemma insert_cut (hd : IsBundle D) (hu : (U : Set A.X) ⊆ (A.chart j).target)
    {w : A.M → ℝ} (hw : tsupport w ⊆ (A.chart j).source ∩ A.chart j ⁻¹' (U : Set A.X))
    {ψ : Local U R} {f : tests D}
    (he : ∀ x, ψ x = weight A j w x • localColumn f.val j x) (i : A.I) (p : A.M) :
    (insertTest hd hu ψ).val i p = w p • f.val i p := by
  change FrameChange.extend D j ψ i p = _
  by_cases hi : p ∈ (A.chart i).source
  · by_cases hj : p ∈ (A.chart j).source
    · simp only [FrameChange.extend, hi,hj,and_self,ite_true,he,weight,
        indicator_of_mem ((A.chart j).map_source hj),localColumn,comp_apply,
        (A.chart j).left_inv hj,Matrix.mulVec_smul]
      rw [← f.property.2.2.1 j i p hj hi]
    · have hz : w p = 0 := image_eq_zero_of_notMem_tsupport fun h => hj (hw h).1
      simp [FrameChange.extend,hj,hz]
  · simp [FrameChange.extend,hi,f.property.1 i p hi]

lemma insert_stable (hd : IsBundle D) (hu : (U : Set A.X) ⊆ (A.chart j).target)
    {w : A.M → ℝ} (hs : ∀ x ∈ (A.chart j).target, ContDiffAt ℝ ∞ (w ∘ (A.chart j).symm) x)
    (ψ : Local U R) : ∃ φ : Local U R, ∀ i p,
      (insertTest hd hu φ).val i p = w p • (insertTest hd hu ψ).val i p := by
  obtain ⟨φ,hφ⟩ := testMul (A.chart j).open_target hu hs ψ
  refine ⟨φ,fun i p => ?_⟩
  change FrameChange.extend D j φ i p = w p • FrameChange.extend D j ψ i p
  unfold FrameChange.extend
  split
  next h => rw [hφ,comp_apply,(A.chart j).left_inv h.2, Matrix.mulVec_smul]
  next => rw [smul_zero]
end Bundle

theorem bundleGlue : BundleGlue := by
  intro A R _ _ D hd ι j U hu hc E _ _ _ _ _ _ _ _ T
  dsimp only
  intro compat
  simp_rw [represents_iff hd (hu _)] at compat ⊢
  let O := fun a => (A.chart (j a)).source ∩ A.chart (j a) ⁻¹' (U a : Set A.X)
  obtain ⟨w,hl,hw,hs,hdw⟩ := partition A O
    (fun a => (A.chart (j a)).isOpen_inter_preimage (U a).isOpen) hc
  choose P hp hcont using fun a => makeCut (D := D) (hu a) (hw a) (hdw a (j a))
  let L := fun a => insertTest hd (hu a)
  have he (a : ι) (f : tests D) (i : A.I) (p : A.M) :
      (L a (P a f)).val i p = w a p • f.val i p :=
    insert_cut hd (hu a) (hw a) (hp a f) i p
  have hz (a : ι) (K : Compacts A.M) (f : step D K)
      (h : ∀ p ∈ K, w a p = 0) : P a f.val = 0 := by
    apply insert_inj hd (hu a)
    rw [map_zero]
    apply Subtype.ext
    funext i p
    change (L a _).val i p = 0
    rw [he]
    by_cases hk : p ∈ K
    · rw [h p hk,zero_smul]
    · rw [f.property p hk i,smul_zero]
  have ag : ∀ a b ψ φ, L a ψ = L b φ → T a ψ = T b φ :=
    fun a b ψ φ h => compat a b ψ φ _ rfl h
  have st : ∀ a b ψ, ∃ φ, L a (P a (L b ψ)) = L b φ := by
    intro a b ψ
    obtain ⟨φ,hφ⟩ := insert_stable hd (hu b) (hdw a (j b)) ψ
    exact ⟨φ,Subtype.ext (funext fun i => funext fun p => (he a _ i p).trans (hφ i p).symm)⟩
  have fin (f : tests D) : {a | P a f ≠ 0}.Finite := by
    obtain ⟨K,hK⟩ := f.property.2.2.2
    exact (hl.finite_nonempty_inter_compact K.isCompact).subset fun a ha =>
      by_contra fun h => ha (hz a K ⟨f,hK⟩ fun p hp => by_contra fun hn => h ⟨p,hn,hp⟩)
  have recov (f : tests D) (s : Finset ι) (h : ∀ a, a ∉ s → P a f = 0) :
      ∑ a ∈ s, L a (P a f) = f := by
    apply Subtype.ext
    funext i p
    let ev : tests D →ₗ[ℂ] (R → ℂ) := {
      toFun g := g.val i p
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    change ev (∑ a ∈ s, L a (P a f)) = f.val i p
    rw [map_sum]
    change ∑ a ∈ s, (L a (P a f)).val i p = _
    simp_rw [he]
    apply weightedSum hl hs
    intro a ha
    rw [← he, h a ha,map_zero]
    rfl
  have con (S : tests D →ₗ[ℂ] E) (h : ∀ f, S f = ∑ᶠ a, T a (P a f)) : Continuous S := by
    apply continuousTests
    intro K
    apply (contSum hl K.isCompact (fun a (f : step D K) => T a (P a f.val))
      (fun a => (T a).continuous.comp (hcont a K)) (fun a f h => by rw [hz a K f h,map_zero])).congr
    exact fun f => (h f.val).symm
  obtain ⟨S,hS,uniq⟩ := assemble L P T (fun a => insert_inj hd (hu a)) ag st fin recov con
  refine ⟨S, fun a ψ f h => h ▸ hS a ψ, fun F hF => uniq F fun a ψ => hF a ψ _ rfl⟩

section Euclidean
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] {Ω U : Opens X}

abbrev openAtlas [FiniteDimensional ℝ X] (Ω : Opens X) : Atlas where
  M := Ω
  X := X
  I := Ω
  chart i := Ω.openPartialHomeomorphSubtypeCoe ⟨i⟩
  cover p := ⟨p,mem_univ _⟩
  smooth i j p _ _ := by
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [Ω.isOpen.mem_nhds p.property] with x hx
    exact (Ω.openPartialHomeomorphSubtypeCoe ⟨i⟩).right_inv
      (by rw [Opens.openPartialHomeomorphSubtypeCoe_target]; exact hx)

open scoped Classical in
def liftWeight (w : Ω → ℝ) (x : X) := if h : x ∈ Ω then w ⟨x,h⟩ else 0

omit [NormedSpace ℝ X] in
lemma liftWeight_apply (w : Ω → ℝ) (x : X) (h : x ∈ Ω) : liftWeight w x = w ⟨x,h⟩ :=
  dite_eq_left h

lemma openPartition [FiniteDimensional ℝ X] (U : ι → Opens X)
    (hc : ∀ x ∈ Ω, ∃ a, x ∈ U a) :
    ∃ w : ι → Ω → ℝ, LocallyFinite (fun a => support (w a)) ∧
      (∀ a, tsupport (w a) ⊆ (Subtype.val : Ω → X) ⁻¹' (U a : Set X)) ∧
      (∀ p, ∑ᶠ a, w a p = 1) ∧
      ∀ a x, x ∈ Ω → ContDiffAt ℝ ∞ (liftWeight (w a)) x := by
  obtain ⟨w,hl,hw,hs,hd⟩ := partition (openAtlas Ω)
    (fun a => (Subtype.val : Ω → X) ⁻¹' (U a : Set X))
    (fun a => (U a).isOpen.preimage continuous_subtype_val)
    (fun p => hc p.val p.property)
  refine ⟨w,hl,hw,hs,fun a x hx => ?_⟩
  let e := Ω.openPartialHomeomorphSubtypeCoe ⟨⟨x,hx⟩⟩
  have ht : e.target = Ω := Ω.openPartialHomeomorphSubtypeCoe_target _
  apply (hd a ⟨x,hx⟩ x (show x ∈ e.target by rwa [ht])).congr_of_eventuallyEq
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
  rw [liftWeight_apply _ _ hy]
  exact congrArg (w a) (Subtype.ext (e.right_inv (show y ∈ e.target by rwa [ht])).symm)

omit [NormedSpace ℝ X] in
lemma compactLift {K : Set X} (hk : IsCompact K) (h : K ⊆ Ω) :
    IsCompact ((Subtype.val : Ω → X) ⁻¹' K) :=
  Topology.IsInducing.subtypeVal.isCompact_preimage' hk fun x hx => ⟨⟨x,h hx⟩,rfl⟩

omit [NormedSpace ℝ X] in
lemma openSupport {w : Ω → ℝ} (hw : tsupport w ⊆ (Subtype.val : Ω → X) ⁻¹' (U : Set X))
    {K : Set X} (hk : IsCompact K) (h : K ⊆ Ω) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ U ∧ ∀ (f : X → V), (∀ x, x ∉ K → f x = 0) →
      ∀ x, x ∉ C → liftWeight w x • f x = 0 := by
  refine ⟨_, ((compactLift hk h).inter_right (isClosed_tsupport w)).image continuous_subtype_val,
    ?_, ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact hw hp.2
  intro f hf x hx
  by_cases hK : x ∈ K
  · rw [liftWeight_apply w x (h hK), image_eq_zero_of_notMem_tsupport
      (fun ht => hx ⟨⟨x,h hK⟩,⟨hK,ht⟩,rfl⟩),zero_smul]
  · rw [hf x hK,smul_zero]

lemma openCut (hu : U ≤ Ω) {w : Ω → ℝ}
    (hw : tsupport w ⊆ (Subtype.val : Ω → X) ⁻¹' (U : Set X))
    (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ (liftWeight w) x) :
    ∃ P : 𝓓(Ω,V) →ₗ[ℂ] 𝓓(U,V),
      (∀ f x, P f x = liftWeight w x • f x) ∧
      ∀ (K : Compacts X) (h : (K : Set X) ⊆ Ω), Continuous (P ∘ TestFunction.ofSupportedIn h) := by
  have ex (f : 𝓓(Ω,V)) : ∃ ψ : 𝓓(U,V), ∀ x, ψ x = liftWeight w x • f x := by
    obtain ⟨C,hc,hcu,hz⟩ := openSupport (V := V) hw f.hasCompactSupport f.tsupport_subset
    exact makeTest Ω.isOpen hu hd (v := f) (fun _ _ => f.contDiff.contDiffAt) hc hcu
      (hz f fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  choose t ht using ex
  let P : 𝓓(Ω,V) →ₗ[ℂ] 𝓓(U,V) := {
    toFun := t
    map_add' f g := by
      apply TestFunction.ext
      intro x
      change t _ x = t f x + t g x
      rw [ht,ht,ht]
      exact smul_add _ (f x) (g x)
    map_smul' c f := by
      apply TestFunction.ext
      intro x
      change t _ x = c • t f x
      rw [ht,ht]
      exact smul_comm _ c (f x) }
  refine ⟨P,ht,fun K h => ?_⟩
  obtain ⟨C,hc,hcu,hz⟩ := openSupport (V := V) hw K.isCompact h
  exact cutContinuous Ω.isOpen hu hd (g := fun f : 𝓓_{K}(X,V) => (f : X → V))
    (fun x _ => joint_fixed K x) (fun f => ht _) hc hcu
    (fun f => hz f fun _ hx => f.zero_on_compl hx)

def includeTest (hu : U ≤ Ω) : 𝓓(U,V) →ₗ[ℂ] 𝓓(Ω,V) where
  toFun f := ⟨f,f.contDiff,f.hasCompactSupport,f.tsupport_subset.trans hu⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Euclidean

theorem openGlue : OpenGlue := by
  intro X V _ _ _ _ _ ι Ω U hu hc E _ _ _ _ _ _ _ _ T compat
  obtain ⟨w,hl,hw,hs,hd⟩ := openPartition U hc
  choose P hp hcont using fun a => openCut (V := V) (hu a) (hw a) (hd a)
  let L := fun a => includeTest (V := V) (hu a)
  have inj (a : ι) : Injective (L a) := by
    intro f g h
    exact TestFunction.ext fun x => congrArg (fun t : 𝓓(Ω,V) => t x) h
  have ag : ∀ a b ψ φ, L a ψ = L b φ → T a ψ = T b φ :=
    fun a b ψ φ h => compat a b ψ φ (congrArg (fun f : 𝓓(Ω,V) => (f : X → V)) h)
  have st : ∀ a b ψ, ∃ φ, L a (P a (L b ψ)) = L b φ := by
    intro a b ψ
    obtain ⟨φ,hφ⟩ := testMul Ω.isOpen (hu b) (hd a) ψ
    exact ⟨φ, TestFunction.ext fun x => (hp a (L b ψ) x).trans (hφ x).symm⟩
  have hz (a : ι) (K : Set X) (f : 𝓓(Ω,V)) (hk : K ⊆ Ω) (hf : ∀ x, x ∉ K → f x = 0)
      (h : ∀ p : Ω, p.val ∈ K → w a p = 0) : P a f = 0 := by
    apply TestFunction.ext
    intro x
    rw [hp]
    by_cases hK : x ∈ K
    · rw [liftWeight_apply _ x (hk hK),h _ hK,zero_smul]
      rfl
    · rw [hf x hK,smul_zero]
      rfl
  have fin (f : 𝓓(Ω,V)) : {a | P a f ≠ 0}.Finite := by
    have ht := compactLift f.hasCompactSupport f.tsupport_subset
    exact (hl.finite_nonempty_inter_compact ht).subset fun a ha =>
      by_contra fun h => ha (hz a _ f f.tsupport_subset
        (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
        fun p hp => by_contra fun hn => h ⟨p,hn,hp⟩)
  have recov (f : 𝓓(Ω,V)) (s : Finset ι) (h : ∀ a, a ∉ s → P a f = 0) :
      ∑ a ∈ s, L a (P a f) = f := by
    apply TestFunction.ext
    intro x
    let ev : 𝓓(Ω,V) →ₗ[ℂ] V := {
      toFun g := g x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    change ev (∑ a ∈ s, L a (P a f)) = f x
    rw [map_sum]
    change ∑ a ∈ s, P a f x = f x
    simp_rw [hp]
    by_cases hx : x ∈ Ω
    · simp_rw [liftWeight_apply _ x hx]
      apply weightedSum hl hs
      intro a ha
      rw [← liftWeight_apply (w a) x hx, ← hp,h a ha]
      rfl
    · have he : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (f.tsupport_subset h)
      simp [he]
  have con (S : 𝓓(Ω,V) →ₗ[ℂ] E) (h : ∀ f, S f = ∑ᶠ a, T a (P a f)) : Continuous S := by
    let : ContinuousSMul ℝ E := ⟨by
      have c := (Complex.continuous_ofReal.comp
        (continuous_fst : Continuous (Prod.fst : ℝ × E → ℝ))).smul continuous_snd
      exact c.congr fun p => IsScalarTower.algebraMap_smul ℂ p.1 p.2⟩
    rw [TestFunction.continuous_iff_continuous_comp]
    intro K hk
    apply (contSum hl (compactLift K.isCompact hk)
      (fun a (f : 𝓓_{K}(X,V)) => T a (P a (TestFunction.ofSupportedIn hk f)))
      (fun a => (T a).continuous.comp (hcont a K hk))
      (fun a f e => by rw [hz a _ _ hk (fun _ hx => f.zero_on_compl hx) e, map_zero])).congr
    exact fun f => (h _).symm
  obtain ⟨S,hS,uniq⟩ := assemble L P T inj ag st fin recov con
  refine ⟨S, ?_, fun F hF => uniq F fun a ψ => hF a ψ _ rfl⟩
  intro a ψ f h
  have e : f = L a ψ := TestFunction.ext fun x => congrFun h x
  rw [e,hS]

end JointAnalysis.AN11.SectionGlue
