import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceRimFit

noncomputable section
namespace JointTopology.TraceCompare.Resolution
open HandleData SmoothManifolds Set Filter Topology Function RimCollar
universe u v
variable {n k q : ℕ} {W Y Z : Body.{u} n} {a : Wall k q → W.X}

namespace RimExtension

/-- Paste a compactly supported change in an open product, retaining both
directions of the plot equivalence at all points, including the support edge. -/
theorem paste {X : Type v} {D : Type u} [TopologicalSpace X] [TopologicalSpace D]
    [T2Space D] {i : X → D} {P : Plots X} {Q : Plots D}
    (hQ : LocalTests Q) (hi : openProduct P Q i)
    (e : X ≃ₜ X) (sm : ∀ x, matchesAt P P e x)
    {K : Set X} (hk : IsCompact K) (fix : ∀ x, x ∉ K → e x = x) :
    ∃ F : D ≃ₜ D, (∀ x, F (i x) = i (e x)) ∧
      (∀ y, y ∉ range i → F y = y) ∧ ∀ y, matchesAt Q Q F y := by
  obtain ⟨F,eq,out⟩ := extend_chart hi.1 hk e fix
  refine ⟨F,eq,fun y h => out y (fun v => h (image_subset_range i K v)),?_⟩
  intro y m s f x hx
  have aux (cf : ContinuousAt f x) : Q s f x ↔ Q s (F ∘ f) x := by
    by_cases hy : f x ∈ range i
    · obtain ⟨g,_,eg⟩ := lift_germ hi.1 cf hy
      have ef : i ∘ e ∘ g =ᶠ[𝓝 x] F ∘ f := by
        filter_upwards [eg] with z hz
        exact (eq _).symm.trans (congrArg F hz)
      have h := ((hi.2 _ m s g x rfl).symm.trans (sm _ m s g x rfl)).trans
        (hi.2 _ m s (e ∘ g) x rfl)
      exact ⟨fun l => (hQ (h.mp ((hQ l).2 eg.symm))).2 ef,
        fun l => (hQ (h.mpr ((hQ l).2 ef.symm))).2 eg⟩
    · have hf : F ∘ f =ᶠ[𝓝 x] f := by
        filter_upwards [cf.preimage_mem_nhds
          ((hk.image hi.1.continuous).isClosed.isOpen_compl.mem_nhds
          (show f x ∉ i '' K from fun v => hy (image_subset_range i K v)))] with z hz
        exact out _ hz
      exact ⟨fun l => (hQ l).2 hf.symm, fun l => (hQ l).2 hf⟩
  exact ⟨fun l => (aux (hQ (g := f) l).1).mp l, fun l =>
    (aux (F.isEmbedding.isInducing.continuousAt_iff.mpr (hQ (g := F ∘ f) l).1)).mpr l⟩

theorem restrictWall (F : Handle k q ≃ₜ Handle k q)
    (h : ∀ p, F p ∈ range wall ↔ p ∈ range wall) :
    ∃ μ : Wall k q ≃ₜ Wall k q, ∀ z, F (wall z) = wall (μ z) := by
  let j := (wall_embedding (k := k) (q := q)).toHomeomorph
  let l := F.sets (show range wall = F ⁻¹' range wall from Set.ext fun p => (h p).symm)
  refine ⟨(j.trans l).trans j.symm,fun z => ?_⟩
  exact congrArg Subtype.val (j.apply_symm_apply (l (j z))).symm

abbrev Left (k q : ℕ) (r : ℝ) := Rim k q × leftHalf r
abbrev Right (k q : ℕ) (r : ℝ) := Rim k q × quadrant r

/-- Only the two product spaces enter this extension problem. No hypothesis
about an ambient smoothing of the reentrant corner is used. -/
structure PairChange (k q : ℕ) (r : ℝ) where
  L : Left k q r ≃ₜ Left k q r
  R : Right k q r ≃ₜ Right k q r
  smoothL : ∀ x, matchesAt (seamPlots k q _) (seamPlots k q _) L x
  smoothR : ∀ x, matchesAt (seamPlots k q _) (seamPlots k q _) R x
  suppL : ∃ K, IsCompact K ∧ ∀ p, p ∉ K → L p = p
  suppR : ∃ K, IsCompact K ∧ ∀ p, p ∉ K → R p = p
  wallR : ∀ p, (R p).2.val.1 = 0 ↔ p.2.val.1 = 0
  freeR : ∀ p, (R p).2.val.2 = 0 ↔ p.2.val.2 = 0
  agree : ∀ p : Base k q r, ∃ t, L (pos p) = pos t ∧ R (neg p) = neg t

variable (S : Attachment W Y a) (U : Attachment W Z a)

theorem left_range (z : Wall k q) :
    a z ∈ range S.rounding.left ↔ z ∈ range (foot S) := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨l,hl,_⟩ := foot_of_chart S
      (p.1,⟨p.2.val,p.2.property.1,.inl p.2.property.2⟩)
      ((S.rounding.oldChart p).symm.trans (congrArg S.old hp))
    exact ⟨l,hl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,(foot_left S p).symm⟩

theorem globalize {B : Set W.X} (bd : B ⊆ boundary W.smooth)
    (cl : IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B))
    (ha : Disjoint B (range a)) (C : PairChange k q S.rounding.radius) :
    ∃ A : Pieces W a, A.base '' B = B ∧
      (∀ p, A.base (S.rounding.left p) = S.rounding.left (C.L p)) ∧
      ∀ p, A.handle.block (S.rounding.right p) = S.rounding.right (C.R p) := by
  let := W.smooth.topologicalManifold.hausdorff
  obtain ⟨K,hK,fK⟩ := C.suppL
  obtain ⟨J,hJ,fJ⟩ := C.suppR
  obtain ⟨F,eF,oF,sF⟩ := paste (manifold_local W) S.rounding.leftProduct C.L C.smoothL hK fK
  obtain ⟨G,eG,oG,sG⟩ := paste (block_local k q) S.rounding.rightProduct C.R C.smoothR hJ fJ
  have wallG (p) : G p ∈ range wall ↔ p ∈ range wall := by
    by_cases hp : p ∈ range S.rounding.right
    · obtain ⟨t,rfl⟩ := hp
      rw [eG,S.rounding.rightWall,S.rounding.rightWall,C.wallR]
    · rw [oG p hp]
  obtain ⟨μ,hμ⟩ := restrictWall G wallG
  have freeG (p) : G p ∈ freeFace k q ↔ p ∈ freeFace k q := by
    by_cases hp : p ∈ range S.rounding.right
    · obtain ⟨t,rfl⟩ := hp
      rw [eG,S.rounding.rightFree,S.rounding.rightFree,C.freeR]
    · rw [oG p hp]
  have sμ (p) : matchesAt (wallPlots k q) (wallPlots k q) μ p := by
    intro m D f x _
    have h := sG _ m D (wall ∘ f) x rfl
    rw [show G ∘ wall ∘ f = wall ∘ μ ∘ f from funext fun y => hμ (f y)] at h
    exact h
  have footF (z) : F (a z) = a (μ z) := by
    by_cases hz : z ∈ range (foot S)
    · obtain ⟨p,rfl⟩ := hz
      obtain ⟨t,ht,et⟩ := C.agree p
      have eq : μ (foot S p) = foot S t := by
        apply wall_embedding.injective
        rw [← hμ,foot_right,eG,et,foot_right]
      rw [eq,foot_left S p,eF,ht,foot_left S t]
    · have hw : wall z ∉ range S.rounding.right := by rwa [foot_range] at hz
      have eq : μ z = z := wall_embedding.injective ((hμ z).symm.trans (oG _ hw))
      rw [eq,oF _ (mt (left_range S z).mp hz)]
  refine ⟨⟨F,⟨G,μ,sG,sμ,hμ,freeG⟩,sF,footF⟩,?_,eF,eG⟩
  change F '' B = B
  have fixed : EqOn F id B := by
    intro y hy
    apply oF
    rintro ⟨p,rfl⟩
    exact left_away S bd cl ha p hy
  rw [fixed.image_eq,image_id]

/-- Read a second product in the first product's coordinates. Outside
the overlap the value is immaterial. -/
def transition {X D E : Type*} (i : D → X) (j : E → X) (fallback : E → D)
    (p : E) : D := by
  classical
  exact if h : j p ∈ range i then h.choose else fallback p

section
variable {X D E : Type*} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace E]
    {i : D → X} {j : E → X} {fallback : E → D} {p : E}

omit [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace E] in
theorem transition_spec (h : j p ∈ range i) :
    i (transition i j fallback p) = j p := by
  unfold transition
  rw [dite_eq_left h]
  exact h.choose_spec

theorem transition_near (hi : IsOpenEmbedding i) (hj : Continuous j) (h : j p ∈ range i) :
    i ∘ transition i j fallback =ᶠ[𝓝 p] j := by
  filter_upwards [(hi.isOpen_range.preimage hj).mem_nhds h] with y hy
  exact transition_spec hy

theorem transition_smooth {P : Plots D} {Q : Plots E} {T : Plots X}
    (hT : LocalTests T) (hi : openProduct P T i) (hj : openProduct Q T j)
    (h : j p ∈ range i) :
    ContinuousAt (transition i j fallback) p ∧
    ∀ m (s : Set (ModelData.Euclidean m)) (f : s → E) (x : s), f x = p → ContinuousAt f x →
      (Q s f x ↔ P s (transition i j fallback ∘ f) x) := by
  have eq := transition_near (fallback := fallback) hi.1 hj.1.continuous h
  have ct := hi.1.isEmbedding.isInducing.continuousAt_iff.mpr
    (hj.1.continuous.continuousAt.congr eq.symm)
  refine ⟨ct,?_⟩
  intro m s f x hx cf0
  subst p
  have a := hj.2 _ m s f x rfl
  have b := hi.2 _ m s (transition i j fallback ∘ f) x rfl
  have aux (cf : ContinuousAt f x) :
      T s (j ∘ f) x ↔ T s (i ∘ transition i j fallback ∘ f) x := by
    have he := eq.comp_tendsto cf
    exact ⟨fun l => (hT l).2 he.symm,fun l => (hT l).2 he⟩
  exact a.trans ((aux cf0).trans b.symm)

end

def origin {r : ℝ} (hr : 0 < r) (z : Rim k q) : Base k q r :=
  (z,⟨0,le_rfl,hr⟩)

def wallMap := transition (foot S) (foot U)
  (fun p => origin (S.rounding.pos.trans S.rounding.small) p.1)
def leftMap := transition S.rounding.left U.rounding.left
  (fun p => pos (origin (S.rounding.pos.trans S.rounding.small) p.1))
def rightMap := transition S.rounding.right U.rounding.right
  (fun p => neg (origin (S.rounding.pos.trans S.rounding.small) p.1))

theorem wall_origin (z : Rim k q) :
    wallMap S U (origin (U.rounding.pos.trans U.rounding.small) z) =
      origin (S.rounding.pos.trans S.rounding.small) z := by
  apply (foot_product S).1.injective
  have e : foot U (origin (U.rounding.pos.trans U.rounding.small) z) =
      foot S (origin (S.rounding.pos.trans S.rounding.small) z) :=
    (foot_zero U z).trans (foot_zero S z).symm
  exact (transition_spec (j := foot U) ⟨_,e.symm⟩).trans e

theorem common_wall (p : Base k q U.rounding.radius) (hp : foot U p ∈ range (foot S)) :
    leftMap S U (pos p) = pos (wallMap S U p) ∧
    rightMap S U (neg p) = neg (wallMap S U p) := by
  have e : foot S (wallMap S U p) = foot U p := transition_spec hp
  have hl : S.rounding.left (pos (wallMap S U p)) = U.rounding.left (pos p) := by
    rw [← foot_left S,e,foot_left U]
  have hr : S.rounding.right (neg (wallMap S U p)) = U.rounding.right (neg p) := by
    rw [← foot_right S,e,foot_right U]
  exact ⟨S.rounding.leftProduct.1.injective
    ((transition_spec (j := U.rounding.left) ⟨_,hl⟩).trans hl.symm),
    S.rounding.rightProduct.1.injective
    ((transition_spec (j := U.rounding.right) ⟨_,hr⟩).trans hr.symm)⟩

theorem small_square {D : Set Plane} (h0 : (0 : Plane) ∈ D)
    {P : Rim k q × D → Prop}
    (h : ∀ z, ∀ᶠ p in 𝓝 (z, (⟨0,h0⟩ : D)), P p) :
    ∃ b > 0, ∀ p : Rim k q × D, p.2.val ∈ square b → P p := by
  have cs (l : ℕ) : CompactSpace (HandleData.Sphere l) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Metric.sphere] using! isCompact_sphere (0 : V l) 1)
  let := cs k
  let := cs q
  let t : D := ⟨0,h0⟩
  have sub : (univ : Set (Rim k q)) ×ˢ ({t} : Set D) ⊆ interior {p | P p} := by
    rintro ⟨z,y⟩ ⟨_,hy⟩
    obtain rfl : y = t := hy
    exact mem_interior_iff_mem_nhds.mpr (h z)
  obtain ⟨u,v,_,ov,su,sv,sub'⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior sub
  obtain ⟨b,hb,hv⟩ := Metric.isOpen_iff.mp ov t (sv (mem_singleton _))
  refine ⟨b,hb,fun p hp => interior_subset (sub' ⟨su (mem_univ _),hv ?_⟩)⟩
  change dist p.2.val (0 : Plane) < b
  rw [dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs]
  exact hp

def Realizes (C : PairChange k q S.rounding.radius) : Prop :=
  (∀ z, ∀ᶠ p in 𝓝 (pos (origin (U.rounding.pos.trans U.rounding.small) z) :
      Left k q U.rounding.radius),
    ∀ h, C.L (p.1,⟨p.2.val,h⟩) = leftMap S U p) ∧
  (∀ z, ∀ᶠ p in 𝓝 (neg (origin (U.rounding.pos.trans U.rounding.small) z) :
      Right k q U.rounding.radius),
    ∀ h, C.R (p.1,⟨p.2.val,h⟩) = rightMap S U p)

theorem origin_left (z : Rim k q) :
    U.rounding.left (pos (origin (U.rounding.pos.trans U.rounding.small) z)) ∈
      range S.rounding.left := by
  rw [← foot_left U]
  exact (left_range S _).mpr ⟨origin (S.rounding.pos.trans S.rounding.small) z,
    (foot_zero S z).trans (foot_zero U z).symm⟩

theorem origin_right (z : Rim k q) :
    U.rounding.right (neg (origin (U.rounding.pos.trans U.rounding.small) z)) ∈
      range S.rounding.right := by
  exact ⟨neg (origin (S.rounding.pos.trans S.rounding.small) z),
    (S.rounding.center _ rfl).trans (U.rounding.center (neg (origin (U.rounding.pos.trans U.rounding.small) z)) rfl).symm⟩

theorem fit_of_realizes {B : Set W.X} (bd : B ⊆ boundary W.smooth)
    (cl : IsClopen ((Subtype.val : boundary W.smooth → W.X) ⁻¹' B))
    (ha : Disjoint B (range a)) (C : PairChange k q S.rounding.radius)
    (hc : Realizes S U C) :
    ∃ A : Pieces W a, A.base '' B = B ∧ ∃ δ > 0, FitsRim S U A δ := by
  obtain ⟨A,hm,hl,hr⟩ := globalize S bd cl ha C
  have hu := U.rounding.pos.trans U.rounding.small
  have hs := S.rounding.pos.trans S.rounding.small
  have h0 : (0 : Plane) ∈ square U.rounding.radius :=
    line_mem ⟨0,le_rfl,hu⟩
  have hL (z : Rim k q) :
      ∀ᶠ p in 𝓝 (pos (origin hu z) : Left k q U.rounding.radius),
        ∀ h, A.base (S.rounding.left (p.1,⟨p.2.val,h⟩)) = U.rounding.left p := by
    filter_upwards [hc.1 z, (S.rounding.leftProduct.1.isOpen_range.preimage
      U.rounding.leftProduct.1.continuous).mem_nhds (origin_left S U z)] with p e hp
    intro h
    rw [hl,e h]
    exact transition_spec hp
  have hR (z : Rim k q) :
      ∀ᶠ p in 𝓝 (neg (origin hu z) : Right k q U.rounding.radius),
        ∀ h, A.handle.block (S.rounding.right (p.1,⟨p.2.val,h⟩)) = U.rounding.right p := by
    filter_upwards [hc.2 z, (S.rounding.rightProduct.1.isOpen_range.preimage
      U.rounding.rightProduct.1.continuous).mem_nhds (origin_right S U z)] with p e hp
    intro h
    rw [hr,e h]
    exact transition_spec hp
  obtain ⟨b,hb,eb⟩ := small_square (D := leftHalf U.rounding.radius) ⟨h0,le_rfl⟩ hL
  obtain ⟨c,hc',ec⟩ := small_square (D := quadrant U.rounding.radius) ⟨h0,le_rfl,le_rfl⟩ hR
  obtain ⟨δ,hd,lt⟩ := exists_between (lt_min (lt_min hs hu) (lt_min hb hc'))
  obtain ⟨ls,lu⟩ := lt_min_iff.mp (lt_min_iff.mp lt).1
  obtain ⟨lb,lc⟩ := lt_min_iff.mp (lt_min_iff.mp lt).2
  exact ⟨A,hm,δ,hd,ls,lu,fun z p hp ht h =>
    eb (z,⟨p,ht⟩) ⟨h.1.trans lb,h.2.trans lb⟩ hp,fun z p hp ht h =>
    ec (z,⟨p,ht⟩) ⟨h.1.trans lc,h.2.trans lc⟩ hp⟩


open scoped ContDiff
abbrev Space (k q : ℕ) := V k × V q × Plane
def embed {D : Set Plane} (p : Rim k q × D) : Space k q :=
  (p.1.1.val,p.1.2.val,p.2.val)

theorem embed_inj {D : Set Plane} : Injective (@embed k q D) := by
  intro x y e
  exact Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst e))
    (Subtype.ext (congrArg (fun p => p.2.1) e))) (Subtype.ext (congrArg (fun p => p.2.2) e))

/-- A single ambient smooth representative on a neighborhood of the entire
rim. Its values away from the embedded product are unconstrained. -/
theorem representative {X : Type u} [TopologicalSpace X]
    {D E : Set Plane} (hE : IsLocallyClosed E) (h0 : (0 : Plane) ∈ E)
    {i : Rim k q × D → X} {j : Rim k q × E → X}
    {T : Plots X} (hT : LocalTests T)
    (hi : openProduct (seamPlots k q D) T i) (hj : openProduct (seamPlots k q E) T j)
    (h : ∀ z, j (z,⟨0,h0⟩) ∈ range i)
    (fallback : Rim k q × E → Rim k q × D) :
    ∃ F : Space k q → Space k q, ContDiff ℝ ∞ F ∧
      ∀ z, ∀ᶠ p in 𝓝 (z,(⟨0,h0⟩ : E)), F (embed p) = embed (transition i j fallback p) := by
  have cs (l : ℕ) : CompactSpace (HandleData.Sphere l) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Metric.sphere] using! isCompact_sphere (0 : V l) 1)
  let := cs k
  let := cs q
  let := hE.locallyCompactSpace
  let c : Rim k q → Rim k q × E := fun z => (z,⟨0,h0⟩)
  have hc : IsCompact (range c) := isCompact_range (continuous_id.prodMk continuous_const)
  obtain ⟨K,hK,hcK,hKi⟩ := exists_compact_between hc
    (hi.1.isOpen_range.preimage hj.1.continuous) (range_subset_iff.mpr h)
  let := isCompact_iff_compactSpace.mp hK
  let f := transition i j fallback
  obtain ⟨F,sF,eF⟩ := Surgery.Radial.extendPlot (embed ∘ (Subtype.val : K → _))
    (by unfold embed; fun_prop) (embed_inj.comp Subtype.val_injective)
    (embed ∘ f ∘ Subtype.val) (by
      intro m s g x hg
      let l := Subtype.val ∘ g
      have hl := (hj.2 _ m s l x rfl).mp hg
      have cl := hj.1.isEmbedding.isInducing.continuousAt_iff.mpr (hT (g := j ∘ l) hl).1
      exact (transition_smooth (fallback := fallback) hT hi hj
        (hKi (g x).property)).2 m s l x rfl cl |>.mp hg)
  refine ⟨F,sF,fun z => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (hcK (mem_range_self z))] with p hp
  exact eF ⟨p,hp⟩

theorem square_open (r : ℝ) : IsOpen (square r) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

theorem left_rep :
    ∃ F : Space k q → Space k q, ContDiff ℝ ∞ F ∧
      ∀ z, ∀ᶠ p in 𝓝 (pos (origin (U.rounding.pos.trans U.rounding.small) z) :
        Left k q U.rounding.radius), F (embed p) = embed (leftMap S U p) := by
  have h : IsLocallyClosed (leftHalf U.rounding.radius) :=
    ⟨_,_,square_open _,isClosed_le continuous_const continuous_fst,rfl⟩
  exact representative h ⟨line_mem ⟨0,le_rfl,U.rounding.pos.trans U.rounding.small⟩,le_rfl⟩
    (manifold_local W) S.rounding.leftProduct U.rounding.leftProduct (origin_left S U)
    (fun p => pos (origin (S.rounding.pos.trans S.rounding.small) p.1))

theorem right_rep :
    ∃ F : Space k q → Space k q, ContDiff ℝ ∞ F ∧
      ∀ z, ∀ᶠ p in 𝓝 (neg (origin (U.rounding.pos.trans U.rounding.small) z) :
        Right k q U.rounding.radius), F (embed p) = embed (rightMap S U p) := by
  have h : IsLocallyClosed (quadrant U.rounding.radius) :=
    ⟨_,_,square_open _,(isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_const continuous_snd),rfl⟩
  exact representative h
    ⟨line_mem ⟨0,le_rfl,U.rounding.pos.trans U.rounding.small⟩,le_rfl,le_rfl⟩
    (block_local k q) S.rounding.rightProduct U.rounding.rightProduct (origin_right S U)
    (fun p => neg (origin (S.rounding.pos.trans S.rounding.small) p.1))

/-- Test one normal ray. If its normal speed vanished, erasing the normal
coordinate would not change its velocity. The inverse normal function would
then recover both speed one and speed zero from the same vector. -/
theorem ray_positive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : ℝ → ℝ} {g : E → ℝ} {w : E}
    (hf : DifferentiableAt ℝ f 0) (hs : DifferentiableAt ℝ s 0)
    (hg : DifferentiableAt ℝ g (f 0)) (hz : s 0 = 0)
    (h : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, 0 ≤ s t ∧ g (f t) = t ∧
      g (f t - s t • w) = 0) : 0 < deriv s 0 := by
  have ds := hs.hasDerivAt.hasDerivWithinAt (s := Ici (0 : ℝ))
  have nonneg : 0 ≤ deriv s 0 := by
    have lim := hasDerivWithinAt_iff_tendsto_slope.mp ds
    change Tendsto _ (𝓝[Ici (0:ℝ) \ {0}] 0) _ at lim
    rw [Ici_sdiff_left] at lim
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin,h.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)]
      with t ht he
    rw [slope_def_field,hz,sub_zero,sub_zero]
    exact div_nonneg he.1 (le_of_lt ht)
  apply nonneg.lt_of_ne
  intro zero
  have df := hf.hasDerivAt.hasDerivWithinAt (s := Ici (0 : ℝ))
  have de := df.sub (ds.smul_const w)
  rw [← zero,zero_smul,sub_zero] at de
  have d1 := hg.hasFDerivAt.comp_hasDerivWithinAt 0 df
  have e : f 0 - s 0 • w = f 0 := by rw [hz,zero_smul,sub_zero]
  have dg := hg.hasFDerivAt
  rw [← e] at dg
  have d0 := dg.comp_hasDerivWithinAt 0 de
  rw [e] at d0
  have h0 := mem_of_mem_nhdsWithin self_mem_Ici h
  have a := d0.congr_of_eventuallyEq (f₁ := fun _ => (0:ℝ))
    (h.mono fun _ ht => ht.2.2.symm) h0.2.2.symm
  have b := d1.congr_of_eventuallyEq (f₁ := id)
    (h.mono fun _ ht => ht.2.1.symm) h0.2.1.symm
  exact zero_ne_one (((uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ a
    (hasDerivWithinAt_const _ _ _)).symm.trans
    ((uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ b (hasDerivWithinAt_id _ _)))


def center (z : Rim k q) : Space k q := (z.1.val,z.2.val,0)

/-- Local ambient model of the actual transition from product j to product i. -/
structure Model {X : Type u} {D E : Set Plane}
    (i : Rim k q × D → X) (j : Rim k q × E → X) (F : Space k q → Space k q) : Prop where
  smooth : ContDiff ℝ ∞ F
  fixed : ∀ z, F (center z) = center z
  law : ∀ z (h : (0:Plane) ∈ E), ∀ᶠ p in 𝓝 (z,(⟨0,h⟩ : E)),
    ∃ q, F (embed p) = embed q ∧ i q = j p

theorem left_model :
    ∃ F, Model S.rounding.left U.rounding.left F := by
  obtain ⟨F,hF,eF⟩ := left_rep S U
  refine ⟨F,hF,?_,?_⟩
  · intro z
    have h := (eF z).self_of_nhds
    have eq := (common_wall S U (origin (U.rounding.pos.trans U.rounding.small) z)
      ⟨origin (S.rounding.pos.trans S.rounding.small) z,
        (foot_zero S z).trans (foot_zero U z).symm⟩).1
    rw [eq,wall_origin] at h
    exact h
  · intro z h
    filter_upwards [eF z,(S.rounding.leftProduct.1.isOpen_range.preimage
      U.rounding.leftProduct.1.continuous).mem_nhds (origin_left S U z)] with p e hp
    exact ⟨leftMap S U p,e,transition_spec hp⟩

theorem right_model :
    ∃ F, Model S.rounding.right U.rounding.right F := by
  obtain ⟨F,hF,eF⟩ := right_rep S U
  refine ⟨F,hF,?_,?_⟩
  · intro z
    have h := (eF z).self_of_nhds
    have eq := (common_wall S U (origin (U.rounding.pos.trans U.rounding.small) z)
      ⟨origin (S.rounding.pos.trans S.rounding.small) z,
        (foot_zero S z).trans (foot_zero U z).symm⟩).2
    rw [eq,wall_origin] at h
    exact h
  · intro z h
    filter_upwards [eF z,(S.rounding.rightProduct.1.isOpen_range.preimage
      U.rounding.rightProduct.1.continuous).mem_nhds (origin_right S U z)] with p e hp
    exact ⟨rightMap S U p,e,transition_spec hp⟩

section
variable {X : Type u} {D E : Set Plane} {i : Rim k q × D → X} {j : Rim k q × E → X}
    {F G : Space k q → Space k q}

theorem embed_embedding {D : Set Plane} : IsEmbedding (@embed k q D) :=
  ((Homeomorph.prodAssoc (V k) (V q) Plane).isEmbedding.comp
    ((IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal))

theorem Model.eventually (_M : Model i j F) (z : Rim k q) (h : (0:Plane) ∈ E)
    {P : Space k q → Prop} (hp : ∀ᶠ p in 𝓝 (z,(⟨0,h⟩ : E)), P (embed p)) :
    ∀ᶠ x in 𝓝 (center z), x ∈ range (@embed k q E) → P x := by
  rw [← eventually_nhdsWithin_iff]
  have he := (embed_embedding (D := E) (k := k) (q := q)).map_nhds_eq (z,⟨0,h⟩)
  change ∀ᶠ x in 𝓝[range (@embed k q E)] (embed (z,(⟨0,h⟩ : E))), P x
  rw [← he]
  exact eventually_map.mpr hp

theorem Model.inverse_near (M : Model i j F) (N : Model j i G)
    (inj : Injective j) (z : Rim k q) (hD : (0:Plane) ∈ D) (hE : (0:Plane) ∈ E) :
    ∀ᶠ p in 𝓝 (z,(⟨0,hE⟩ : E)), G (F (embed p)) = embed p := by
  have ct : Tendsto (F ∘ embed) (𝓝 (z,(⟨0,hE⟩ : E))) (𝓝 (center z)) := by
    have e : F (embed (z,(⟨0,hE⟩ : E))) = center z := M.fixed z
    exact e ▸ (M.smooth.continuous.comp embed_embedding.continuous).continuousAt
  have back := N.eventually z hD (P := fun x =>
    ∀ q : Rim k q × D, x = embed q → ∃ p, G x = embed p ∧ j p = i q) (by
      filter_upwards [N.law z hD] with y hy
      intro q he
      rwa [← embed_inj he])
  filter_upwards [M.law z hE,ct.eventually back] with p hp hb
  obtain ⟨q,eq,he⟩ := hp
  obtain ⟨p',ep,hp'⟩ := hb ⟨q,eq.symm⟩ q eq
  exact ep.trans (congrArg embed (inj (hp'.trans he)))
end
section
variable {X : Type u} {D E : Set Plane} {i : Rim k q × D → X} {j : Rim k q × E → X}
    {F G : Space k q → Space k q}

theorem Model.axis (M : Model i j F) (N : Model j i G)
    (inj : Injective j) (z : Rim k q) (hD : (0:Plane) ∈ D) (hE : (0:Plane) ∈ E)
    (w : Space k q) (π : Space k q → ℝ) (dπ : Differentiable ℝ π)
    (ray : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, center z + t • w ∈ range (@embed k q E) ∧
        π (center z + t • w) = t)
    (sign : ∀ p : Rim k q × D, 0 ≤ π (embed p))
    (erase : ∀ p : Rim k q × D, ∃ y : Rim k q × D,
      embed p - π (embed p) • w = embed y ∧ π (embed y) = 0)
    (face : ∀ p q, j p = i q → π (embed q) = 0 → π (embed p) = 0) :
    0 < deriv (fun t : ℝ => π (F (center z + t • w))) 0 := by
  let r := fun t : ℝ => center z + t • w
  have dr : Differentiable ℝ r := by unfold r; fun_prop
  have df := (M.smooth.differentiable (by simp)).comp dr
  have dg := dπ.comp (N.smooth.differentiable (by simp))
  have rz : r 0 = center z := by simp [r]
  have pz : π (center z) = 0 := by
    rw [← rz]
    exact (mem_of_mem_nhdsWithin self_mem_Ici ray).2
  refine ray_positive (f := F ∘ r) (w := w) (g := π ∘ G) (s := π ∘ F ∘ r)
    (df _) (dπ.comp df _) (dg _) (by simp [rz,M.fixed,pz]) ?_
  let e := fun x => x - π x • w
  have de : Continuous e := continuous_id.sub (dπ.continuous.smul continuous_const)
  have ct : Tendsto r (𝓝[Ici (0 : ℝ)] 0) (𝓝 (center z)) :=
    rz ▸ (dr.continuous.continuousWithinAt (x := 0) (s := Ici 0))
  have ce : Tendsto (e ∘ F ∘ r) (𝓝[Ici (0 : ℝ)] 0) (𝓝 (center z)) := by
    have h := (de.comp M.smooth.continuous).continuousAt.tendsto.comp ct
    simpa only [comp_apply,M.fixed,show e (center z) = center z by simp [e,pz],comp_assoc] using h
  have s := M.eventually z hE (P := fun x => F x ∈ range (@embed k q D) ∧ G (F x) = x) (by
    filter_upwards [M.law z hE,M.inverse_near N inj z hD hE] with p hp hi
    obtain ⟨q,hq,_⟩ := hp
    exact ⟨⟨q,hq.symm⟩,hi⟩)
  have b := N.eventually z hD (P := fun x => π x = 0 → π (G x) = 0) (by
    filter_upwards [N.law z hD] with q hq
    obtain ⟨p,hp,eq⟩ := hq
    rw [hp]
    exact face p q eq)
  filter_upwards [ray,ct.eventually s,ce.eventually b] with t ht hs hb
  obtain ⟨⟨p,hp⟩,hinv⟩ := hs ht.1
  obtain ⟨y,hy,hy0⟩ := erase p
  have ey : e (F (r t)) = embed y := by rw [← hp]; exact hy
  exact ⟨(sign p).trans_eq (congrArg π hp),(congrArg π hinv).trans ht.2,hb ⟨y,ey.symm⟩ ((congrArg π ey).trans hy0)⟩
end

def uVec (k q : ℕ) : Space k q := (0,0,1,0)
def vVec (k q : ℕ) : Space k q := (0,0,0,1)

theorem axis_eq_u (z : Rim k q) (t : ℝ) :
    center z + t • uVec k q = (z.1.val,z.2.val,t,0) := by
  ext <;> simp [center,uVec]
theorem axis_eq_neg (z : Rim k q) (t : ℝ) :
    center z + t • (-uVec k q) = (z.1.val,z.2.val,-t,0) := by
  ext <;> simp [center,uVec]
theorem axis_eq_v (z : Rim k q) (t : ℝ) :
    center z + t • vVec k q = (z.1.val,z.2.val,0,t) := by
  ext <;> simp [center,vVec]

variable {S U} {F G : Space k q → Space k q}

theorem left_positive (M : Model S.rounding.left U.rounding.left F)
    (N : Model U.rounding.left S.rounding.left G) (z : Rim k q) :
    0 < deriv (fun t : ℝ => (F (center z + t • uVec k q)).2.2.1) 0 := by
  have hs := S.rounding.pos.trans S.rounding.small
  have hu := U.rounding.pos.trans U.rounding.small
  refine M.axis N U.rounding.leftProduct.1.injective z
    ⟨line_mem ⟨0,le_rfl,hs⟩,le_rfl⟩ ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl⟩
    (uVec k q) (fun x => x.2.2.1) (by fun_prop) ?_ (fun p => p.2.property.2) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hu : ∀ᶠ t in 𝓝 (0:ℝ), t < U.rounding.radius).filter_mono
        nhdsWithin_le_nhds] with t ht h
    rw [axis_eq_u]
    have hsq : (t,0) ∈ square U.rounding.radius :=
      ⟨by simpa [abs_of_nonneg (show 0 ≤ t from ht)],by simpa⟩
    exact ⟨⟨(z,⟨_,hsq,ht⟩),rfl⟩,rfl⟩
  · intro p
    have hsq : (0,p.2.val.2) ∈ square S.rounding.radius :=
      ⟨by simpa,p.2.property.1.2⟩
    refine ⟨(p.1,⟨_,hsq,le_rfl⟩),?_,rfl⟩
    ext <;> simp [embed,uVec]
  · intro p q e h
    exact (U.rounding.leftFace p).mp (e.symm ▸ (S.rounding.leftFace q).mpr h)

theorem right_positive (M : Model S.rounding.right U.rounding.right F)
    (N : Model U.rounding.right S.rounding.right G) (z : Rim k q) :
    0 < deriv (fun t : ℝ => -(F (center z + t • (-uVec k q))).2.2.1) 0 := by
  have hs := S.rounding.pos.trans S.rounding.small
  have hu := U.rounding.pos.trans U.rounding.small
  refine M.axis N U.rounding.rightProduct.1.injective z
    ⟨line_mem ⟨0,le_rfl,hs⟩,le_rfl,le_rfl⟩ ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl,le_rfl⟩
    (-uVec k q) (fun x => -x.2.2.1) (by fun_prop) ?_
    (fun p => neg_nonneg.mpr p.2.property.2.1) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hu : ∀ᶠ t in 𝓝 (0:ℝ), t < U.rounding.radius).filter_mono
        nhdsWithin_le_nhds] with t ht h
    rw [axis_eq_neg]
    have hsq : (-t,0) ∈ square U.rounding.radius :=
      ⟨by simpa [abs_of_nonneg (show 0 ≤ t from ht)],by simpa⟩
    exact ⟨⟨(z,⟨_,hsq,neg_nonpos.mpr ht,le_rfl⟩),rfl⟩,neg_neg t⟩
  · intro p
    refine ⟨neg (read p),?_,neg_zero⟩
    ext <;> simp [embed,uVec,neg,RimCollar.read]
  · intro p q e h
    exact neg_eq_zero.mpr ((U.rounding.rightWall p).mp
      (e.symm ▸ (S.rounding.rightWall q).mpr (neg_eq_zero.mp h)))

theorem free_positive (M : Model S.rounding.right U.rounding.right F)
    (N : Model U.rounding.right S.rounding.right G) (z : Rim k q) :
    0 < deriv (fun t : ℝ => (F (center z + t • vVec k q)).2.2.2) 0 := by
  have hs := S.rounding.pos.trans S.rounding.small
  have hu := U.rounding.pos.trans U.rounding.small
  refine M.axis N U.rounding.rightProduct.1.injective z
    ⟨line_mem ⟨0,le_rfl,hs⟩,le_rfl,le_rfl⟩ ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl,le_rfl⟩
    (vVec k q) (fun x => x.2.2.2) (by fun_prop) ?_ (fun p => p.2.property.2.2) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hu : ∀ᶠ t in 𝓝 (0:ℝ), t < U.rounding.radius).filter_mono
        nhdsWithin_le_nhds] with t ht h
    rw [axis_eq_v]
    exact ⟨⟨neg (z,⟨t,ht,h⟩),rfl⟩,rfl⟩
  · intro p
    have hsq : (p.2.val.1,0) ∈ square S.rounding.radius :=
      ⟨p.2.property.1.1,by simpa⟩
    refine ⟨(p.1,⟨_,hsq,p.2.property.2.1,le_rfl⟩),?_,rfl⟩
    ext <;> simp [embed,vVec]
  · intro p q e h
    exact (U.rounding.rightFree p).mp (e.symm ▸ (S.rounding.rightFree q).mpr h)


namespace PairChange
variable {r : ℝ}

def trans (A B : PairChange k q r) : PairChange k q r where
  L := A.L.trans B.L
  R := A.R.trans B.R
  smoothL := fun p m D f x hx => (A.smoothL p m D f x hx).trans
    (B.smoothL _ m D (A.L ∘ f) x rfl)
  smoothR := fun p m D f x hx => (A.smoothR p m D f x hx).trans
    (B.smoothR _ m D (A.R ∘ f) x rfl)
  suppL := by
    obtain ⟨K,hK,eK⟩ := A.suppL
    obtain ⟨J,hJ,eJ⟩ := B.suppL
    refine ⟨K ∪ J,hK.union hJ,fun p hp => ?_⟩
    rw [Homeomorph.trans_apply,eK _ (fun h => hp (.inl h)),eJ _ (fun h => hp (.inr h))]
  suppR := by
    obtain ⟨K,hK,eK⟩ := A.suppR
    obtain ⟨J,hJ,eJ⟩ := B.suppR
    refine ⟨K ∪ J,hK.union hJ,fun p hp => ?_⟩
    rw [Homeomorph.trans_apply,eK _ (fun h => hp (.inl h)),eJ _ (fun h => hp (.inr h))]
  wallR := fun p => (B.wallR _).trans (A.wallR p)
  freeR := fun p => (B.freeR _).trans (A.freeR p)
  agree := by
    intro p
    obtain ⟨t,ht,et⟩ := A.agree p
    obtain ⟨s,hs,es⟩ := B.agree t
    exact ⟨s,(congrArg B.L ht).trans hs,(congrArg B.R et).trans es⟩

def symm (A : PairChange k q r) : PairChange k q r where
  L := A.L.symm
  R := A.R.symm
  smoothL := by
    intro p m D f x _
    have h := A.smoothL _ m D (A.L.symm ∘ f) x rfl
    rw [show A.L ∘ A.L.symm ∘ f = f from funext fun y => A.L.apply_symm_apply _] at h
    exact h.symm
  smoothR := by
    intro p m D f x _
    have h := A.smoothR _ m D (A.R.symm ∘ f) x rfl
    rw [show A.R ∘ A.R.symm ∘ f = f from funext fun y => A.R.apply_symm_apply _] at h
    exact h.symm
  suppL := by
    obtain ⟨K,hK,eK⟩ := A.suppL
    exact ⟨K,hK,fun p hp => A.L.symm_apply_eq.mpr (eK p hp).symm⟩
  suppR := by
    obtain ⟨K,hK,eK⟩ := A.suppR
    exact ⟨K,hK,fun p hp => A.R.symm_apply_eq.mpr (eK p hp).symm⟩
  wallR := fun p => by simpa using (A.wallR (A.R.symm p)).symm
  freeR := fun p => by simpa using (A.freeR (A.R.symm p)).symm
  agree := by
    intro p
    let y := A.R.symm (neg p)
    have e : A.R y = neg p := A.R.apply_symm_apply _
    have h : y.2.val.1 = 0 := (A.wallR y).mp (by rw [e]; rfl)
    have hy : neg (RimCollar.read y) = y := Prod.ext rfl (Subtype.ext (Prod.ext h.symm rfl))
    obtain ⟨t,ht,et⟩ := A.agree (RimCollar.read y)
    rw [hy,e] at et
    have eq := neg_embedding.injective et
    subst t
    exact ⟨_, A.L.symm_apply_eq.mpr ht.symm,hy.symm⟩

end PairChange

open Surgery.Radial in
def blend (F : Space k q → Space k q) (t : ℝ) (x : Space k q) : Space k q :=
  let y := (1-t) • x + t • F x
  (normalizeV y.1, normalizeV y.2.1, y.2.2)

theorem blend_zero {D : Set Plane} (p : Rim k q × D) :
    blend F 0 (embed p) = embed p := by
  simp [blend,embed,Surgery.Radial.normalizeV_unit p.1.1.property,
    Surgery.Radial.normalizeV_unit p.1.2.property]

theorem blend_one {D : Set Plane} {x : Space k q} {p : Rim k q × D}
    (h : F x = embed p) : blend F 1 x = embed p := by
  simp [blend,h,embed,Surgery.Radial.normalizeV_unit p.1.1.property,
    Surgery.Radial.normalizeV_unit p.1.2.property]

def Tracks {D E : Set Plane} (hE : (0 : Plane) ∈ E)
    (A : (Rim k q × D) ≃ₜ (Rim k q × D)) (F : Space k q → Space k q) (s t : ℝ) : Prop :=
  ∀ z, ∀ᶠ p in 𝓝 (z,(⟨0,hE⟩ : E)), ∃ y,
    embed y = blend F s (embed p) ∧ embed (A y) = blend F t (embed p)

theorem Tracks.trans {D E : Set Plane} {h : (0:Plane) ∈ E}
    {A B : (Rim k q × D) ≃ₜ (Rim k q × D)} {s t u : ℝ}
    (ha : Tracks h A F s t) (hb : Tracks h B F t u) : Tracks h (A.trans B) F s u := by
  intro z
  filter_upwards [ha z,hb z] with p hp hq
  obtain ⟨y,ey,ea⟩ := hp
  obtain ⟨w,ew,eb⟩ := hq
  have := embed_inj (ew.trans ea.symm)
  subst w
  exact ⟨y,ey,eb⟩

theorem Tracks.symm {D E : Set Plane} {h : (0:Plane) ∈ E}
    {A : (Rim k q × D) ≃ₜ (Rim k q × D)} {s t : ℝ}
    (ha : Tracks h A F s t) : Tracks h A.symm F t s := by
  intro z
  filter_upwards [ha z] with p hp
  obtain ⟨y,ey,ea⟩ := hp
  exact ⟨A y,ea,by rw [A.symm_apply_apply,ey]⟩

def Step (F G : Space k q → Space k q) (r b : ℝ) (hb : 0 < b) (s t : ℝ) : Prop :=
  ∃ A : PairChange k q r,
    Tracks (E := leftHalf b) ⟨line_mem ⟨0,le_rfl,hb⟩,le_rfl⟩ A.L F s t ∧
    Tracks (E := quadrant b) ⟨line_mem ⟨0,le_rfl,hb⟩,le_rfl,le_rfl⟩ A.R G s t

theorem of_steps (M : Model S.rounding.left U.rounding.left F)
    (N : Model S.rounding.right U.rounding.right G)
    (step : ∀ s ∈ Icc (0:ℝ) 1, ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] s,
      Step F G S.rounding.radius U.rounding.radius
        (U.rounding.pos.trans U.rounding.small) s t) :
    ∃ C, Realizes S U C := by
  have hu := U.rounding.pos.trans U.rounding.small
  have h := isPreconnected_Icc.induction₂
    (Step F G S.rounding.radius U.rounding.radius hu) step
    (by
      rintro s t u _ _ _ ⟨A,ha,hb⟩ ⟨B,hc,hd⟩
      exact ⟨A.trans B,ha.trans hc,hb.trans hd⟩)
    (by
      rintro s t _ _ ⟨A,ha,hb⟩
      exact ⟨A.symm,ha.symm,hb.symm⟩)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  obtain ⟨A,hl,hr⟩ := h
  refine ⟨A,fun z => ?_,fun z => ?_⟩
  · filter_upwards [hl z,M.law z ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl⟩] with p hp hm
    obtain ⟨y,ey,ea⟩ := hp
    obtain ⟨q,eq,he⟩ := hm
    intro h
    have hy : y = (p.1,⟨p.2.val,h⟩) := embed_inj (ey.trans (blend_zero p))
    have hq : q = leftMap S U p := S.rounding.leftProduct.1.injective
      (he.trans (transition_spec (j := U.rounding.left) ⟨_,he⟩).symm)
    rw [← hy,← hq]
    exact embed_inj (ea.trans (blend_one eq))
  · filter_upwards [hr z,N.law z ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl,le_rfl⟩] with p hp hm
    obtain ⟨y,ey,ea⟩ := hp
    obtain ⟨q,eq,he⟩ := hm
    intro h
    have hy : y = (p.1,⟨p.2.val,h⟩) := embed_inj (ey.trans (blend_zero p))
    have hq : q = rightMap S U p := S.rounding.rightProduct.1.injective
      (he.trans (transition_spec (j := U.rounding.right) ⟨_,he⟩).symm)
    rw [← hy,← hq]
    exact embed_inj (ea.trans (blend_one eq))

theorem blend_wall (M : Model S.rounding.left U.rounding.left F)
    (N : Model S.rounding.right U.rounding.right G) (z : Rim k q) :
    ∀ᶠ p in 𝓝 (origin (U.rounding.pos.trans U.rounding.small) z),
      ∀ t, blend F t (embed (pos p)) = blend G t (embed (neg p)) := by
  have hu := U.rounding.pos.trans U.rounding.small
  have h : foot U (origin hu z) ∈ range (foot S) :=
    ⟨origin (S.rounding.pos.trans S.rounding.small) z,
      (foot_zero S z).trans (foot_zero U z).symm⟩
  have cp : Continuous (@pos k q U.rounding.radius) := by unfold pos; fun_prop
  have cn : Continuous (@neg k q U.rounding.radius) := neg_embedding.continuous
  filter_upwards [(cp.continuousAt (x := origin hu z)).eventually
    (M.law z ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl⟩),
    (cn.continuousAt (x := origin hu z)).eventually
    (N.law z ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl,le_rfl⟩),
    ((foot_product S).1.isOpen_range.preimage (foot_product U).1.continuous).mem_nhds h]
    with p hl hr hp
  obtain ⟨x,ex,hx⟩ := hl
  obtain ⟨y,ey,hy⟩ := hr
  have lx : x = pos (wallMap S U p) := (S.rounding.leftProduct.1.injective
    (hx.trans (transition_spec (j := U.rounding.left)
      (fallback := fun p => pos (origin (S.rounding.pos.trans S.rounding.small) p.1))
      ⟨_,hx⟩).symm)).trans (common_wall S U p hp).1
  have ry : y = neg (wallMap S U p) := (S.rounding.rightProduct.1.injective
    (hy.trans (transition_spec (j := U.rounding.right)
      (fallback := fun p => neg (origin (S.rounding.pos.trans S.rounding.small) p.1))
      ⟨_,hy⟩).symm)).trans (common_wall S U p hp).2
  intro t
  unfold blend
  rw [ex,ey,lx,ry]
  rfl

open Surgery.Radial

def project (x : Space k q) : Space k q :=
  (normalizeV x.1,normalizeV x.2.1,x.2.2)

/-- Preserve both sphere radii, so the transverse derivatives in the extra
ambient radial directions are identities. -/
def thick (F : Space k q → Space k q) (t : ℝ) (x : Space k q) : Space k q :=
  let y := blend F t (project x)
  (‖x.1‖ • y.1,‖x.2.1‖ • y.2.1,y.2.2)

theorem thick_embed {D : Set Plane} (p : Rim k q × D) (t : ℝ) :
    thick F t (embed p) = blend F t (embed p) := by
  have e : project (embed p) = embed p := by
    simp [project,embed,normalizeV_unit p.1.1.property,normalizeV_unit p.1.2.property]
  simp [thick,e,show ‖(embed p).1‖ = 1 from p.1.1.property,
    show ‖(embed p).2.1‖ = 1 from p.1.2.property]

def good (x : Space k q) : Prop := x.1 ≠ 0 ∧ x.2.1 ≠ 0

theorem center_good (z : Rim k q) : good (center z) :=
  ⟨norm_ne_zero_iff.mp (by rw [show ‖(center z).1‖ = 1 from z.1.property]; exact one_ne_zero),
   norm_ne_zero_iff.mp (by rw [show ‖(center z).2.1‖ = 1 from z.2.property]; exact one_ne_zero)⟩

theorem good_open : IsOpen {x : Space k q | good x} :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const)

theorem project_center (z : Rim k q) : project (center z) = center z := by
  simp [project,center,normalizeV_unit z.1.property,normalizeV_unit z.2.property]

theorem thick_fixed (h : ∀ z, F (center z) = center z) (t : ℝ)
    (x : Space k q) (hx : good x) (he : x.2.2 = 0) : thick F t x = x := by
  let z : Rim k q := (⟨_,normalizeV_norm hx.1⟩,⟨_,normalizeV_norm hx.2⟩)
  have eq : project x = center z := Prod.ext rfl (Prod.ext rfl he)
  have hb : blend F t (project x) = center z := by
    unfold blend
    rw [eq,h,← add_smul,sub_add_cancel,one_smul]
    exact project_center z
  unfold thick
  rw [hb]
  change (‖x.1‖ • normalizeV x.1,‖x.2.1‖ • normalizeV x.2.1,(0 : Plane)) = x
  simp [normalizeV,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx.1),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx.2),← he]

def raw (F : Space k q → Space k q) (p : ℝ × Space k q) :=
  (1-p.1) • project p.2 + p.1 • F (project p.2)

def domain (F : Space k q → Space k q) :=
  {p : ℝ × Space k q | good p.2 ∧ good (raw F p)}

theorem project_smooth : ContDiffOn ℝ ∞ (@project k q) {x | good x} := by
  have hn {m : ℕ} {f : Space k q → V m} (hf : ContDiff ℝ ∞ f)
      (he : ∀ x : Space k q, good x → f x ≠ 0) :
      ContDiffOn ℝ ∞ (fun x => normalizeV (f x)) {x | good x} :=
    ((hf.contDiffOn.norm ℝ he).inv (fun x hx => norm_ne_zero_iff.mpr (he x hx))).smul hf.contDiffOn
  exact (hn contDiff_fst (fun _ h => h.1)).prodMk
    ((hn (contDiff_fst.comp contDiff_snd) (fun _ h => h.2)).prodMk
      (contDiff_snd.comp contDiff_snd).contDiffOn)

theorem raw_smooth (hf : ContDiff ℝ ∞ F) :
    ContDiffOn ℝ ∞ (raw F) {p | good p.2} := by
  have hp := (project_smooth (k := k) (q := q)).comp
    (contDiff_snd (E := ℝ)).contDiffOn (s := {p : ℝ × Space k q | good p.2}) (fun _ h => h)
  exact ((contDiffOn_const.sub contDiffOn_fst).smul hp).add
    (contDiffOn_fst.smul (hf.comp_contDiffOn hp))

theorem domain_open (hf : ContDiff ℝ ∞ F) : IsOpen (domain F) :=
  (raw_smooth hf).continuousOn.isOpen_inter_preimage
    (good_open.preimage continuous_snd) good_open

theorem domain_center (h : ∀ z, F (center z) = center z) (t : ℝ) (z : Rim k q) :
    (t,center z) ∈ domain F := by
  refine ⟨center_good z,?_⟩
  simp only [raw,project_center,h,← add_smul,sub_add_cancel,one_smul]
  exact center_good z

theorem thick_smooth (hf : ContDiff ℝ ∞ F) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space k q => thick F p.1 p.2) (domain F) := by
  have hp := project_smooth.comp ((raw_smooth hf).mono
    (show domain F ⊆ {p | good p.2} from fun _ h => h.1)) (fun _ h => h.2)
  have a : ContDiffOn ℝ ∞ (fun p : ℝ × Space k q => p.2.1) (domain F) := by fun_prop
  have b : ContDiffOn ℝ ∞ (fun p : ℝ × Space k q => p.2.2.1) (domain F) := by fun_prop
  exact ((a.norm ℝ (fun _ h => h.1.1)).smul hp.fst).prodMk
    (((b.norm ℝ (fun _ h => h.1.2)).smul hp.snd.fst).prodMk hp.snd.snd)

theorem triangular {D : Space k q →L[ℝ] Space k q}
    (tan : ∀ x, x.2.2 = 0 → D x = x)
    (du : 0 < (D (uVec k q)).2.2.1) (dv : 0 < (D (vVec k q)).2.2.2)
    (cross : (D (vVec k q)).2.2.1 = 0) : Injective D := by
  apply (injective_iff_map_eq_zero D).mpr
  intro x hx
  let y : Space k q := (x.1,x.2.1,0)
  have e : y + x.2.2.1 • uVec k q + x.2.2.2 • vVec k q = x := by
    ext <;> simp [y,uVec,vVec]
  have d := (congrArg D e).trans hx
  rw [map_add,map_add,map_smul,map_smul,tan y rfl] at d
  have u := congrArg (fun a => a.2.2.1) d
  simp [y,cross,du.ne'] at u
  have v := congrArg (fun a => a.2.2.2) d
  simp [y,u,dv.ne'] at v
  exact (tan x (Prod.ext u v)).symm.trans hx

theorem thick_diff (hf : ContDiff ℝ ∞ F) (h : ∀ z, F (center z) = center z)
    (t : ℝ) (z : Rim k q) : DifferentiableAt ℝ (thick F t) (center z) := by
  have hd := (thick_smooth hf).contDiffAt
    ((domain_open hf).mem_nhds (domain_center h t z))
  exact (hd.differentiableAt (by simp)).comp (center z)
    (differentiableAt_const t |>.prodMk differentiableAt_id)

theorem thick_tangent (hf : ContDiff ℝ ∞ F) (h : ∀ z, F (center z) = center z)
    (t : ℝ) (z : Rim k q) (x : Space k q) (hx : x.2.2 = 0) :
    fderiv ℝ (thick F t) (center z) x = x := by
  let r := fun s : ℝ => center z + s • x
  have hr : HasDerivAt r x 0 := by
    simpa [r] using! ((hasDerivAt_id' (0:ℝ)).smul_const x).const_add (center z)
  have er : r 0 = center z := by simp [r]
  have dg := (thick_diff hf h t z).hasFDerivAt
  rw [← er] at dg
  have d := dg.comp_hasDerivAt (0:ℝ) hr
  rw [er] at d
  apply d.unique
  apply hr.congr_of_eventuallyEq
  filter_upwards [hr.continuousAt.preimage_mem_nhds (good_open.mem_nhds
    (show good (r 0) from er.symm ▸ center_good z))] with s hs
  exact thick_fixed h t _ hs (by simp [r,center,hx])

def normalU (k q : ℕ) : Space k q →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (V q) Plane).comp (ContinuousLinearMap.snd ℝ _ _))

def normalV (k q : ℕ) : Space k q →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ (V q) Plane).comp (ContinuousLinearMap.snd ℝ _ _))

theorem axial_deriv (π : Space k q →L[ℝ] ℝ) (x : Space k q) (z : Rim k q)
    (h : DifferentiableAt ℝ F (center z)) :
    HasDerivAt (fun s : ℝ => π (F (center z + s • x)))
      (π (fderiv ℝ F (center z) x)) 0 := by
  let r := fun s : ℝ => center z + s • x
  have hr : HasDerivAt r x 0 := by
    simpa [r] using! ((hasDerivAt_id' (0:ℝ)).smul_const x).const_add (center z)
  have er : r 0 = center z := by simp [r]
  rw [← er] at h
  have d := π.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.hasFDerivAt.comp_hasDerivAt (0:ℝ) hr)
  rw [er] at d
  exact d

theorem thick_axis (hf : ContDiff ℝ ∞ F) (h : ∀ z, F (center z) = center z)
    (t : ℝ) (z : Rim k q) (x : Space k q) (a : x.1 = 0) (b : x.2.1 = 0)
    (π : Space k q →L[ℝ] ℝ) (eπ : ∀ y y', y.2.2 = y'.2.2 → π y = π y') :
    π (fderiv ℝ (thick F t) (center z) x) =
      (1-t) * π x + t * π (fderiv ℝ F (center z) x) := by
  have d := axial_deriv π x z (thick_diff hf h t z)
  have di := axial_deriv π x z (F := id) differentiableAt_id
  have df := axial_deriv π x z (hf.differentiable (by simp) _)
  have d' := (di.const_mul (1-t)).add (df.const_mul t)
  rw [fderiv_id, ContinuousLinearMap.id_apply] at d'
  apply d.unique
  apply d'.congr_of_eventuallyEq
  filter_upwards with s
  let y := center z + s • x
  have e : project y = y := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
    simp [project,y,center,a,b,normalizeV_unit z.1.property,normalizeV_unit z.2.property]
  change π (thick F t y) = (1-t) * π y + t * π (F y)
  rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add]
  apply eπ
  unfold thick blend
  rw [e]

theorem thick_inj (hf : ContDiff ℝ ∞ F) (h : ∀ z, F (center z) = center z)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : Rim k q)
    (hu : 0 < (fderiv ℝ F (center z) (uVec k q)).2.2.1)
    (hv : 0 < (fderiv ℝ F (center z) (vVec k q)).2.2.2)
    (hc : (fderiv ℝ F (center z) (vVec k q)).2.2.1 = 0) :
    Injective (fderiv ℝ (thick F t) (center z)) := by
  have pos {a : ℝ} (ha : 0 < a) : 0 < (1-t) * 1 + t * a := by
    rcases ht.1.eq_or_lt with e | p
    · simp [← e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) zero_le_one) (mul_pos p ha)
  apply triangular (thick_tangent hf h t z)
  · change 0 < normalU k q _
    rw [thick_axis hf h t z _ rfl rfl _ (fun _ _ e => congrArg Prod.fst e)]
    exact pos hu
  · change 0 < normalV k q _
    rw [thick_axis hf h t z _ rfl rfl _ (fun _ _ e => congrArg Prod.snd e)]
    exact pos hv
  · change normalU k q _ = 0
    rw [thick_axis hf h t z _ rfl rfl _ (fun _ _ e => congrArg Prod.fst e)]
    change (1-t) * 0 + t * (fderiv ℝ F (center z) (vVec k q)).2.2.1 = 0
    simp [hc]

theorem wall_ray (M : Model S.rounding.left U.rounding.left F)
    (N : Model S.rounding.right U.rounding.right G) (z : Rim k q) :
    ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, F (center z + t • vVec k q) = G (center z + t • vVec k q) ∧
      (F (center z + t • vVec k q)).2.2.1 = 0 := by
  have hu := U.rounding.pos.trans U.rounding.small
  let r := fun t : ℝ => center z + t • vVec k q
  have cr : Tendsto r (𝓝[Ici (0:ℝ)] 0) (𝓝 (center z)) := by
    have h : Continuous r := by unfold r; fun_prop
    simpa [r] using (h.continuousWithinAt (s := Ici 0) (x := 0)).tendsto
  have e := M.eventually z ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl⟩
    (P := fun x => ∀ p, x = embed p → ∃ q, F x = embed q ∧ S.rounding.left q = U.rounding.left p)
    (by
      filter_upwards [M.law z ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl⟩] with y hy
      intro p hp
      rwa [← embed_inj hp])
  have d := N.eventually z ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl,le_rfl⟩
    (P := fun x => ∀ p, x = embed p → ∃ q, G x = embed q ∧ S.rounding.right q = U.rounding.right p)
    (by
      filter_upwards [N.law z ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl,le_rfl⟩] with y hy
      intro p hp
      rwa [← embed_inj hp])
  filter_upwards [self_mem_nhdsWithin,cr.eventually e,cr.eventually d,
    (gt_mem_nhds hu : ∀ᶠ t in 𝓝 (0:ℝ), t < U.rounding.radius).filter_mono
      nhdsWithin_le_nhds] with t ht he hd h
  let w : Base k q U.rounding.radius := (z,⟨t,ht,h⟩)
  have l : r t = embed (pos w) := axis_eq_v z t
  have b : r t = embed (neg w) := axis_eq_v z t
  obtain ⟨p,ep,hp⟩ := he ⟨_,l.symm⟩ _ l
  obtain ⟨q,eq,hq⟩ := hd ⟨_,b.symm⟩ _ b
  have hz : foot U w ∈ range (foot S) :=
    (left_range S _).mp ⟨p,hp.trans (foot_left U w).symm⟩
  have ez : foot S (wallMap S U w) = foot U w := transition_spec hz
  have a1 : p = pos (wallMap S U w) := S.rounding.leftProduct.1.injective (by
    rw [hp,← foot_left S,ez,foot_left U])
  have a2 : q = neg (wallMap S U w) := S.rounding.rightProduct.1.injective (by
    rw [hq,← foot_right S,ez,foot_right U])
  change F (r t) = G (r t) ∧ (F (r t)).2.2.1 = 0
  rw [ep,eq,a1,a2]
  exact ⟨rfl,rfl⟩

theorem both_injective {F' G' : Space k q → Space k q}
    (M : Model S.rounding.left U.rounding.left F)
    (M' : Model U.rounding.left S.rounding.left F')
    (N : Model S.rounding.right U.rounding.right G)
    (N' : Model U.rounding.right S.rounding.right G')
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : Rim k q) :
    Injective (fderiv ℝ (thick F t) (center z)) ∧
      Injective (fderiv ℝ (thick G t) (center z)) := by
  have df := M.smooth.differentiable (by simp) (center z)
  have dg := N.smooth.differentiable (by simp) (center z)
  have a := axial_deriv (normalU k q) (uVec k q) z df
  have b := axial_deriv (-normalU k q) (-uVec k q) z dg
  have c := axial_deriv (normalV k q) (vVec k q) z dg
  have u := left_positive M M' z
  have v := right_positive N N' z
  have w := free_positive N N' z
  have ha := u.trans_eq a.deriv
  have hb := v.trans_eq b.deriv
  have hc := w.trans_eq c.deriv
  simp only [neg_apply,map_neg,neg_neg] at hb
  have h := wall_ray M N z
  have cz (H : Space k q → Space k q) (d : DifferentiableAt ℝ H (center z))
      (he : ∀ᶠ s in 𝓝[Ici (0:ℝ)] 0, (H (center z + s • vVec k q)).2.2.1 = 0) :
      (fderiv ℝ H (center z) (vVec k q)).2.2.1 = 0 := by
    have dd := (axial_deriv (normalU k q) (vVec k q) z d).hasDerivWithinAt
      (s := Ici (0:ℝ))
    have d0 := dd.congr_of_eventuallyEq_of_mem (f₁ := fun _ => (0:ℝ))
      (he.mono fun _ e => e.symm) self_mem_Ici
    exact (uniqueDiffWithinAt_Ici _).eq_deriv _ d0 (hasDerivWithinAt_const _ _ _)
  have cv := (axial_deriv (normalV k q) (vVec k q) z df).hasDerivWithinAt
    (s := Ici (0:ℝ))
  have e := (uniqueDiffWithinAt_Ici _).eq_deriv _ cv
    (c.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
      (h.mono fun _ hh => congrArg (normalV k q) hh.1) self_mem_Ici)
  exact ⟨thick_inj M.smooth M.fixed t ht z ha (hc.trans_eq e.symm)
    (cz F df (h.mono fun _ hh => hh.2)), thick_inj N.smooth N.fixed t ht z hb hc
    (cz G dg (h.mono fun _ hh => hh.1 ▸ hh.2))⟩

open CollarComparison

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Assemble the local inverse functions near a compact injectivity set.
The same ambient inverse works on overlapping patches of the rim. -/
theorem compact_inverse {K : Set E} (hk : IsCompact K) {f : E → E}
    (hi : InjOn f K) (hf : ∀ x ∈ K, Nice f x)
    (hd : ∀ x ∈ K, Injective (fderiv ℝ f x)) :
    ∃ g : E → E, ∀ x ∈ K, Nice g (f x) ∧
      (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  have patch (x) (hx : x ∈ K) :
      ∃ j : OpenPartialHomeomorph E E, x ∈ j.source ∧ (j : E → E) = f ∧
        ContDiffOn ℝ ∞ j.symm j.target := by
    obtain ⟨U,ho,hu,h⟩ := hf x hx
    exact smoothInverse ho h hu (hd x hx)
  obtain ⟨V,vo,kv,hv⟩ := hi.exists_isOpen_superset hk
    (fun x hx => (hf x hx).diff.continuousAt) (by
      intro x hx
      obtain ⟨j,hj,eq,_⟩ := patch x hx
      exact ⟨_,j.open_source.mem_nhds hj,eq ▸ j.injOn⟩)
  let g := invFunOn f V
  have left (x) (hx : x ∈ V) : g (f x) = x :=
    hv (invFunOn_apply_mem hx) hx (invFunOn_apply_eq hx)
  refine ⟨g,fun x hx => ?_⟩
  obtain ⟨j,hj,eq,sm⟩ := patch x hx
  have hm : f x ∈ j.target := eq ▸ j.map_source hj
  have ex : j.symm (f x) = x := by rw [← eq,j.left_inv hj]
  have ev : ∀ᶠ y in 𝓝 (f x), y ∈ j.target ∧ j.symm y ∈ V :=
    (j.open_target.eventually_mem hm).and
      ((j.symm.continuousAt hm).eventually (vo.eventually_mem (ex.symm ▸ kv hx)))
  obtain ⟨U,sub,uo,hu⟩ := mem_nhds_iff.mp ev
  have e (y) (hy : y ∈ U) : f (j.symm y) = y := by rw [← eq,j.right_inv (sub hy).1]
  have eg : EqOn g j.symm U := fun y hy => by
    simpa only [e y hy] using left _ (sub hy).2
  refine ⟨⟨U,uo,hu,(sm.mono fun y hy => (sub hy).1).congr eg⟩,
    (vo.eventually_mem (kv hx)).mono left,?_⟩
  filter_upwards [uo.mem_nhds hu] with y hy
  rw [eg hy,e y hy]

end

theorem rim_compact (k q : ℕ) : IsCompact (range (@center k q)) := by
  have cs (l : ℕ) : CompactSpace (HandleData.Sphere l) :=
    isCompact_iff_compactSpace.mp (by
      simpa [Metric.sphere] using! isCompact_sphere (0 : V l) 1)
  let := cs k
  let := cs q
  exact isCompact_range (by unfold center; fun_prop)

theorem thick_inverse (hf : ContDiff ℝ ∞ F) (h : ∀ z, F (center z) = center z)
    (t : ℝ) (hd : ∀ z, Injective (fderiv ℝ (thick F t) (center z))) :
    ∃ g : Space k q → Space k q, ∀ z, Nice g (center z) ∧
      (∀ᶠ y in 𝓝 (center z), g (thick F t y) = y) ∧
      ∀ᶠ y in 𝓝 (center z), thick F t (g y) = y := by
  have fix (z) : thick F t (center z) = center z := thick_fixed h t _ (center_good z) rfl
  have hi : InjOn (thick F t) (range center) := by
    rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩ e
    rwa [fix,fix] at e
  obtain ⟨g,hg⟩ := compact_inverse (rim_compact k q) hi (by
    rintro _ ⟨z,rfl⟩
    have hn : Nice (fun p : ℝ × Space k q => thick F p.1 p.2) (t,center z) :=
      ⟨_,domain_open hf,domain_center h t z,thick_smooth hf⟩
    exact hn.comp (Nice.of_global (f := fun x => (t,x)) (by fun_prop)))
    (by rintro _ ⟨z,rfl⟩; exact hd z)
  exact ⟨g,fun z => by simpa only [fix] using hg _ (mem_range_self z)⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local homeomorphism carrying the closed sector into itself and
its boundary into the boundary also has a sector-preserving inverse.
Convexity gives connectedness of the strict sector inside each ball. -/
theorem sector_inverse {O C : Set E} (op : IsOpen O) (cv : Convex ℝ O)
    (cl : closure O = C) {x : E} (hx : x ∈ C)
    {f g : E → E} (fx : f x = x) (cf : ContinuousAt f x)
    (cg : ∀ᶠ y in 𝓝 x, ContinuousAt g y)
    (l : ∀ᶠ y in 𝓝 x, g (f y) = y) (r : ∀ᶠ y in 𝓝 x, f (g y) = y)
    (pres : ∀ᶠ y in 𝓝 x, y ∈ C → (f y ∈ O ↔ y ∈ O)) :
    ∀ᶠ y in 𝓝 x, y ∈ C → g y ∈ C := by
  have sub : O ⊆ C := cl ▸ subset_closure
  have gx : g x = x := by simpa only [fx] using l.self_of_nhds
  have ct : Tendsto g (𝓝 x) (𝓝 x) := by simpa only [gx] using cg.self_of_nhds.tendsto
  obtain ⟨b,hb,h⟩ := Metric.mem_nhds_iff.mp (cg.and (r.and (ct.eventually pres)))
  let V := Metric.ball x b
  let U := V ∩ g ⁻¹' O
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy =>
    inter_mem (Metric.isOpen_ball.mem_nhds hy.1)
      ((h hy.1).1.preimage_mem_nhds (op.mem_nhds hy.2))
  have cx : x ∈ closure O := cl.symm ▸ hx
  have meet : ((V ∩ O) ∩ U).Nonempty := by
    have fv : ∀ᶠ y in 𝓝 x, f y ∈ V :=
      cf.eventually (Metric.isOpen_ball.eventually_mem (fx.symm ▸ Metric.mem_ball_self hb))
    obtain ⟨y,hy,hv,hl,hp⟩ :=
      ((mem_closure_iff_frequently.mp cx).and_eventually (fv.and (l.and pres))).exists
    exact ⟨f y,⟨hv,(hp (sub hy)).mpr hy⟩,hv,show g (f y) ∈ O by rwa [hl]⟩
  have gu : V ∩ O ⊆ U := by
    apply ((convex_ball x b).inter cv).isPreconnected.subset_of_closure_inter_subset ho meet
    rintro y ⟨hy,hv,yo⟩
    obtain ⟨cy,ry,py⟩ := h hv
    have gy : g y ∈ C := by
      rw [← cl]
      exact closure_mono (image_subset_iff.mpr (show U ⊆ g ⁻¹' O from inter_subset_right))
        (mem_closure_image cy hy)
    exact ⟨hv,(py gy).mp (by rwa [ry])⟩
  filter_upwards [Metric.ball_mem_nhds x hb] with y hy hc
  have cy : y ∈ closure O := cl.symm ▸ hc
  have cy' : y ∈ closure (V ∩ O) := mem_closure_iff_frequently.mpr
    ((mem_closure_iff_frequently.mp cy).and_eventually
      (Metric.isOpen_ball.eventually_mem hy) |>.mono fun _ e => e.symm)
  rw [← cl]
  exact closure_mono (image_subset_iff.mpr (show V ∩ O ⊆ g ⁻¹' O from fun _ hm => (gu hm).2))
    (mem_closure_image (h hy).1 cy')
end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Turn a smooth family with a common compact support and identity
initial slice into ambient diffeomorphisms for nearby times. -/
theorem ambient_step {K : Set E} (hk : IsCompact K) {s : ℝ} {f : ℝ → E → E}
    (fix : ∀ t x, x ∉ K → f t x = x) (hs : ∀ x, f s x = x)
    (hf : ∀ x ∈ K, Nice (fun p : ℝ × E => f p.1 p.2) (s,x)) :
    ∀ᶠ t in 𝓝 s, ∃ A : E ≃ₜ E, (A : E → E) = f t ∧
      ContDiff ℝ ∞ (A : E → E) ∧ ContDiff ℝ ∞ (A.symm : E → E) := by
  let T := fun p : ℝ × E => (p.1,f p.1 p.2)
  let L := ({s} : Set ℝ) ×ˢ K
  have ts (x) : T (s,x) = (s,x) := Prod.ext rfl (hs x)
  have hi : InjOn T L := by
    rintro ⟨u,x⟩ ⟨hu,_⟩ ⟨v,y⟩ ⟨hv,_⟩
    obtain rfl : u = s := hu
    obtain rfl : v = u := hv
    rw [ts,ts]
    exact id
  have sm : ∀ p ∈ L, Nice T p := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    have e : u = s := hu
    subst u
    exact (Nice.of_global contDiff_fst).pair (hf x hx)
  have di : ∀ p ∈ L, Injective (fderiv ℝ T p) := by
    rintro ⟨u,x⟩ ⟨hu,hx⟩
    have e : u = s := hu
    subst u
    have hd := (hf x hx).diff.hasFDerivAt
    have eq := (hd.comp x (hasFDerivAt_prodMk_right s x)).unique
      ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq (Eventually.of_forall hs))
    unfold T
    rw [(hasFDerivAt_fst.prodMk hd).fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,y⟩ h
    have ha : a = 0 := congrArg Prod.fst h
    subst a
    exact Prod.ext rfl ((DFunLike.congr_fun eq y).symm.trans (congrArg Prod.snd h))
  obtain ⟨g,hg⟩ := compact_inverse (isCompact_singleton.prod hk) hi sm di
  have ev : ∀ᶠ t in 𝓝 s, ∀ x ∈ K, Nice (f t) x ∧
      (∀ᶠ y in 𝓝 x, (g (t,f t y)).2 = y) ∧ Nice (fun y => (g (t,y)).2) x ∧
      (∀ᶠ y in 𝓝 x, f t (g (t,y)).2 = y) ∧ (g (t,f t (f t x))).2 = f t x := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    have hg' := hg (s,x) ⟨rfl,hx⟩
    rw [ts] at hg'
    have et : Tendsto T (𝓝 (s,x)) (𝓝 (s,x)) := by
      simpa only [ts] using (sm (s,x) ⟨rfl,hx⟩).diff.continuousAt.tendsto
    filter_upwards [(hf x hx).near,hg'.1.near,eventually_eventually_nhds.mpr hg'.2.1,
      eventually_eventually_nhds.mpr hg'.2.2,et.eventually hg'.2.1] with p hp hn hl hr he
    have inc : Nice (fun y : E => (p.1,y)) p.2 := Nice.of_global (by fun_prop)
    have ci := inc.diff.continuousAt
    have hsli := hp.comp (f := fun y : E => (p.1,y)) (x := p.2) inc
    refine ⟨hsli,?_,(Nice.of_global contDiff_snd).comp (hn.comp inc),?_,congrArg Prod.snd he⟩
    · exact (ci.eventually hl).mono fun y hy => congrArg Prod.snd hy
    · filter_upwards [ci.eventually hr] with y hy
      have a := congrArg Prod.fst hy
      change (g (p.1,y)).1 = p.1 at a
      have b : f (g (p.1,y)).1 (g (p.1,y)).2 = y := congrArg Prod.snd hy
      rwa [a] at b
  filter_upwards [ev] with t ht
  have sur : Surjective (f t) := by
    intro x
    by_cases h : x ∈ K
    · exact ⟨_,(ht x h).2.2.2.1.self_of_nhds⟩
    exact ⟨_,fix t x h⟩
  have both (x y) (hx : x ∈ K) (e : f t x = f t y) : x = y := by
    have ex := (ht x hx).2.1.self_of_nhds
    by_cases hy : y ∈ K
    · exact ex.symm.trans
        ((congrArg (fun w => (g (t,w)).2) e).trans (ht y hy).2.1.self_of_nhds)
    · have h := (ht x hx).2.2.2.2
      rw [e,fix t y hy,fix t y hy] at h
      rw [e,fix t y hy] at ex
      exact ex.symm.trans h
  have inj : Injective (f t) := by
    intro x y e
    by_cases hx : x ∈ K
    · exact both x y hx e
    by_cases hy : y ∈ K
    · exact (both y x hy e.symm).symm
    rwa [fix t x hx,fix t y hy] at e
  let A := Equiv.ofBijective (f t) ⟨inj,sur⟩
  have cd : ContDiff ℝ ∞ (f t) ∧ ContDiff ℝ ∞ (A.symm : E → E) := by
    rw [contDiff_iff_contDiffAt,contDiff_iff_contDiffAt,← forall_and]
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨⟨U,ho,hu,du⟩,_,⟨V,vo,hv,dv⟩,hr,_⟩ := ht x hx
      refine ⟨du.contDiffAt (ho.mem_nhds hu),(dv.contDiffAt (vo.mem_nhds hv)).congr_of_eventuallyEq ?_⟩
      filter_upwards [hr] with y hy
      exact inj ((A.apply_symm_apply y).trans hy.symm)
    · have e : f t =ᶠ[𝓝 x] id := (hk.isClosed.isOpen_compl.eventually_mem hx).mono (fix t)
      refine ⟨contDiffAt_id.congr_of_eventuallyEq e,contDiffAt_id.congr_of_eventuallyEq ?_⟩
      filter_upwards [e] with y hy
      exact inj ((A.apply_symm_apply y).trans hy.symm)
  exact ⟨⟨A,cd.1.continuous,cd.2.continuous⟩,rfl,cd⟩
end
/-- Two inward coordinates, repeating the first on a single half-space. -/
structure Sector (k q : ℕ) where
  u : Space k q →L[ℝ] ℝ
  v : Space k q →L[ℝ] ℝ
  inside : ∃ x, 0 < u x ∧ 0 < v x

def oldSide (k q : ℕ) : Sector k q :=
  ⟨normalU k q,normalU k q,uVec k q,one_pos,one_pos⟩

def blockSide (k q : ℕ) : Sector k q :=
  ⟨-normalU k q,normalV k q,(0,0,-1,1),by change 0 < -(-1:ℝ); norm_num,one_pos⟩

namespace Sector
variable (D : Sector k q)

def closed : Set (Space k q) := {x | 0 ≤ D.u x ∧ 0 ≤ D.v x}
def strict : Set (Space k q) := {x | 0 < D.u x ∧ 0 < D.v x}

theorem op : IsOpen D.strict :=
  (isOpen_lt continuous_const D.u.continuous).inter (isOpen_lt continuous_const D.v.continuous)

theorem cv : Convex ℝ D.strict :=
  (convex_halfSpace_gt D.u.isLinear 0).inter (convex_halfSpace_gt D.v.isLinear 0)

theorem cl : closure D.strict = D.closed := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ h => ⟨h.1.le,h.2.le⟩)
      ((isClosed_le continuous_const D.u.continuous).inter
        (isClosed_le continuous_const D.v.continuous))
  intro x hx
  obtain ⟨w,hw,hv⟩ := D.inside
  have c : Tendsto (fun t : ℝ => x + t • w) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • w) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  apply mem_closure_of_tendsto c
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [strict,mem_ofPred_eq,map_add,map_smul,smul_eq_mul]
  exact ⟨add_pos_of_nonneg_of_pos hx.1 (mul_pos ht hw),
    add_pos_of_nonneg_of_pos hx.2 (mul_pos ht hv)⟩

structure Same (x y : Space k q) : Prop where
  mem : y ∈ D.closed
  first : ‖y.1‖ = ‖x.1‖
  second : ‖y.2.1‖ = ‖x.2.1‖
  ueq : D.u y = 0 ↔ D.u x = 0
  veq : D.v y = 0 ↔ D.v x = 0

variable {D} {x y w : Space k q}
theorem Same.refl (h : x ∈ D.closed) : D.Same x x := ⟨h,rfl,rfl,Iff.rfl,Iff.rfl⟩

theorem Same.trans (h : D.Same x y) (l : D.Same y w) : D.Same x w :=
  ⟨l.mem,l.first.trans h.first,l.second.trans h.second,l.ueq.trans h.ueq,l.veq.trans h.veq⟩

theorem Same.symm (h : D.Same x y) (hx : x ∈ D.closed) : D.Same y x :=
  ⟨hx,h.first.symm,h.second.symm,h.ueq.symm,h.veq.symm⟩

theorem Same.strict_iff (h : D.Same x y) (hx : x ∈ D.closed) :
    y ∈ D.strict ↔ x ∈ D.strict := by
  change 0 < D.u y ∧ 0 < D.v y ↔ 0 < D.u x ∧ 0 < D.v x
  rw [lt_iff_le_and_ne,lt_iff_le_and_ne,lt_iff_le_and_ne,lt_iff_le_and_ne]
  simp only [hx.1,hx.2,h.mem.1,h.mem.2,true_and,Ne,eq_comm (a := (0:ℝ)),h.ueq,h.veq]

theorem preimage {A : Space k q ≃ₜ Space k q}
    (hp : ∀ x ∈ D.closed, D.Same x (A x)) (fix : ∃ x ∈ D.strict, A x = x) :
    ∀ y ∈ D.closed, A.symm y ∈ D.closed := by
  have sub : D.strict ⊆ D.closed := fun _ h => ⟨h.1.le,h.2.le⟩
  obtain ⟨x,hx,ex⟩ := fix
  have o := D.op.preimage A.symm.continuous
  have g : D.strict ⊆ A.symm ⁻¹' D.strict := by
    apply D.cv.isPreconnected.subset_of_closure_inter_subset o
    · exact ⟨x,hx,show A.symm x ∈ D.strict by rwa [A.symm_apply_eq.mpr ex.symm]⟩
    rintro y ⟨hy,ey⟩
    have gy := A.symm.continuous.closure_preimage_subset D.strict hy
    change A.symm y ∈ closure D.strict at gy
    rw [D.cl] at gy
    exact ((hp _ gy).strict_iff gy).mp (by rwa [A.apply_symm_apply])
  intro y hy
  rw [← D.cl] at hy ⊢
  exact A.symm.continuous.closure_preimage_subset D.strict (closure_mono g hy)
end Sector
def Respects (D : Sector k q) (F : Space k q → Space k q) : Prop :=
  ∀ z, ∀ᶠ x in 𝓝 (center z), x ∈ D.closed → ∀ t ∈ Icc (0:ℝ) 1, D.Same x (thick F t x)

theorem near_domain (hf : ContDiff ℝ ∞ F) (h : ∀ z, F (center z) = center z) (z : Rim k q) :
    ∀ᶠ x in 𝓝 (center z), ∀ t ∈ Icc (0:ℝ) 1, (t,x) ∈ domain F := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  exact ((domain_open hf).preimage continuous_swap).eventually_mem
    (show (t,center z) ∈ domain F from domain_center h t z)

theorem radii {t : ℝ} {x : Space k q} (h : (t,x) ∈ domain F) :
    ‖(thick F t x).1‖ = ‖x.1‖ ∧ ‖(thick F t x).2.1‖ = ‖x.2.1‖ := by
  change ‖‖x.1‖ • normalizeV (raw F (t,x)).1‖ = ‖x.1‖ ∧
    ‖‖x.2.1‖ • normalizeV (raw F (t,x)).2.1‖ = ‖x.2.1‖
  simp [norm_smul,normalizeV_norm h.2.1,normalizeV_norm h.2.2]

theorem mix_pos {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : y = 0 ↔ x = 0)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (1-t)*x + t*y ∧ ((1-t)*x + t*y = 0 ↔ x = 0) := by
  have a := mul_nonneg (sub_nonneg.mpr ht.2) hx
  have b := mul_nonneg ht.1 hy
  refine ⟨add_nonneg a b,?_⟩
  by_cases e : x = 0
  · simp [he.mpr e,e]
  have p := hy.lt_of_ne (Ne.symm (mt he.mp e))
  rcases ht.1.eq_or_lt with r | r
  · simp [← r]
  exact iff_of_false (add_pos_of_nonneg_of_pos a (mul_pos r p)).ne' e

theorem project_near (z : Rim k q) : Tendsto project (𝓝 (center z)) (𝓝 (center z)) := by
  simpa only [project_center] using
    (project_smooth.continuousOn.continuousAt (good_open.mem_nhds (center_good z))).tendsto

theorem left_sector (M : Model S.rounding.left U.rounding.left F) :
    Respects (oldSide k q) F := by
  intro z
  have hu := U.rounding.pos.trans U.rounding.small
  have e := M.eventually z ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl⟩
    (P := fun x => 0 ≤ (F x).2.2.1 ∧ ((F x).2.2.1 = 0 ↔ x.2.2.1 = 0)) (by
      filter_upwards [M.law z ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl⟩] with p hp
      obtain ⟨q,eq,hq⟩ := hp
      rw [eq]
      exact ⟨q.2.property.2,(S.rounding.leftFace q).symm.trans
        (hq.symm ▸ U.rounding.leftFace p)⟩)
  filter_upwards [near_domain M.smooth M.fixed z,(project_near z).eventually e,
    ((square_open _).preimage (continuous_snd.comp continuous_snd)).eventually_mem
      (show (center z).2.2 ∈ square U.rounding.radius from line_mem ⟨0,le_rfl,hu⟩)]
    with x hd he hx
  intro h t ht
  have g := (hd t ht).1
  obtain ⟨pos,eq⟩ := he ⟨((⟨_,normalizeV_norm g.1⟩,⟨_,normalizeV_norm g.2⟩),
    ⟨x.2.2,hx,h.1⟩),rfl⟩
  obtain ⟨p,a⟩ := mix_pos h.1 pos eq ht
  exact ⟨⟨p,p⟩,(radii (hd t ht)).1,(radii (hd t ht)).2,a,a⟩

theorem right_sector (M : Model S.rounding.right U.rounding.right G) :
    Respects (blockSide k q) G := by
  intro z
  have hu := U.rounding.pos.trans U.rounding.small
  have e := M.eventually z ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl,le_rfl⟩
    (P := fun x => (G x).2.2.1 ≤ 0 ∧ ((G x).2.2.1 = 0 ↔ x.2.2.1 = 0) ∧
      0 ≤ (G x).2.2.2 ∧ ((G x).2.2.2 = 0 ↔ x.2.2.2 = 0)) (by
      filter_upwards [M.law z ⟨line_mem ⟨0,le_rfl,hu⟩,le_rfl,le_rfl⟩] with p hp
      obtain ⟨q,eq,hq⟩ := hp
      rw [eq]
      refine ⟨q.2.property.2.1,?_,q.2.property.2.2,?_⟩
      · change q.2.val.1 = 0 ↔ p.2.val.1 = 0
        rw [← S.rounding.rightWall,hq,U.rounding.rightWall]
      · change q.2.val.2 = 0 ↔ p.2.val.2 = 0
        rw [← S.rounding.rightFree,hq,U.rounding.rightFree])
  filter_upwards [near_domain M.smooth M.fixed z,(project_near z).eventually e,
    ((square_open _).preimage (continuous_snd.comp continuous_snd)).eventually_mem
      (show (center z).2.2 ∈ square U.rounding.radius from line_mem ⟨0,le_rfl,hu⟩)]
    with x hd he hx
  intro h t ht
  have g := (hd t ht).1
  change 0 ≤ -x.2.2.1 ∧ 0 ≤ x.2.2.2 at h
  obtain ⟨p,a,l,b⟩ := he ⟨((⟨_,normalizeV_norm g.1⟩,⟨_,normalizeV_norm g.2⟩),
    ⟨x.2.2,hx,neg_nonneg.mp h.1,h.2⟩),rfl⟩
  have u := mix_pos h.1 (neg_nonneg.mpr p) (by simp only [neg_eq_zero]; exact a) ht
  rw [mul_neg,mul_neg,← neg_add] at u
  have v := mix_pos h.2 l b ht
  exact ⟨⟨u.1,v.1⟩,(radii (hd t ht)).1,(radii (hd t ht)).2,u.2,v.2⟩

structure Ready (D : Sector k q) (F g : Space k q → Space k q) (s : ℝ)
    (x : Space k q) : Prop where
  nice : Nice g x
  eq : thick F s (g x) = x
  dom : (s,g x) ∈ domain F
  sector : x ∈ D.closed → ∀ t ∈ Icc (0:ℝ) 1, D.Same x (thick F t (g x))
  inv : x ∈ D.closed → D.Same x (g x)

structure Reverse (D : Sector k q) (F g : Space k q → Space k q) (s : ℝ) : Prop where
  ready : ∀ z, ∀ᶠ x in 𝓝 (center z), Ready D F g s x
  left : ∀ z, ∀ᶠ x in 𝓝 (center z), g (thick F s x) = x
  fixed : ∀ z, g (center z) = center z

theorem reverse_exists {D : Sector k q} (hf : ContDiff ℝ ∞ F)
    (h : ∀ z, F (center z) = center z) (hd : ∀ z, center z ∈ D.closed)
    (p : Respects D F) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (di : ∀ z, Injective (fderiv ℝ (thick F s) (center z))) :
    ∃ g, Reverse D F g s := by
  obtain ⟨g,hg⟩ := thick_inverse hf h s di
  have fix (z) : thick F s (center z) = center z := thick_fixed h s _ (center_good z) rfl
  have gz (z) : g (center z) = center z := by simpa only [fix] using (hg z).2.1.self_of_nhds
  refine ⟨g,?_,fun z => (hg z).2.1,gz⟩
  intro z
  obtain ⟨ng,l,r⟩ := hg z
  have ct : Tendsto g (𝓝 (center z)) (𝓝 (center z)) := by
    simpa only [gz] using ng.diff.continuousAt.tendsto
  have ci := sector_inverse D.op D.cv D.cl (hd z) (fix z)
    (thick_diff hf h s z).continuousAt (ng.near.mono fun _ e => e.diff.continuousAt)
    l r ((p z).mono fun _ hp hx => (hp hx s hs).strict_iff hx)
  filter_upwards [ng.near,r,ct.eventually (p z),ci,ct.eventually (near_domain hf h z)]
    with x nx ex px ix dx
  have b (hx : x ∈ D.closed) : D.Same x (g x) := by
    have a := (px (ix hx) s hs).symm (ix hx)
    rwa [ex] at a
  exact ⟨nx,ex,dx s hs,fun hx t ht => (b hx).trans (px (ix hx) t ht),b⟩

def Incident (x : Space k q) : Prop :=
  ‖x.1‖ = 1 ∧ ‖x.2.1‖ = 1 ∧ x.2.2.1 = 0 ∧ 0 ≤ x.2.2.2

theorem incident_near (M : Model S.rounding.left U.rounding.left F)
    (N : Model S.rounding.right U.rounding.right G) (z : Rim k q) :
    ∀ᶠ x in 𝓝 (center z), Incident x → ∀ t, thick F t x = thick G t x := by
  let j : Base k q U.rounding.radius → Space k q := embed ∘ neg
  have hj : IsEmbedding j := embed_embedding.comp neg_embedding
  have h := blend_wall M N z
  have hu := U.rounding.pos.trans U.rounding.small
  have e : ∀ᶠ x in 𝓝[range j] (center z), ∀ t, thick F t x = thick G t x := by
    change ∀ᶠ x in 𝓝[range j] (j (origin hu z)), ∀ t, thick F t x = thick G t x
    rw [← hj.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [h] with p hp
    intro t
    unfold j
    rw [comp_apply,thick_embed,thick_embed]
    exact hp t
  rw [eventually_nhdsWithin_iff] at e
  filter_upwards [e, (show Continuous (fun x : Space k q => x.2.2.2) by fun_prop).continuousAt
    (gt_mem_nhds (show (center z).2.2.2 < U.rounding.radius from hu))] with x he hx
  rintro ⟨a,b,c,d⟩
  exact he ⟨((⟨_,a⟩,⟨_,b⟩),⟨_,d,hx⟩),Prod.ext rfl (Prod.ext rfl (Prod.ext c.symm rfl))⟩

variable {g l : Space k q → Space k q} {s : ℝ}
theorem incident_reverse (M : Model S.rounding.left U.rounding.left F)
    (N : Model S.rounding.right U.rounding.right G)
    (L : Reverse (oldSide k q) F g s) (R : Reverse (blockSide k q) G l s) (z : Rim k q) :
    ∀ᶠ x in 𝓝 (center z), Incident x → ∀ t, thick F t (g x) = thick G t (l x) := by
  have ct : Tendsto l (𝓝 (center z)) (𝓝 (center z)) := by
    simpa only [R.fixed] using (R.ready z).self_of_nhds.nice.diff.continuousAt.tendsto
  filter_upwards [R.ready z,ct.eventually (incident_near M N z),ct.eventually (L.left z)]
    with x hx he hl
  rintro ⟨a,b,c,d⟩
  have hi := hx.inv (show x ∈ (blockSide k q).closed from
    ⟨neg_nonneg.mpr (le_of_eq c),d⟩)
  have h0 : -(l x).2.2.1 = 0 := hi.ueq.mpr (neg_eq_zero.mpr c)
  have e := he ⟨hi.first.trans a,hi.second.trans b,neg_eq_zero.mp h0,hi.mem.2⟩
  rw [e s,hx.eq] at hl
  rw [hl]
  exact e


theorem cutoff {P : Space k q → Prop} (h : ∀ z, ∀ᶠ x in 𝓝 (center z), P x) :
    ∃ (K : Set (Space k q)) (χ : Space k q → ℝ), IsCompact K ∧ (∀ x ∈ K, P x) ∧
      ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
      (∀ x, x ∉ K → χ x = 0) ∧ (∀ z, ∀ᶠ x in 𝓝 (center z), χ x = 1) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, P y := by
  have sub : range (@center k q) ⊆ interior {x | P x} :=
    range_subset_iff.mpr fun z => mem_interior_iff_mem_nhds.mpr (h z)
  obtain ⟨K,hK,eK,hp⟩ := exists_compact_between (rim_compact k q) isOpen_interior sub
  obtain ⟨J,hJ,eJ,he⟩ := exists_compact_between (rim_compact k q) isOpen_interior eK
  obtain ⟨χ,dχ,bχ,sχ,oχ⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hJ.isClosed he
  exact ⟨K,χ,hK,fun x hx => interior_subset (hp hx),dχ,fun x => bχ (mem_range_self x),
    fun x hx => notMem_support.mp (by rw [sχ]; exact mt (@interior_subset _ _ K x) hx),
    fun z => Eventually.mono (mem_interior_iff_mem_nhds.mp (eJ (mem_range_self z))) fun x hx =>
      (oχ x).mp hx,fun x hx => mem_interior_iff_mem_nhds.mp (hp hx)⟩

def advance (F g : Space k q → Space k q) (χ : Space k q → ℝ) (s t : ℝ)
    (x : Space k q) : Space k q := by
  classical
  exact if χ x = 0 then x else thick F (s + χ x * (t-s)) (g x)

variable {K : Set (Space k q)} {χ : Space k q → ℝ} {D : Sector k q}

theorem advance_eq {x : Space k q} (h : Ready D F g s x) (t : ℝ) :
    advance F g χ s t x = thick F (s + χ x * (t-s)) (g x) := by
  unfold advance
  split
  · rename_i e
    simp [e,h.eq]
  · rfl

theorem advance_step (hf : ContDiff ℝ ∞ F) (hk : IsCompact K)
    (r : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Ready D F g s y)
    (hd : ContDiff ℝ ∞ χ) (out : ∀ x, x ∉ K → χ x = 0) :
    ∀ᶠ t in 𝓝 s, ∃ A : Space k q ≃ₜ Space k q, (A : Space k q → _) = advance F g χ s t ∧
      ContDiff ℝ ∞ (A : Space k q → _) ∧ ContDiff ℝ ∞ (A.symm : Space k q → _) := by
  apply ambient_step hk
  · intro t x hx
    simp [advance,out x hx]
  · intro x
    by_cases hx : x ∈ K
    · have h := (r x hx).self_of_nhds
      rw [advance_eq h]
      simpa using h.eq
    · simp [advance,out x hx]
  intro x hx
  have h := (r x hx).self_of_nhds
  let m := fun p : ℝ × Space k q => s + χ p.2 * (p.1 - s)
  have dm : ContDiff ℝ ∞ m :=
    contDiff_const.add ((hd.comp contDiff_snd).mul (contDiff_fst.sub contDiff_const))
  have dg := h.nice.comp (f := fun p : ℝ × Space k q => p.2) (x := (s,x))
    (Nice.of_global contDiff_snd)
  have nb := (Nice.of_global (x := (s,x)) dm).pair dg
  have n : Nice (fun p : ℝ × Space k q => thick F p.1 p.2) (m (s,x),g x) :=
    ⟨_,domain_open hf,by simpa [m] using h.dom,thick_smooth hf⟩
  obtain ⟨V,vo,hv,dv⟩ := n.comp (x := (s,x)) (f := fun p => (m p,g p.2)) nb
  obtain ⟨W,sw,wo,hw⟩ := mem_nhds_iff.mp (r x hx)
  exact ⟨V ∩ Prod.snd ⁻¹' W,vo.inter (wo.preimage continuous_snd),⟨hv,hw⟩,
    (dv.mono inter_subset_left).congr fun p hp => advance_eq (sw hp.2) p.1⟩

theorem advance_same (hs : s ∈ Icc (0:ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (b : ∀ x, χ x ∈ Icc (0:ℝ) 1) (out : ∀ x, x ∉ K → χ x = 0)
    (r : ∀ x ∈ K, Ready D F g s x) (x) (hx : x ∈ D.closed) :
    D.Same x (advance F g χ s t x) := by
  by_cases h : x ∈ K
  · rw [advance_eq (r x h)]
    apply (r x h).sector hx
    have e := convex_Icc (𝕜 := ℝ) (0:ℝ) 1 hs ht (sub_nonneg.mpr (b x).2) (b x).1
      (sub_add_cancel 1 (χ x))
    simpa only [smul_eq_mul,show (1 - χ x)*s + χ x*t = s + χ x*(t-s) by ring] using e
  · simpa only [advance,out x h,ite_true] using Sector.Same.refl hx

def UnitRadii (x : Space k q) : Prop := ‖x.1‖ = 1 ∧ ‖x.2.1‖ = 1

structure Shape (D : Sector k q) (r : ℝ) (P : Set Plane) : Prop where
  mem : ∀ x : Space k q, x.2.2 ∈ P ↔ x.2.2 ∈ square r ∧ x ∈ D.closed

theorem old_shape (k q : ℕ) (r : ℝ) : Shape (oldSide k q) r (leftHalf r) :=
  ⟨fun _ => ⟨fun h => ⟨h.1,h.2,h.2⟩,fun h => ⟨h.1,h.2.1⟩⟩⟩

theorem block_shape (k q : ℕ) (r : ℝ) : Shape (blockSide k q) r (quadrant r) :=
  ⟨fun _ => ⟨fun h => ⟨h.1,neg_nonneg.mpr h.2.1,h.2.2⟩,
    fun h => ⟨h.1,neg_nonneg.mp h.2.1,h.2.2⟩⟩⟩

variable {P : Set Plane} {r : ℝ}

theorem Shape.range_iff (H : Shape D r P) (x : Space k q) :
    x ∈ range (@embed k q P) ↔ UnitRadii x ∧ x.2.2 ∈ square r ∧ x ∈ D.closed := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨y.1.1.property,y.1.2.property⟩,(H.mem _).mp y.2.property⟩
  · rintro ⟨⟨a,b⟩,h⟩
    exact ⟨((⟨_,a⟩,⟨_,b⟩),⟨_,(H.mem x).mpr h⟩),rfl⟩
theorem compact_pre (H : Shape D r P) (hk : IsCompact K)
    (sub : ∀ x ∈ K, x.2.2 ∈ square r) :
    IsCompact ((@embed k q P) ⁻¹' K) := by
  apply embed_embedding.isCompact_iff.mpr
  rw [image_preimage_eq_inter_range]
  have e : K ∩ range (@embed k q P) = K ∩ ({x | UnitRadii x} ∩ D.closed) := by
    ext x
    rw [mem_inter_iff,H.range_iff]
    exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,fun h => ⟨h.1,h.2.1,sub x h.1,h.2.2⟩⟩
  rw [e]
  exact hk.inter_right (((isClosed_eq continuous_fst.norm continuous_const).inter
    (isClosed_eq (continuous_fst.comp continuous_snd).norm continuous_const)).inter
    (D.cl ▸ isClosed_closure))

theorem strict_fixed (D : Sector k q) (hk : IsCompact K)
    {A : Space k q ≃ₜ Space k q} (fix : ∀ x, x ∉ K → A x = x) :
    ∃ x ∈ D.strict, A x = x := by
  obtain ⟨x,hx,hy⟩ := D.inside
  obtain ⟨b,hb⟩ := (hk.image D.u.continuous).bddAbove
  obtain ⟨t,ht⟩ := exists_gt (max (0:ℝ) (b / D.u x))
  have h := (max_lt_iff.mp ht).1
  have l := (div_lt_iff₀ hx).mp (max_lt_iff.mp ht).2
  refine ⟨t • x,⟨?_,?_⟩,fix _ ?_⟩
  · simpa using mul_pos h hx
  · simpa using mul_pos h hy
  · intro m
    exact l.not_ge (by simpa using hb (mem_image_of_mem D.u m))

structure Restriction (P : Set Plane) (A : Space k q ≃ₜ Space k q)
    (e : (Rim k q × P) ≃ₜ (Rim k q × P)) : Prop where
  eq : ∀ x, embed (e x) = A (embed x)
  sm : ∀ x, matchesAt (seamPlots k q P) (seamPlots k q P) e x
  supp : ∃ J, IsCompact J ∧ ∀ p, p ∉ J → e p = p

theorem restrict (H : Shape D r P) (hk : IsCompact K) (sub : ∀ x ∈ K, x.2.2 ∈ square r)
    {A : Space k q ≃ₜ Space k q} (fix : ∀ x, x ∉ K → A x = x)
    (sm : ContDiff ℝ ∞ (A : Space k q → _)) (si : ContDiff ℝ ∞ (A.symm : Space k q → _))
    (sec : ∀ x ∈ D.closed, D.Same x (A x)) :
    ∃ e, Restriction P A e := by
  have eq : range (@embed k q P) = A ⁻¹' range (@embed k q P) := by
    ext x
    change x ∈ range (@embed k q P) ↔ A x ∈ range (@embed k q P)
    by_cases hx : x ∈ K
    · have hy : A x ∈ K := by
        by_contra hn
        exact hn ((A.injective (fix (A x) hn)).symm ▸ hx)
      rw [H.range_iff,H.range_iff]
      constructor
      · rintro ⟨⟨a,b⟩,_,h⟩
        have d := sec x h
        exact ⟨⟨d.first.trans a,d.second.trans b⟩,sub _ hy,d.mem⟩
      · rintro ⟨⟨a,b⟩,_,h⟩
        have m := Sector.preimage sec (strict_fixed D hk fix) _ h
        rw [A.symm_apply_apply] at m
        have d := sec x m
        exact ⟨⟨d.first.symm.trans a,d.second.symm.trans b⟩,sub _ hx,m⟩
    · rw [fix x hx]
  let j := (embed_embedding (k := k) (q := q) (D := P)).toHomeomorph
  let e := (j.trans (A.sets eq)).trans j.symm
  have law (x) : embed (e x) = A (embed x) :=
    congrArg Subtype.val (j.apply_symm_apply (A.sets eq (j x)))
  refine ⟨e,law,?_,_,compact_pre H hk sub,fun p hp => embed_inj ((law p).trans (fix _ hp))⟩
  intro x m s f y _
  change ambient embed s f y ↔ ambient embed s (e ∘ f) y
  constructor
  · intro h
    have a := ambient_comp h isOpen_univ (mem_univ _) sm.contDiffOn
    obtain ⟨V,vo,vy,G,hG,eg⟩ := a
    refine ⟨V,vo,vy,G,hG,?_⟩
    filter_upwards [eg] with p hp
    exact hp.trans (law _).symm
  · intro h
    obtain ⟨V,vo,vy,G,hG,eg⟩ := ambient_comp h isOpen_univ (mem_univ _) si.contDiffOn
    refine ⟨V,vo,vy,G,hG,?_⟩
    filter_upwards [eg] with p hp
    exact hp.trans (A.symm_apply_eq.mpr (law _))

theorem tracks_of_restriction {B : Set Plane} (hB : (0:Plane) ∈ B)
    (H : Shape D r P) (hr : 0 < r)
    (sub : ∀ x : Space k q, x.2.2 ∈ B → x ∈ D.closed)
    (R : Reverse D F g s) (hf : ContDiff ℝ ∞ F) (fix : ∀ z, F (center z) = center z)
    (resp : Respects D F) (hs : s ∈ Icc (0:ℝ) 1)
    (one : ∀ z, ∀ᶠ x in 𝓝 (center z), χ x = 1)
    {A : Space k q ≃ₜ Space k q} {e : (Rim k q × P) ≃ₜ (Rim k q × P)}
    (re : Restriction P A e) {t : ℝ} (eq : (A : Space k q → _) = advance F g χ s t) :
    Tracks hB e F s t := by
  intro z
  have ce : Tendsto embed (𝓝 (z,(⟨0,hB⟩ : B))) (𝓝 (center z)) :=
    embed_embedding.continuous.continuousAt
  have cf : Tendsto (thick F s) (𝓝 (center z)) (𝓝 (center z)) := by
    have h := (thick_diff hf fix s z).continuousAt.tendsto
    rwa [thick_fixed fix s _ (center_good z) rfl] at h
  have sq : ∀ᶠ x in 𝓝 (center z), x.2.2 ∈ square r :=
    ((square_open r).preimage (continuous_snd.comp continuous_snd)).eventually_mem
      (show (center z).2.2 ∈ square r from line_mem ⟨0,le_rfl,hr⟩)
  filter_upwards [ce.eventually (R.left z),ce.eventually (resp z),
    (cf.comp ce).eventually (one z),(cf.comp ce).eventually sq] with p hl hp hc hq
  have m := hp (sub _ p.2.property) s hs
  obtain ⟨y,hy⟩ := (H.range_iff (thick F s (embed p))).mpr
    ⟨⟨m.first.trans p.1.1.property,m.second.trans p.1.2.property⟩,hq,m.mem⟩
  refine ⟨y,hy.trans (thick_embed p s),?_⟩
  change χ (thick F s (embed p)) = 1 at hc
  rw [re.eq,eq,hy]
  unfold advance
  rw [hc,ite_eq_right one_ne_zero,one_mul,show s + (t-s) = t by ring,hl]
  exact thick_embed p t

set_option maxHeartbeats 800000 in
theorem pairChanges {A B : Space k q ≃ₜ Space k q}
    {e : Left k q r ≃ₜ Left k q r} {f : Right k q r ≃ₜ Right k q r}
    (re : Restriction (leftHalf r) A e) (rf : Restriction (quadrant r) B f)
    (hb : ∀ x ∈ (blockSide k q).closed, (blockSide k q).Same x (B x))
    (ha : ∀ x, Incident x → A x = B x) :
    ∃ C : PairChange k q r, C.L = e ∧ C.R = f := by
  have m (p : Right k q r) : (blockSide k q).Same (embed p) (embed (f p)) := by
    rw [rf.eq]
    exact hb _ ⟨neg_nonneg.mpr p.2.property.2.1,p.2.property.2.2⟩
  have u (p : Right k q r) : (f p).2.val.1 = 0 ↔ p.2.val.1 = 0 :=
    neg_eq_zero.symm.trans ((m p).ueq.trans neg_eq_zero)
  refine ⟨⟨e,f,re.sm,rf.sm,re.supp,rf.supp,u,fun p => (m p).veq,?_⟩,rfl,rfl⟩
  intro p
  have h := (u (neg p)).mpr rfl
  have eq : f (neg p) = neg (RimCollar.read (f (neg p))) :=
    Prod.ext rfl (Subtype.ext (Prod.ext h rfl))
  refine ⟨RimCollar.read (f (neg p)),embed_inj ?_,eq⟩
  rw [re.eq,ha (embed (pos p)) ⟨p.1.1.property,p.1.2.property,rfl,p.2.property.1⟩]
  change B (embed (neg p)) = embed (neg (RimCollar.read (f (neg p))))
  exact (rf.eq (neg p)).symm.trans (congrArg embed eq)

set_option maxHeartbeats 800000 in
theorem local_steps {F' G' : Space k q → Space k q}
    (M : Model S.rounding.left U.rounding.left F)
    (M' : Model U.rounding.left S.rounding.left F')
    (N : Model S.rounding.right U.rounding.right G)
    (N' : Model U.rounding.right S.rounding.right G')
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ∀ᶠ t in 𝓝[Icc (0:ℝ) 1] s, Step F G S.rounding.radius U.rounding.radius
      (U.rounding.pos.trans U.rounding.small) s t := by
  have hr := S.rounding.pos.trans S.rounding.small
  obtain ⟨g,L⟩ := reverse_exists M.smooth M.fixed (fun _ => ⟨le_rfl,le_rfl⟩)
    (left_sector M) hs (fun z => (both_injective M M' N N' s hs z).1)
  obtain ⟨l,R⟩ := reverse_exists N.smooth N.fixed
    (fun _ => ⟨neg_nonneg.mpr le_rfl,le_rfl⟩)
    (right_sector N) hs (fun z => (both_injective M M' N N' s hs z).2)
  let P := fun x : Space k q => x.2.2 ∈ square S.rounding.radius ∧
    Ready (oldSide k q) F g s x ∧ Ready (blockSide k q) G l s x ∧
    (Incident x → ∀ t, thick F t (g x) = thick G t (l x))
  have near (z) : ∀ᶠ x in 𝓝 (center z), P x := by
    have sq : ∀ᶠ x in 𝓝 (center z), x.2.2 ∈ square S.rounding.radius :=
      ((square_open _).preimage (continuous_snd.comp continuous_snd)).eventually_mem
        (show (center z).2.2 ∈ square S.rounding.radius from line_mem ⟨0,le_rfl,hr⟩)
    exact sq.and ((L.ready z).and ((R.ready z).and (incident_reverse M N L R z)))
  obtain ⟨K,χ,hK,hp,dχ,bχ,out,one,nb⟩ := cutoff near
  have a := advance_step M.smooth hK (D := oldSide k q) (s := s) (g := g)
    (fun x hx => (nb x hx).mono fun _ h => h.2.1) dχ out
  have b := advance_step N.smooth hK (D := blockSide k q) (s := s) (g := l)
    (fun x hx => (nb x hx).mono fun _ h => h.2.2.1) dχ out
  filter_upwards [self_mem_nhdsWithin,a.filter_mono nhdsWithin_le_nhds,
    b.filter_mono nhdsWithin_le_nhds] with t ht ha hb
  obtain ⟨A,ea,sa,ia⟩ := ha
  obtain ⟨B,eb,sb,ib⟩ := hb
  have fa (x) (hx : x ∉ K) : A x = x := by simp [ea,advance,out x hx]
  have fb (x) (hx : x ∉ K) : B x = x := by simp [eb,advance,out x hx]
  have da (x) (hx : x ∈ (oldSide k q).closed) : (oldSide k q).Same x (A x) := by
    rw [ea]
    exact advance_same hs ht bχ out (fun y h => (hp y h).2.1) x hx
  have db (x) (hx : x ∈ (blockSide k q).closed) : (blockSide k q).Same x (B x) := by
    rw [eb]
    exact advance_same hs ht bχ out (fun y h => (hp y h).2.2.1) x hx
  have sub (x) (hx : x ∈ K) := (hp x hx).1
  obtain ⟨e,re⟩ := restrict (old_shape k q _) hK sub fa sa ia da
  obtain ⟨f,rf⟩ := restrict (block_shape k q _) hK sub fb sb ib db
  have inc (x) (hx : Incident x) : A x = B x := by
    by_cases h : x ∈ K
    · obtain ⟨_,h₁,h₂,h₃⟩ := hp x h
      rw [ea,eb,advance_eq h₁,advance_eq h₂,h₃ hx]
    · rw [fa x h,fb x h]
  obtain ⟨C,hc,hd⟩ := pairChanges re rf db inc
  refine ⟨C,?_,?_⟩
  · rw [hc]
    exact tracks_of_restriction _ (old_shape _ _ _) hr
      (fun _ h => ⟨h.2,h.2⟩) L M.smooth M.fixed (left_sector M) hs one re ea
  · rw [hd]
    exact tracks_of_restriction _ (block_shape _ _ _) hr
      (fun _ h => ⟨neg_nonneg.mpr h.2.1,h.2.2⟩) R N.smooth N.fixed (right_sector N) hs one rf eb

end RimExtension

open RimExtension in
theorem rimFit : rimFitType.{u} := by
  intro d k q W Y Z _ B bd cl a S U ha _ _ _ _
  obtain ⟨F,M⟩ := left_model S U
  obtain ⟨F',M'⟩ := left_model U S
  obtain ⟨G,N⟩ := right_model S U
  obtain ⟨G',N'⟩ := right_model U S
  obtain ⟨C,hC⟩ := of_steps M N (local_steps M M' N N')
  exact fit_of_realizes S U bd cl ha C hC

end JointTopology.TraceCompare.Resolution
