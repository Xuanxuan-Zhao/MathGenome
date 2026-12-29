import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FaceFlux
noncomputable section
open Set MeasureTheory Metric Filter P201 P201.SmoothFlux P102.U4.GraphPieces P102.U4.GraphArea
open P102.Sobolev.Geometry P102.Sobolev.Extension
open scoped InnerProductSpace Topology ContDiff
namespace FourVolumes.EQ01.FaceFlux
set_option maxHeartbeats 800000
variable {m : ℕ} (Ω : Domain (m+1))
  (C : BoundaryChart (geometricOpen (graphFrame m) Ω : Set (Ambient m)))

private abbrev patch := graphFrame m '' chartImage C.frame C.graphFunction C.center C.radius C.height
private abbrev base : TopologicalSpace.Opens (Space m) :=
  ⟨ball C.center C.radius, isOpen_ball⟩
private lemma patchOpen : IsOpen (patch Ω C) :=
  (graphFrame m).toHomeomorph.isOpenMap _ (chartImage_open C.frame C.graph_lipschitz)

private lemma inward :
    ∃ b : Space (m+1), ∀ x ∈ closure (Ω : Set _) ∩ patch Ω C,
      ∀ t : ℝ, 0 < t → x + t • b ∈ patch Ω C → x + t • b ∈ Ω := by
  let e := graphFrame m
  let u : Ambient m := WithLp.toLp 2 (0, (1 : ℝ))
  refine ⟨e (C.frame.linearIsometryEquiv u), ?_⟩
  rintro _ ⟨hx, p, hp, rfl⟩ t ht hq
  let G : Set (Ambient m) := geometricOpen e Ω
  have hcl : p ∈ closure G := by
    change p ∈ closure (e.toHomeomorph ⁻¹' (Ω : Set _))
    rw [← e.toHomeomorph.preimage_closure]
    exact hx
  have hrep : ∃ y : Ambient m, y.ofLp.1 ∈ ball C.center C.radius ∧
      C.graphFunction y.ofLp.1 ≤ y.ofLp.2 ∧ C.frame y = p := by
    by_cases h : p ∈ G
    · have hh := C.side.subset ⟨h,hp⟩
      rcases hh with ⟨_, ⟨z,hz,rfl⟩, he⟩
      exact ⟨shear C.graphFunction z, hz.1, le_add_of_nonneg_right hz.2.1.le, he⟩
    · have hh := C.boundary.subset ⟨⟨hcl,fun hi => h (interior_subset hi)⟩,hp⟩
      rcases hh with ⟨_, ⟨z,hz,rfl⟩, he⟩
      exact ⟨graph C.graphFunction z, hz, le_rfl, he⟩
  obtain ⟨y,hy,hle,rfl⟩ := hrep
  have heq : graphFrame m (C.frame y) + t • e (C.frame.linearIsometryEquiv u) =
      e (C.frame (t • u + y)) := by
    rw [show C.frame (t • u + y) = C.frame.linearIsometryEquiv (t • u) + C.frame y from
      C.frame.map_vadd y (t • u), map_add, map_smul, map_smul]
    exact add_comm _ _
  rw [heq] at hq ⊢
  have hh := C.side.trans (epigraph_inter_chart C.frame C.graphFunction C.center
    C.radius C.height C.height_pos).symm
  change C.frame (t • u + y) ∈ G
  refine (hh.symm.subset (show C.frame (t • u + y) ∈ _ from ?_)).1
  refine ⟨⟨t • u + y, ?_, rfl⟩, e.injective.mem_set_image.mp hq⟩
  change (t • u + y).ofLp.1 ∈ ball C.center C.radius ∧
    C.graphFunction (t • u + y).ofLp.1 < (t • u + y).ofLp.2
  simpa [u] using And.intro hy (hle.trans_lt (lt_add_of_pos_left y.ofLp.2 ht))

private lemma limitOn {n : ℕ} {K : Set (Space n)} {μ : Measure (Space n)}
    (hk : IsCompact K) (hm : μ K < ⊤) {r : ℝ} (hr : 0 < r)
    (f : ℝ → Space n → ℝ) (g : ℝ × Space n → ℝ)
    (hg : ContinuousOn g (Icc 0 r ×ˢ K))
    (hb : ∀ t ∈ Icc 0 r, ∀ᵐ x ∂μ.restrict K, ‖f t x‖ ≤ g (t,x))
    (hs : ∀ t ∈ Icc 0 r, AEStronglyMeasurable (f t) (μ.restrict K))
    (hc : ∀ x ∈ K, ContinuousWithinAt (fun t => f t x) (Icc 0 r) 0)
    (hz : ∀ t, ∀ᵐ x ∂μ, x ∉ K → f t x = 0) :
    Integrable (f 0) μ ∧
    Tendsto (fun t => ∫ x, f t x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, f 0 x ∂μ)) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn hg
  let : IsFiniteMeasure (μ.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have bd : ∀ t ∈ Icc 0 r, ∀ᵐ x ∂μ.restrict K, ‖f t x‖ ≤ B := by
    intro t ht
    filter_upwards [hb t ht, ae_restrict_mem hk.measurableSet] with x hx hxk
    exact hx.trans ((le_abs_self _).trans (hB (t,x) ⟨ht,hxk⟩))
  have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl,hr.le⟩
  constructor
  · have hi : IntegrableOn (f 0) K μ := (integrable_const B).mono' (hs 0 h0) (bd 0 h0)
    apply ((integrable_indicator_iff hk.measurableSet).mpr hi).congr
    filter_upwards [hz 0] with x hx
    by_cases h : x ∈ K
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hx h]
  · simp_rw [← show ∀ t, (∫ x in K, f t x ∂μ) = ∫ x, f t x ∂μ from
      fun t => setIntegral_eq_integral_of_ae_compl_eq_zero (hz t)]
    have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc 0 r :=
      Filter.eventually_of_mem (Ioc_mem_nhdsGT hr) (fun _ h => Ioc_subset_Icc_self h)
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (he.mono hs) (he.mono bd) (integrable_const B)
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    exact (hc x hx).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr he))

variable (a : Space m → Space m)
  (ha : GradientRepresentative (base Ω C) C.graphFunction a)
  (ν : Space (m+1) → Space (m+1))
  (hν : ∀ᵐ z ∂surfaceMeasure (base Ω C) C.graphFunction,
    ν (graphFrame m (C.frame z)) = graphFrame m (C.frame.linearIsometryEquiv (normalField a z)))

include ha hν in
private lemma normalData :
    boundaryMeasure Ω (patch Ω C) < ⊤ ∧
    AEStronglyMeasurable ν ((boundaryMeasure Ω).restrict (patch Ω C)) ∧
    ∀ᵐ x ∂(boundaryMeasure Ω).restrict (patch Ω C), ‖ν x‖ = 1 := by
  let e := graphFrame m
  let N := fun x => e (chartNormal C a (e.symm x))
  have hm : Measurable N := e.continuous.measurable.comp
    ((measurable_chartNormal C ha.1).comp e.symm.continuous.measurable)
  have hemb : MeasurableEmbedding (fun z => e (C.frame z)) :=
    e.toHomeomorph.measurableEmbedding.comp C.frame.toHomeomorph.measurableEmbedding
  have heq : ν =ᵐ[(boundaryMeasure Ω).restrict (patch Ω C)] N := by
    unfold patch
    rw [← chart_surface_map m e Ω C]
    apply hemb.ae_map_iff.mpr
    filter_upwards [hν] with z hz
    simpa only [N, chartNormal, LinearIsometryEquiv.symm_apply_apply,
      AffineIsometryEquiv.symm_apply_apply] using hz
  refine ⟨?_,hm.aestronglyMeasurable.congr heq.symm,?_⟩
  · rw [← Measure.restrict_apply_univ, patch, ← chart_surface_map m e Ω C,
      Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ,
      surfaceMeasure, Measure.restrict_apply_univ]
    apply ((graph_geometry m (ball C.center C.radius) C.graphFunction C.constant
      C.graph_lipschitz).2.2 _ Subset.rfl).2.trans_lt
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
  · filter_upwards [heq] with x hx
    rw [hx]
    simp only [N, chartNormal, LinearIsometryEquiv.norm_map, normalField, unitNormal_norm]

include ha hν in
private lemma chartIdentity (W : Space (m+1) → Space (m+1))
    (hw : ContDiff ℝ 1 W) (hc : HasCompactSupport W) (hs : tsupport W ⊆ patch Ω C) :
    (∫ x in Ω, divergence W x) =
      ∫ x, inner ℝ (W x) (ν x) ∂boundaryMeasure Ω := by
  let e := graphFrame m
  let Z := fun z : Ambient m => C.frame.linearIsometryEquiv.symm (e.symm (W (e (C.frame z))))
  obtain ⟨hd,hk,hz⟩ := chart_pullback_properties Ω C W hw hc hs
  have h1 := (local_bulk_transport Ω C W hw hc hs).2.2
  have h2 := (epigraph_divergence (base Ω C) C.graphFunction C.constant C.graph_lipschitz
    a ha Z hd hk hz).2.2
  have h3 := (P102.U4.GraphArea.flux m (base Ω C) C.graphFunction C.constant
    C.graph_lipschitz a ha Z).2
  refine (h1.trans (h2.trans h3.symm)).trans ?_
  have hemb : MeasurableEmbedding (fun z => e (C.frame z)) :=
    e.toHomeomorph.measurableEmbedding.comp C.frame.toHomeomorph.measurableEmbedding
  have he : ∀ x ∉ patch Ω C, inner ℝ (W x) (ν x) = 0 := by
    intro x hx
    rw [show W x = 0 from Classical.byContradiction fun hn => hx (hs (subset_tsupport W hn)), inner_zero_left]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he, patch,
    ← chart_surface_map m e Ω C, hemb.integral_map]
  apply integral_congr_ae
  filter_upwards [hν] with z hz'
  change inner ℝ (Z z) (normalField a z) = inner ℝ (W _) (ν (graphFrame m (C.frame z)))
  rw [hz']
  conv_rhs => rw [← (graphFrame m).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    ← C.frame.linearIsometryEquiv.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]

private lemma gradZero {n : ℕ} {v : Space n → ℝ} {x : Space n} (hx : x ∉ tsupport v) :
    gradient v x = 0 := by
  ext i
  change fderiv ℝ v x _ = 0
  rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]

private lemma gradCont {n : ℕ} {v : Space n → ℝ} (hv : ContDiff ℝ 1 v) :
    Continuous (gradient v) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (continuous_pi fun i =>
    (hv.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := coordinate n i)))

private lemma shiftDiv {n : ℕ} (F : Space n → Space n) (x b : Space n)
    (hf : DifferentiableAt ℝ F (x + b)) :
    divergence (fun y => F (y + b)) x = divergence F (x + b) := by
  apply Finset.sum_congr rfl
  intro i _
  have hi : DifferentiableAt ℝ (fun y => F y i) (x + b) :=
    DifferentiableAt.comp (g := PiLp.proj 2 (fun _ : Fin n => ℝ) i) (x+b) (ContinuousLinearMap.differentiableAt _) hf
  have hd := hi.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const b)
  rw [show fderiv ℝ (fun y => F (y + b) i) x = _ from hd.fderiv]
  rfl

include ha hν in
private lemma translated (F : Space (m+1) → Space (m+1)) (d v : Space (m+1) → ℝ)
    (hf : ContDiffOn ℝ 1 F ((Ω : Set _) ∩ patch Ω C))
    (hd : EqOn d (divergence F) ((Ω : Set _) ∩ patch Ω C))
    (hv : ContDiff ℝ 1 v) (hk : HasCompactSupport v) (hs : tsupport v ⊆ patch Ω C)
    (b : Space (m+1)) (hb : ∀ x ∈ closure (Ω : Set _) ∩ tsupport v,
        x + b ∈ (Ω : Set _) ∩ patch Ω C) :
    (∫ x in Ω, inner ℝ (F (x+b)) (gradient v x) + d (x+b) * v x) =
      ∫ x, v x * inner ℝ (F (x+b)) (ν x) ∂boundaryMeasure Ω := by
  let U := (Ω : Set _) ∩ patch Ω C
  have hu : IsOpen U := Ω.isOpen.inter (patchOpen Ω C)
  have ht : ContDiff ℝ 1 (fun x : Space (m+1) => x + b) := contDiff_id.add contDiff_const
  obtain ⟨Z,V,ho,hsub,_,hz,_,_,he⟩ := compact_localization
    (closure (Ω : Set _) ∩ tsupport v) ((fun x => x + b) ⁻¹' U) (fun x => F (x+b))
    (hk.inter_left isClosed_closure) (hu.preimage ht.continuous) (fun x hx => hb x hx)
    (hf.comp ht.contDiffOn (mapsTo_preimage _ _))
  let W := fun x => v x • Z x
  have hw : tsupport W ⊆ tsupport v := by
    apply closure_mono
    intro x hx h
    exact hx (show v x • Z x = 0 by rw [show v x = 0 from h,zero_smul])
  have h := chartIdentity Ω C a ha ν hν W (hv.smul hz)
    (hk.of_isClosed_subset (isClosed_tsupport W) hw) (hw.trans hs)
  refine Eq.trans ?_ (h.trans ?_)
  · apply setIntegral_congr_fun Ω.isOpen.measurableSet
    intro x hx
    dsimp only [W]
    refine Eq.trans ?_ (divergence_product Z v x (hz.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)).symm
    change _ = inner ℝ (Z x) (gradient v x) + divergence Z x * v x
    by_cases h : x ∈ tsupport v
    · have hK := And.intro (subset_closure hx) h
      have hh : Z =ᶠ[𝓝 x] fun y => F (y+b) :=
        eventually_of_mem (ho.mem_nhds (hsub hK)) fun y hy => he hy
      rw [divergence_congr_of_eventuallyEq hh, shiftDiv F x b
        ((hf.contDiffAt (hu.mem_nhds (hb x hK))).differentiableAt one_ne_zero),
        hd (hb x hK), hh.eq_of_nhds]
    · simp only [gradZero h, image_eq_zero_of_notMem_tsupport h, inner_zero_right, mul_zero]
  · apply integral_congr_ae
    filter_upwards [P102.Trace.Ordinary.boundaryMeasure_ae_frontier Ω] with x hx
    simp only [W, inner_smul_left, RCLike.conj_to_real]
    by_cases h : x ∈ tsupport v
    · rw [he (hsub ⟨frontier_subset_closure hx,h⟩)]
    · simp [image_eq_zero_of_notMem_tsupport h]

private lemma tube {K : Set (Space (m+1))} (hk : IsCompact K)
    (hs : K ⊆ closure (Ω : Set _) ∩ patch Ω C) :
    ∃ (b : Space (m+1)) (r : ℝ), 0 < r ∧
      (∀ t ∈ Ioc 0 r, ∀ x ∈ K, x + t • b ∈ (Ω : Set _) ∩ patch Ω C) ∧
      MapsTo (fun p : ℝ × Space (m+1) => p.2 + p.1 • b)
        (Icc 0 r ×ˢ K) (closure (Ω : Set _) ∩ patch Ω C) := by
  obtain ⟨b,hb⟩ := inward Ω C
  have hc : Continuous fun p : ℝ × Space (m+1) => p.2 + p.1 • b :=
    continuous_snd.add (continuous_fst.smul continuous_const)
  obtain ⟨U,V,hu,_,h0,hv,hp⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hk ((patchOpen Ω C).preimage hc)
    (by rintro ⟨t,x⟩ ⟨ht,hx⟩; change t = 0 at ht
        simpa [ht] using (hs hx).2)
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (h0 rfl)))
  have h : ∀ t ∈ Ioc 0 r, ∀ x ∈ K, x + t • b ∈ (Ω : Set _) ∩ patch Ω C := by
    intro t ht x hx
    have hq : x + t • b ∈ patch Ω C := hp (a := (t,x)) ⟨hr' (Ioc_subset_Icc_self ht),hv hx⟩
    exact ⟨hb x (hs hx) t ht.1 hq,hq⟩
  refine ⟨b,r,hr,h,?_⟩
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  change t ∈ Icc 0 r at ht
  rcases ht.1.eq_or_lt with ht'|ht'
  · simpa [← ht'] using hs hx
  · have hx' := h t ⟨ht',ht.2⟩ x hx
    exact ⟨subset_closure hx'.1,hx'.2⟩

private lemma slices {n : ℕ} {K : Set (Space n)} {I : Set ℝ}
    {E : Type} [TopologicalSpace E] {f : ℝ × Space n → E}
    (h : ContinuousOn f (I ×ˢ K)) :
    (∀ t ∈ I, ContinuousOn (fun x => f (t,x)) K) ∧
    (∀ x ∈ K, ContinuousOn (fun t => f (t,x)) I) :=
  ⟨fun _ ht => h.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨ht,hx⟩),
   fun _ hx => h.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht,hx⟩)⟩

theorem faceFlux : Spec.faceFlux := by
  intro m Ω C a ha ν F v hν Q S hf hF hd hv hk hs
  obtain ⟨d,hD,hd⟩ := hd
  let K := closure S ∩ tsupport v
  have hc : IsCompact K := hk.inter_left isClosed_closure
  have hq : K ⊆ patch Ω C := fun _ hx => hs hx.2
  obtain ⟨b,r,hr,hb,hm⟩ := tube Ω C hc (fun _ hx => ⟨hx.1,hq hx⟩)
  let T := fun p : ℝ × Space (m+1) => p.2 + p.1 • b
  have ht : Continuous T := continuous_snd.add (continuous_fst.smul continuous_const)
  have hft := hF.comp ht.continuousOn hm
  have hdt := hD.comp ht.continuousOn hm
  let B := fun t : ℝ => fun x : Space (m+1) =>
    inner ℝ (F (x+t • b)) (gradient v x) + d (x+t • b) * v x
  let A := fun t : ℝ => fun x : Space (m+1) => v x * inner ℝ (F (x+t • b)) (ν x)
  have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl,hr.le⟩
  have hbc : ContinuousOn (fun p : ℝ × Space (m+1) => B p.1 p.2) (Icc 0 r ×ˢ K) :=
    (hft.inner ((gradCont hv).comp continuous_snd).continuousOn).add
      (hdt.mul (hv.continuous.comp continuous_snd).continuousOn)
  have hbulk : Integrable (B 0) (volume.restrict S) ∧
      Tendsto (fun t => ∫ x in S, B t x) (𝓝[>] 0) (𝓝 (∫ x in S, B 0 x)) := by
    refine limitOn hc (lt_of_le_of_lt (Measure.restrict_le_self _)
      hc.measure_lt_top) hr B _ hbc.norm (fun _ _ => Eventually.of_forall fun _ => le_rfl)
      (fun t ht => ((slices hbc).1 t ht).aestronglyMeasurable hc.measurableSet)
      (fun x hx => (slices hbc).2 x hx 0 h0) ?_
    intro t
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    intro hn
    have hz : x ∉ tsupport v := fun h => hn ⟨subset_closure hx,h⟩
    simp [B,gradZero hz,image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨hn,hmeas,hnorm⟩ := normalData Ω C a ha ν hν
  have hbd : Integrable (A 0) (boundaryMeasure Ω) ∧
      Tendsto (fun t => ∫ x, A t x ∂boundaryMeasure Ω) (𝓝[>] 0)
        (𝓝 (∫ x, A 0 x ∂boundaryMeasure Ω)) := by
    have hle := Measure.restrict_mono hq (le_refl (boundaryMeasure Ω))
    refine limitOn hc ((measure_mono hq).trans_lt hn) hr A _
      ((hv.continuous.comp continuous_snd).continuousOn.norm.mul hft.norm) ?_ ?_ ?_ ?_
    · intro t _
      filter_upwards [ae_mono hle hnorm] with x hx
      dsimp only [A,Function.comp_apply,T]
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [hx,mul_one] using (norm_inner_le_norm (𝕜 := ℝ) (F (x + t • b)) (ν x))
    · intro t ht'
      exact hv.continuous.aestronglyMeasurable.mul
        ((((slices hft).1 t ht').aestronglyMeasurable hc.measurableSet).inner
          (hmeas.mono_measure hle))
    · intro x hx
      exact continuousWithinAt_const.mul
        (((slices hft).2 x hx 0 h0).inner continuousWithinAt_const)
    · intro t
      filter_upwards [P102.Trace.Ordinary.boundaryMeasure_ae_frontier Ω] with x hx
      intro hn'
      have hz : x ∉ tsupport v := fun h => hn' ⟨frontier_subset_closure hx,h⟩
      simp [A,image_eq_zero_of_notMem_tsupport hz]
  have heq := tendsto_nhds_unique_of_eventuallyEq hbulk.2 hbd.2
    (eventually_of_mem (Ioc_mem_nhdsGT hr) fun t ht' =>
      translated Ω C a ha ν hν F d v hf hd hv hk hs (t • b) (hb t ht'))
  have hbe : B 0 =ᵐ[volume.restrict S]
      (fun x => inner ℝ (F x) (gradient v x) + divergence F x * v x) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    by_cases h : x ∈ tsupport v
    · simp [B,hd (show x ∈ S ∩ Q from ⟨hx,hs h⟩)]
    · simp [B,image_eq_zero_of_notMem_tsupport h]
  refine ⟨hbulk.1.congr hbe, ?_, ?_⟩
  · simpa only [A,zero_smul,add_zero] using hbd.1
  · simpa only [A,zero_smul,add_zero] using (integral_congr_ae hbe).symm.trans heq

/-- Recover the regularity used above from the componentwise EQ01 convention.
This may be applied on a smaller open side containing the test patch. -/
theorem regularity_of_components {n : ℕ} (U : Domain n) (F : Space n → Space n)
    (h : Spatial.Spec.CkUpToBoundaryComponents U 1 F) :
    ContDiffOn ℝ 1 F (U : Set _) ∧ ContinuousOn F (closure (U : Set _)) ∧
    ∃ d : Space n → ℝ, ContinuousOn d (closure (U : Set _)) ∧
      EqOn d (divergence F) (U : Set _) := by
  constructor
  · exact (contDiffOn_piLp 2).mpr fun i => by simpa using (h i).1
  constructor
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i => (h i).2.1)
  have hp (i : Fin n) := (h i).2.2 ({i} : MultiIndex n) (by simp)
  choose g hg he using hp
  refine ⟨fun x => ∑ i, g i x, by apply continuousOn_finsetSum; exact fun i _ => hg i, ?_⟩
  intro x hx
  apply Finset.sum_congr rfl
  intro i _
  have hi := he i hx
  change g i x = P102.U4.multiPartial (fun y => F y i) {i} x at hi
  simpa only [P102.U4.multiPartial, Multiset.sort_singleton, P102.U4.partialWord] using hi

end FourVolumes.EQ01.FaceFlux
