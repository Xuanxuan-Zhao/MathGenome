import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.HuiskenTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow Filter Set MeasureTheory
namespace IndexGeometry.GEO12.HuiskenTransport
open MeanVariation
open private intNE D spatial temporal dsmooth smoothRep firstRep slice gramPos gramChange
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

variable {M : Manifold} {m : ℕ} {F : ℝ → M → Ambient m} {I : Set ℝ} {t t₀ : ℝ}
set_option maxHeartbeats 1000000

private def metric {f : M → Ambient m} (hf : hypersurface f) : RiemannianMetric M where
  g x := (innerₗ (Ambient m)).compl₁₂
    (mfderiv M.model 𝓘(ℝ, Ambient m) f x).toLinearMap
    (mfderiv M.model 𝓘(ℝ, Ambient m) f x).toLinearMap
  symm x v w := real_inner_comm (differential f x w) (differential f x v)
  positive x v hv := by
    change 0 < ⟪differential f x v, differential f x v⟫_ℝ
    exact real_inner_self_pos.mpr (fun he => hv (hf.2.2.2 x (he.trans (map_zero
      (mfderiv M.model 𝓘(ℝ, Ambient m) f x)).symm)))
  smooth U _ X Y hX hY := by
    have aux (Z) (hz : VectorFieldOn M U Z) :
        ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ (fun x => differential f x (Z x)) U :=
      (contMDiff_snd_tangentBundle_modelSpace _ 𝓘(ℝ, Ambient m)).comp_contMDiffOn
        ((hf.2.2.1.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hz)
    exact (contMDiff_iff_contDiff.mpr (contDiff_inner (𝕜 := ℝ) (E := Ambient m))).comp_contMDiffOn
      ((aux X hX).prodMk_space (aux Y hY))

private def density (f : M → Ambient m) (x : M) (b : Frame M x) :=
  Real.sqrt (inducedGram f x b).det

/-- The moving Gaussian density relative to the unweighted volume of the fixed slice. -/
private def ratio (F : ℝ → M → Ambient m) (x₀ : Ambient m) (t₀ t s : ℝ) (x : M) :=
  weightedArea F x₀ t₀ x (basis x) s / density (F t) x (basis x)

private lemma ratio_eq (ht : hypersurface (F t)) (x₀ : Ambient m) (t₀ s : ℝ) (x : M)
    (b : Frame M x) :
    ratio F x₀ t₀ t s x = weightedArea F x₀ t₀ x b s / density (F t) x b := by
  have hn : |((basis x).toMatrix b).det| ≠ 0 :=
    by
      apply abs_ne_zero.mpr
      intro he
      have hh := gramPos ht x b
      rw [gramChange _ x (basis x) b, he] at hh
      simp at hh
  unfold ratio weightedArea density
  rw [gramChange (F s) x (basis x) b, gramChange (F t) x (basis x) b,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    mul_left_comm, mul_div_mul_left _ _ hn]

private lemma frame (a x : M) (hx : x ∈ (extChartAt M.model a).source) :
    ∃ b : Frame M x, ∀ i, b i = chartFrame a x i := by
  obtain ⟨e,he⟩ := isInvertible_mfderiv_extChartAt hx
  refine ⟨(Pi.basisFun ℝ (Fin M.dim)).map e.symm.toLinearEquiv, fun i => ?_⟩
  unfold chartFrame Geometry.extend components
  rw [mfderiv_extChartAt_self, ← he, ContinuousLinearMap.inverse_equiv]
  rfl

private abbrev e (a : M) := extChartAt M.model a
private def chartD (F : ℝ → M → Ambient m) (a : M) (q : ℝ × Model M) :=
  let x := (e a).symm q.2
  Real.sqrt (inducedGram (F q.1) x (chartFrame a x)).det

private lemma chartSmooth (h : smoothMCF I F) (ht : t ∈ I) (a : M) :
    ContDiffWithinAt ℝ 1 (chartD F a) (I ×ˢ univ) (t,e a a) := by
  let f := fun q : ℝ × Model M => F q.1 ((e a).symm q.2)
  let S := I ×ˢ (univ : Set (Model M))
  let p := (t,e a a)
  have hp : p ∈ S := ⟨ht,trivial⟩
  have hf : ContDiffWithinAt ℝ 3 f S p := smoothRep h ht a
  have hu := (uniqueDiffOn_convex h.1.convex (intNE h.1 h.2.1)).prod
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := Model M))
  have hd (i : Fin M.dim) : ContDiffWithinAt ℝ 1
      (fun q : ℝ × Model M => differential (F q.1) ((e a).symm q.2)
        (chartFrame a ((e a).symm q.2) i)) S p := by
    have hs := dsmooth (k := 1) ht hu (p := e a a) (f := f)
      (hf.of_le (by norm_num)) (0,components a a (basis a i))
    have he : ∀ᶠ q in 𝓝[S] p, ContDiffWithinAt ℝ 3 f S q := by
      simpa only [insert_eq_of_mem hp] using hf.eventually (by simp)
    have hy : ∀ᶠ q in 𝓝[S] p, q.2 ∈ (e a).target := by
      let _ := ModelWithCorners.Boundaryless.of_boundary_eq_empty (h.2.2.2 t ht).1.2.1
      have ha := extChartAt_target_mem_nhdsWithin (I := M.model) a
      rw [nhdsWithin_eq_nhds.mpr (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)] at ha
      exact mem_nhdsWithin_of_mem_nhds (continuousAt_snd ha)
    suffices ev : (fun q : ℝ × Model M => differential (F q.1) ((e a).symm q.2) (chartFrame a ((e a).symm q.2) i)) =ᶠ[𝓝[S] p] D I f (0,components a a (basis a i)) from
      hs.congr_of_eventuallyEq ev (ev.self_of_nhdsWithin hp)
    all_goals
      filter_upwards [he, hy, eventually_mem_nhdsWithin] with q hq hz hi
      have eq := (e a).right_inv hz
      have hz := (e a).map_target hz
      rw [firstRep (x := a) hz (by rw [eq]; exact (slice hi.1 hq).differentiableAt (by simp)), eq]
      have hc : components a ((e a).symm q.2) (chartFrame a ((e a).symm q.2) i) =
          components a a (basis a i) :=
        ((isInvertible_mfderiv_extChartAt hz).inverse_apply_eq.mp rfl).symm
      rw [hc]
      exact spatial hi.1 (hq.differentiableWithinAt (by simp)) _
  apply ContDiffWithinAt.sqrt
  · simp only [inducedGram, Matrix.det_apply', Matrix.of_apply]
    apply ContDiffWithinAt.sum
    intro σ _
    apply contDiffWithinAt_const.mul
    apply contDiffWithinAt_prod
    intro i _
    exact (hd _).inner ℝ (hd _)
  · obtain ⟨b,hb⟩ := frame a _ ((e a).map_target (mem_extChartAt_target a))
    apply ne_of_gt
    rw [← funext hb]
    exact gramPos (h.2.2.2 t ht).1 _ b

private lemma localSmooth (h : smoothMCF I F) (ht : t ∈ I) {s : ℝ} (hs : s ∈ I)
    (hlt : s < t₀) (x₀ : Ambient m) (a : M) :
    ContDiffWithinAt ℝ 1 (fun q : ℝ × Model M => ratio F x₀ t₀ t q.1 ((e a).symm q.2))
      (I ×ˢ univ) (s,e a a) := by
  let S := I ×ˢ (univ : Set (Model M))
  let p := (s,e a a)
  have hf : ContDiffWithinAt ℝ 1 (fun q : ℝ × Model M => F q.1 ((e a).symm q.2)) S p :=
    (smoothRep h hs a).of_le (by norm_num)
  have τ : ContDiffWithinAt ℝ 1 (fun q : ℝ × Model M => t₀ - q.1) S p :=
    contDiffWithinAt_const.sub contDiffWithinAt_fst
  have hτ := sub_pos.mpr hlt
  have hk : ContDiffWithinAt ℝ 1 (fun q : ℝ × Model M =>
      huiskenKernel x₀ t₀ q.1 (F q.1 ((e a).symm q.2))) S p := by
    unfold huiskenKernel
    exact ((contDiffWithinAt_const.mul τ).rpow_const_of_ne (by dsimp [p]; positivity)).mul
      ((((hf.sub contDiffWithinAt_const).norm_sq ℝ).neg.div (contDiffWithinAt_const.mul τ)
        (by dsimp [p]; positivity)).exp)
  have den : ContDiffWithinAt ℝ 1 (fun q : ℝ × Model M => chartD F a (t,q.2)) S p :=
    (chartSmooth h ht a).comp (f := fun q : ℝ × Model M => (t,q.2)) p (contDiffWithinAt_const.prodMk contDiffWithinAt_snd)
      (fun _ _ => ⟨ht,trivial⟩)
  have hn : chartD F a (t,e a a) ≠ 0 := by
    obtain ⟨b,hb⟩ := frame a _ ((e a).map_target (mem_extChartAt_target a))
    dsimp [chartD]
    rw [← funext hb]
    exact (Real.sqrt_pos.mpr (gramPos (h.2.2.2 t ht).1 _ b)).ne'
  have H := (hk.mul (chartSmooth h hs a)).div den hn
  have ev : (fun q : ℝ × Model M => ratio F x₀ t₀ t q.1 ((e a).symm q.2)) =ᶠ[𝓝[S] p]
      (fun q => huiskenKernel x₀ t₀ q.1 (F q.1 ((e a).symm q.2)) * chartD F a q /
        chartD F a (t,q.2)) := by
    let _ := ModelWithCorners.Boundaryless.of_boundary_eq_empty (h.2.2.2 t ht).1.2.1
    have ha := extChartAt_target_mem_nhdsWithin (I := M.model) a
    rw [nhdsWithin_eq_nhds.mpr (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)] at ha
    have hy : ∀ᶠ q in 𝓝[S] p, q.2 ∈ (e a).target :=
      mem_nhdsWithin_of_mem_nhds (continuousAt_snd ha)
    filter_upwards [hy] with q hq
    obtain ⟨b,hb⟩ := frame a _ ((e a).map_target hq)
    rw [ratio_eq (h.2.2.2 t ht).1 _ _ _ _ b]
    unfold weightedArea density chartD
    simp only [funext hb]
  exact H.congr_of_eventuallyEq ev (ev.self_of_nhdsWithin ⟨hs,trivial⟩)

private lemma transfer (u : ℝ → M → ℝ) (a : M) {s : ℝ} (hs : s ∈ I)
    (h : ContinuousWithinAt (fun q : ℝ × Model M => u q.1 ((e a).symm q.2))
      (I ×ˢ univ) (s,e a a)) :
    ContinuousWithinAt (Function.uncurry u) (I ×ˢ univ) (s,a) := by
  let g := fun q : ℝ × M => (q.1,e a q.2)
  have hg : ContinuousAt g (s,a) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt (I := M.model) a).comp (f := Prod.snd) continuousAt_snd)
  apply (h.comp (f := g) hg.continuousWithinAt
    (show MapsTo g (I ×ˢ univ) (I ×ˢ univ) from fun _ hq => ⟨hq.1,trivial⟩)).congr_of_eventuallyEq_of_mem _ ⟨hs,trivial⟩
  have ev : ∀ᶠ q in 𝓝[I ×ˢ (univ : Set M)] (s,a), q.2 ∈ (e a).source :=
    mem_nhdsWithin_of_mem_nhds (continuousAt_snd (extChartAt_source_mem_nhds a))
  filter_upwards [ev] with q hq
  exact congrArg (u q.1) ((e a).left_inv hq).symm

private def speed (I : Set ℝ) (u : ℝ → M → ℝ) (s : ℝ) (x : M) :=
  derivWithin (fun r => u r x) I s

private lemma regular (h : smoothMCF I F) (ht : t ∈ I) {s : ℝ} (hs : s ∈ I)
    (hlt : s < t₀) (x₀ : Ambient m) (a : M) :
    let u := ratio F x₀ t₀ t
    ContinuousWithinAt (Function.uncurry u) (I ×ˢ univ) (s,a) ∧
    ContinuousWithinAt (Function.uncurry (speed I u)) (I ×ˢ univ) (s,a) ∧
    DifferentiableWithinAt ℝ (fun r => u r a) I s := by
  let u := ratio F x₀ t₀ t
  let f := fun q : ℝ × Model M => u q.1 ((e a).symm q.2)
  let S := I ×ˢ (univ : Set (Model M))
  have hf : ContDiffWithinAt ℝ 1 f S (s,e a a) := localSmooth h ht hs hlt x₀ a
  have ui := uniqueDiffOn_convex h.1.convex (intNE h.1 h.2.1)
  refine ⟨transfer u a hs hf.continuousWithinAt, transfer _ a hs ?_, ?_⟩
  · have hp : (s,e a a) ∈ S := ⟨hs,trivial⟩
    have he : ∀ᶠ q in 𝓝[S] (s,e a a), ContDiffWithinAt ℝ 1 f S q := by
      simpa only [insert_eq_of_mem hp] using hf.eventually (by simp)
    have hd := dsmooth (k := 0) hs (ui.prod uniqueDiffOn_univ) hf (1,0)
    apply hd.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [he, eventually_mem_nhdsWithin] with q hq hi
    exact (temporal (f := f) (p := q.2) (hq.differentiableWithinAt (by simp))).derivWithin (ui _ hi.1)
  · have hd := (temporal (f := f) (p := e a a) (hf.differentiableWithinAt (by simp))).differentiableWithinAt
    simpa only [f, (e a).left_inv (mem_extChartAt_source a)] using hd

private lemma sliceCont (u : ℝ → M → ℝ) (ht : t ∈ I)
    (h : ∀ x, ContinuousWithinAt (Function.uncurry u) (I ×ˢ univ) (t,x)) :
    Continuous (u t) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (h x).tendsto.comp (show Tendsto (fun y => (t,y)) (𝓝 x) (𝓝[I ×ˢ univ] (t,x)) from
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ => ⟨ht,trivial⟩⟩)

/-- On a compact space, joint continuity of the time derivative at the reference
    slice bounds slopes on a common relative neighborhood, even at an endpoint. -/
private lemma integralDeriv [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (u : ℝ → M → ℝ) (hi : Convex ℝ I)
    (ht : t ∈ I) (hlt : t < t₀)
    (hc : ∀ s ∈ I, s < t₀ → Continuous (u s))
    (hd : ∀ s ∈ I, s < t₀ → ∀ x, DifferentiableWithinAt ℝ (fun r => u r x) I s)
    (hv : ∀ x, ContinuousWithinAt (Function.uncurry (speed I u)) (I ×ˢ univ) (t,x)) :
    HasDerivWithinAt (fun s => ∫ x, u s x ∂μ) (∫ x, speed I u t x ∂μ) I t := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (sliceCont _ ht hv).continuousOn
  let A := {q : ℝ × M | ‖speed I u q.1 q.2‖ < C + 1}
  have ha : A ∈ 𝓝ˢ[I ×ˢ univ] ({t} ×ˢ univ) := by
    change (∀ᶠ q in 𝓝ˢ[I ×ˢ (univ : Set M)] ({t} ×ˢ univ), q ∈ A)
    rw [nhdsSetWithin, eventually_inf_principal, eventually_nhdsSet_iff_forall]
    rintro ⟨s,x⟩ ⟨hs,_⟩
    obtain rfl : s = t := hs
    exact eventually_nhdsWithin_iff.mp ((hv x).norm.eventually
      (gt_mem_nhds ((hC x trivial).trans_lt (lt_add_one _))))
  obtain ⟨V,hV,hsub⟩ := generalized_tube_lemma_left isCompact_singleton isCompact_univ ha
  rw [nhdsSetWithin_singleton] at hV
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem hV (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)))
  let J := Metric.ball t δ ∩ I
  have hj : Convex ℝ J := (convex_ball _ _).inter hi
  have htj : t ∈ J := ⟨Metric.mem_ball_self hδ,ht⟩
  have ev : ∀ᶠ s in 𝓝[I \ {t}] t, s ∈ J ∧ s ≠ t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ),
      eventually_mem_nhdsWithin] with s hs hi'
    exact ⟨⟨hs,hi'.1⟩,hi'.2⟩
  let Q := fun s x => slope (fun r => u r x) t s
  have hQ (s) (hs : s ∈ J) : Continuous (Q s) := by
    simp only [Q,slope_def_field]
    exact ((hc s hs.2 (hball hs).2).sub (hc t ht hlt)).div_const _
  have bound (s) (hs : s ∈ J) (hne : s ≠ t) (x : M) : ‖Q s x‖ ≤ C + 1 := by
    have lip := hj.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => u r x) (f' := fun r => speed I u r x) (C := C + 1)
      (fun r hr => (hd r hr.2 (hball hr).2 x).hasDerivWithinAt.mono inter_subset_right)
      (fun r hr => le_of_lt (hsub (show (r,x) ∈ V ×ˢ univ from ⟨(hball hr).1,trivial⟩)))
      htj hs
    rw [show Q s x = _ from slope_def_field (fun r => u r x) t s, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr lip
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := Q)
    (f := speed I u t) (l := 𝓝[I \ {t}] t) (fun _ => C + 1)
    (ev.mono fun s hs => (hQ s hs.1).aestronglyMeasurable)
    (ev.mono fun s hs => ae_of_all _ (bound s hs.1 hs.2))
    (integrable_const _) (ae_of_all _ fun x =>
      hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht hlt x).hasDerivWithinAt)
  apply lim.congr'
  filter_upwards [ev] with s hs
  simp only [Q,slope_def_field, integral_div]
  rw [integral_sub ((hc s hs.1.2 (hball hs.1).2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((hc t ht hlt).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]

open scoped CompactlySupported
open private sumVolume from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration

/-- Apply the volume comparison on the chart sources only. -/
private lemma chartIntegral [CompactSpace M] {f : M → Ambient m} (hf : hypersurface f)
    (P : ChartPartition M) (u : C_c(M, ℝ)) (w : M → M → ℝ)
    (hw : ∀ a x, x ∈ (e a).source → ∀ b : Frame M x, (∀ i, b i = chartFrame a x i) →
      u x * density f x b = w a x) :
    P202.VolumeData.integral (IndexGeometry.GEO12.Transport.metric (metric hf)) u =
      Integration.chartSum P w := by
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  apply sumVolume _ K P u
  intro a x hx
  have he : x ∈ (e a).source := by rw [e,extChartAt_source]; exact hx
  obtain ⟨b,hb⟩ := frame a x he
  rw [← hw a x he b hb]
  unfold P202.VolumeData.gramMatrix
  have hm := IndexGeometry.GEO12.Transport.pairing_eq (metric hf)
  unfold IndexGeometry.GEO12.Transport.Matches at hm
  simp only [Support.Integration.frameCoords, hm, density, funext hb]
  rfl

/-- Integrate the framewise variation using the induced measure at time t. -/
theorem transport : Transport := by
  intro M m I F h P x₀ t₀ t ht hlt R hR
  let : CompactSpace M := h.1.1
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hf := (h.2.2.2.2 t ht).1
  let G := IndexGeometry.GEO12.Transport.metric (metric hf)
  obtain ⟨μ,_,fin,eq,_⟩ := P202.Geometry.RiemannianVolume.measure_chart_exists G
  let : IsFiniteMeasure μ := ⟨fin _ isCompact_univ⟩
  let u := ratio F x₀ t₀ t
  have hc (s) (hs : s ∈ I) (hl : s < t₀) : Continuous (u s) :=
    sliceCont u hs (fun x => (regular h.2 ht hs hl x₀ x).1)
  have hv (x : M) : ContinuousWithinAt (Function.uncurry (speed I u)) (I ×ˢ univ) (t,x) :=
    (regular h.2 ht ht hlt x₀ x).2.1
  have hd := integralDeriv μ u h.2.1.convex ht hlt hc
    (fun _ hs hl x => (regular h.2 ht hs hl x₀ x).2.2) hv
  have mass (s) (hs : s ∈ I) (hl : s < t₀) :
      gaussianMass P F x₀ t₀ s = ∫ x, u s x ∂μ := by
    let v : C_c(M, ℝ) := ⟨⟨u s,hc s hs hl⟩,HasCompactSupport.of_compactSpace _⟩
    symm
    refine (eq v).trans (chartIntegral hf P v (fun a x =>
      huiskenKernel x₀ t₀ s (F s x) * Real.sqrt (inducedGram (F s) x (chartFrame a x)).det) ?_)
    intro a x _ b hb
    change ratio F x₀ t₀ t s x * _ = _
    rw [ratio_eq hf _ _ _ _ b,div_mul_cancel₀ _ (show density (F t) x b ≠ 0 from (Real.sqrt_pos.mpr (gramPos hf x b)).ne'),
      ← funext hb]
    rfl
  have val : (∫ x, speed I u t x ∂μ) = weightedIntegral P (F t) x₀ t₀ t R := by
    let v : C_c(M, ℝ) := ⟨⟨speed I u t,sliceCont _ ht hv⟩,HasCompactSupport.of_compactSpace _⟩
    refine (eq v).trans (chartIntegral hf P v (fun a x =>
      R x * huiskenKernel x₀ t₀ t (F t x) * Real.sqrt (inducedGram (F t) x (chartFrame a x)).det) ?_)
    intro a x _ b hb
    have hu := uniqueDiffOn_convex h.2.1.convex (intNE h.2.1 h.2.2.1)
    have he : (fun s => u s x) = fun s => weightedArea F x₀ t₀ x b s / density (F t) x b :=
      funext fun s => ratio_eq hf _ _ _ _ b
    change derivWithin (fun s => u s x) I t * _ = _
    rw [he, ((hR x b).div_const (density (F t) x b)).derivWithin (hu t ht),
      div_mul_cancel₀ _ (show density (F t) x b ≠ 0 from (Real.sqrt_pos.mpr (gramPos hf x b)).ne'), ← funext hb, mul_assoc]
    rfl
  rw [← val]
  apply hd.congr_of_eventuallyEq _ (mass t ht hlt)
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)]
    with s hs hl
  exact mass s hs hl

end IndexGeometry.GEO12.HuiskenTransport
