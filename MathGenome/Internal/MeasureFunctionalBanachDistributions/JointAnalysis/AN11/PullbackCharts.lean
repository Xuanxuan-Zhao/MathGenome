import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.SmoothParameterIntegral
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PullbackCharts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestOrder
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestStages
import MathGenome.Internal.FourierSobolev.P102.U4.SmoothDistributionPullback
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open TopologicalSpace Set MeasureTheory P102.U4 Filter
open scoped ContDiff Topology
namespace JointAnalysis.AN11.PullbackCharts

variable {d m k : ℕ} {U : Opens (Space d)} {V : Opens (Space m)}

lemma support_subset (f : Space d → Space m) (hf : ContinuousOn f U) (hm : MapsTo f U V)
    (A : TestSpace ℂ U →L[ℂ] TestSpace ℂ V)
    (ha : ∀ φ, tsupport (A φ) ⊆ f '' tsupport φ) (u : DistributionSpace ℂ V) :
    relativeSupport (u.comp A) ⊆ (U : Set _) ∩ f ⁻¹' relativeSupport u := by
  rintro x ⟨hx, hn⟩
  refine ⟨hx, hm hx, fun hv => hn ?_⟩
  obtain ⟨W, ⟨ho, _, hw⟩, hxw⟩ := hv
  refine ⟨(U : Set _) ∩ f ⁻¹' W, ⟨hf.isOpen_inter_preimage U.isOpen ho, inter_subset_left, ?_⟩,
    hx, hxw⟩
  intro φ hφ
  apply hw (A φ)
  rintro y hy
  obtain ⟨z,hz,rfl⟩ := ha φ hy
  exact (hφ hz).2

lemma chart_subset {W : Opens (Space d)} (g : SmoothChart W U)
    (A : TestSpace ℂ U →L[ℂ] TestSpace ℂ W) (ha : g.HasTestTransportGraph A)
    (u : DistributionSpace ℂ W) :
    relativeSupport (u.comp A) ⊆ (U : Set _) ∩ g.toFun ⁻¹' relativeSupport u := by
  apply support_subset _ g.smooth.continuousOn g.mapsTo
  intro φ
  rw [show ⇑(A φ) = g.transportFunction φ from funext (ha φ)]
  exact g.tsupport_transport_subset φ

theorem charts : Charts := by
  refine ⟨smoothDistribution_construction, smoothDistribution_fixedSupportContinuity,
    smoothDistribution_regularCompatibility, ?_⟩
  intro d U V g A ha u
  apply Subset.antisymm (chart_subset g A ha u)
  let B := g.symm.testTransport (𝕜 := ℂ)
  have h := chart_subset g.symm B g.symm.testTransport_graph (u.comp A)
  have he : (u.comp A).comp B = u := by
    ext φ
    change u (A (B φ)) = u φ
    congr 1
    ext y
    rw [ha, show ⇑(B φ) = g.symm.transportFunction φ from rfl, ← g.transportFunction_comp]
    by_cases hy : y ∈ V
    · have hid : (g.comp g.symm).invFun =ᶠ[𝓝 y] id := by
        filter_upwards [V.isOpen.mem_nhds hy] with z hz using g.right_inv z hz
      simp only [SmoothChart.transportFunction, indicator_of_mem hy, SmoothChart.inverseJacobian,
        hid.fderiv_eq, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
        LinearMap.det_id, abs_one, one_smul]
      rw [hid.eq_of_nhds]; rfl
    · simp [SmoothChart.transportFunction, hy, φ.zero_on_compl hy]
  rw [he] at h
  rintro x ⟨hx,hy⟩
  have hh : g.invFun (g.toFun x) ∈ relativeSupport (u.comp A) := (h hy).2
  rwa [g.left_inv x hx] at hh

lemma base_cont (e : Split d m k) : Continuous (base e) := e.continuous.fst

theorem projectionRegular : ProjectionRegular := by
  intro d m k e he U V hm A ha f hf
  have h1 : LocallyIntegrableOn f V volume :=
    hf.continuousOn.locallyIntegrableOn V.isOpen.measurableSet
  have h2 : LocallyIntegrableOn (f ∘ base e) U volume :=
    (hf.continuousOn.comp (base_cont e).continuousOn hm).locallyIntegrableOn U.isOpen.measurableSet
  ext φ
  change regularDistribution V f (A φ) = regularDistribution U (f ∘ base e) φ
  rw [regularDistribution, regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral h1,
    TestFunction.integralAgainstBilinCLM_eq_integral h2]
  change (∫ y, A φ y * f y) = ∫ x, φ x * f (base e x)
  let q := fun p : Space m × Space k => φ (e.symm p) * f p.1
  have hem := e.toHomeomorph.measurableEmbedding
  have hi : Integrable q volume := by
    rw [← he.integrable_comp_emb hem]
    simp only [Function.comp_def, q, ContinuousLinearEquiv.symm_apply_apply]
    exact φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) h2
  have h := he.integral_comp hem q
  simp only [q, ContinuousLinearEquiv.symm_apply_apply] at h
  unfold base
  rw [h]
  refine Eq.trans ?_ (MeasureTheory.integral_prod q hi).symm
  unfold FiberGraph at ha
  simp only [ha, q, integral_mul_const]

def fiber (e : Split d m k) (φ : Space d → ℂ) (y : Space m) :=
  ∫ z : Space k, φ (e.symm (y,z))

lemma fiber_support (e : Split d m k) {φ : Space d → ℂ} (hc : HasCompactSupport φ) :
    tsupport (fiber e φ) ⊆ base e '' tsupport φ := by
  apply closure_minimal _ (hc.image (base_cont e)).isClosed
  intro y hy
  by_contra hn
  apply hy
  unfold fiber
  have hz (z : Space k) : φ (e.symm (y,z)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hn ⟨_, h, by simp [base]⟩
  simp [hz]

theorem projectionSupport : ProjectionSupport := by
  intro d m k e U V hm A ha u
  refine Subset.antisymm (support_subset _ (base_cont e).continuousOn hm A ?_ u) ?_
  · intro φ
    rw [show ⇑(A φ) = fiber e φ from funext (ha φ)]
    exact fiber_support e φ.hasCompactSupport
  rintro x ⟨hx,hy⟩
  refine ⟨hx, ?_⟩
  rintro ⟨W, ⟨ho, hw, hv⟩, hxw⟩
  have ht : e.symm ⁻¹' W ∈ 𝓝 ((e x).1, (e x).2) :=
    (ho.preimage e.symm.continuous).mem_nhds (by simpa using hxw)
  obtain ⟨B,hB,Z,hZ,hbz⟩ := mem_nhds_prod_iff.mp ht
  obtain ⟨r,hr,hz⟩ := Metric.mem_nhds_iff.mp hZ
  let b : ContDiffBump (e x).2 := ⟨r/4,r/2,by linarith,by linarith⟩
  have hb : tsupport (b.normed volume) ⊆ Z := by
    rw [b.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (show b.rOut < r from half_lt_self hr)).trans hz
  apply hy.2
  refine ⟨interior B ∩ V, ⟨isOpen_interior.inter V.isOpen, inter_subset_right, ?_⟩,
    mem_interior_iff_mem_nhds.mpr hB, hm hx⟩
  intro ψ hψ
  let q := fun t : Space d => b.normed volume (e t).2 • ψ (e t).1
  have htq : tsupport q ⊆ e.symm '' (tsupport ψ ×ˢ tsupport (b.normed volume)) := by
    apply closure_minimal _ ((ψ.hasCompactSupport.prod b.hasCompactSupport_normed).image
      e.symm.continuous).isClosed
    intro t ht
    refine ⟨e t, ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩, e.symm_apply_apply t⟩
    · intro h; exact ht (by simp [q,h])
    · intro h; exact ht (by simp [q,h])
  have hqw : tsupport q ⊆ W := by
    intro t ht
    obtain ⟨p,⟨hp,hp'⟩,rfl⟩ := htq ht
    exact hbz ⟨interior_subset (hψ hp).1,hb hp'⟩
  let φ : TestSpace ℂ U := ⟨q, (b.contDiff_normed.comp e.contDiff.snd).smul
    (ψ.contDiff.comp e.contDiff.fst), ((ψ.hasCompactSupport.prod b.hasCompactSupport_normed).image
      e.symm.continuous).of_isClosed_subset (isClosed_tsupport _) htq, hqw.trans hw⟩
  have heq : A φ = ψ := by
    ext y
    rw [ha]
    change (∫ z : Space k, q (e.symm (y,z))) = ψ y
    simp only [q, ContinuousLinearEquiv.apply_symm_apply, b.integral_normed_smul]
  rw [← heq]
  exact hv φ hqw

open private GeoEleven.partialTaylor_of_ambient from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.SmoothParameterIntegral

attribute [local instance] Measure.Subtype.measureSpace
def vertical (e : Split d m k) (x : Space d) := (e x).2

lemma fiber_calc (e : Split d m k) {φ : Space d → ℂ} (hs : ContDiff ℝ ∞ φ)
    {Z : Set (Space k)} (hz : IsCompact Z) (hp : vertical e '' tsupport φ ⊆ Z) :
    ContDiff ℝ ∞ (fiber e φ) ∧ ∀ n y, iteratedFDeriv ℝ n (fiber e φ) y =
      ∫ z : Z, iteratedFDeriv ℝ n (fun w => φ (e.symm (w,z.val))) y := by
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hz
  let : IsFiniteMeasure (volume : Measure Z) :=
    ⟨by rw [Measure.Subtype.volume_univ hz.measurableSet.nullMeasurableSet]; exact hz.measure_lt_top⟩
  let q := fun z : Z => fun w : Space m => φ (e.symm (w,z.val))
  have hq : GeoEleven.HasLocalPartialSmoothExtensions q univ := by
    intro p x _
    have hg : ContDiff ℝ ∞ (fun t : Space k × Space m => φ (e.symm (t.2,t.1))) :=
      hs.comp (e.symm.contDiff.comp (contDiff_snd.prodMk contDiff_fst))
    obtain ⟨D,hD⟩ := GeoEleven.partialTaylor_of_ambient
      (continuous_subtype_val (p := fun z => z ∈ Z) |>.continuousOn (s := univ))
      isOpen_univ hg.contDiffOn (mapsTo_univ _ (univ ×ˢ univ))
    exact ⟨univ,univ,q,D,isOpen_univ,mem_univ _,isOpen_univ,mem_univ _,hD,
      fun _ _ _ _ => rfl⟩
  obtain ⟨_,hc,hd⟩ := GeoEleven.integral_contDiffOn_and_iteratedFDerivWithin
    (volume : Measure Z) (a := fun _ => (1 : ℝ)) uniqueDiffOn_univ hq continuous_const
  have he : fiber e φ = fun y => ∫ z : Z, q z y := by
    funext y
    refine Eq.symm ((integral_subtype hz.measurableSet (fun z => φ (e.symm (y,z)))).trans ?_)
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hn
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => hn (hp ⟨_, h, by simp [vertical]⟩)
  rw [he]
  refine ⟨by simpa only [one_smul, contDiffOn_univ] using hc, fun n y => ?_⟩
  simpa only [one_smul, iteratedFDerivWithin_univ] using (hd n y (mem_univ _)).2

def horizontal (e : Split d m k) : Space m →L[ℝ] Space d :=
  e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)

lemma slice_estimate (e : Split d m k) {K : Compacts (Space d)} (φ : FixedSupport d ℂ K)
    (n : ℕ) (y : Space m) (z : Space k) :
    ‖iteratedFDeriv ℝ n (fun w => φ (e.symm (w,z))) y‖ ≤
      frechetSeminorm ℂ K n φ * ‖horizontal e‖ ^ n := by
  let a := e.symm (0,z)
  have he : (fun w => φ (e.symm (w,z))) = (fun t => φ (t + a)) ∘ horizontal e := by
    funext w
    change φ _ = φ (e.symm (w,0) + e.symm (0,z))
    rw [← map_add]; simp
  rw [he, ContinuousLinearMap.iteratedFDeriv_comp_right (horizontal e) (f := fun t => φ (t + a)) (i := n)
    (φ.contDiff.comp (contDiff_id.add contDiff_const)) _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [iteratedFDeriv_comp_add_right, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right
    (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ) (by positivity)

def fibers (e : Split d m k) (K : Compacts (Space d)) : Compacts (Space k) :=
  ⟨vertical e '' (K : Set (Space d)), K.isCompact.image e.continuous.snd⟩

def projected (e : Split d m k) (K : Compacts (Space d)) : Compacts (Space m) :=
  ⟨base e '' (K : Set (Space d)), K.isCompact.image (base_cont e)⟩

def cost (e : Split d m k) (K : Compacts (Space d)) (n : ℕ) :=
  ‖horizontal e‖ ^ n * (volume : Measure ↥(fibers e K)).real univ

lemma compact_integral_bound {Z : Set (Space k)} (hz : IsCompact Z)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Z → E)
    (a b : ℝ) (h : ∀ z, ‖f z‖ ≤ a * b) :
    ‖∫ z : Z, f z‖ ≤ b * (volume : Measure Z).real univ * a := by
  let : IsFiniteMeasure (volume : Measure Z) :=
    ⟨by rw [Measure.Subtype.volume_univ hz.measurableSet.nullMeasurableSet]; exact hz.measure_lt_top⟩
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall h)).trans
    (le_of_eq (by rw [mul_assoc, mul_comm a]))

lemma fiber_estimate (e : Split d m k) {K : Compacts (Space d)} (φ : FixedSupport d ℂ K)
    (n : ℕ) (y : Space m) :
    ‖iteratedFDeriv ℝ n (fiber e φ) y‖ ≤ cost e K n * frechetSeminorm ℂ K n φ := by
  have hz := (fibers e K).isCompact
  rw [(fiber_calc e φ.contDiff hz (image_mono φ.tsupport_subset)).2 n y]
  exact compact_integral_bound hz _ _ _ (fun z => slice_estimate e φ n y z.val)

lemma slice_integrable (e : Split d m k) {φ : Space d → ℂ} (hc : Continuous φ)
    (hs : HasCompactSupport φ) (y : Space m) :
    Integrable (fun z : Space k => φ (e.symm (y,z))) volume := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact hc.comp (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
  apply (hs.image e.continuous.snd).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hs.image e.continuous.snd).isClosed
  exact fun z hz => ⟨_, subset_tsupport φ hz, by simp⟩

lemma cost_nn (e : Split d m k) (K : Compacts (Space d)) (n : ℕ) : 0 ≤ cost e K n := by
  unfold cost
  positivity

def onStage (e : Split d m k) (K : Compacts (Space d)) :
    FixedSupport d ℂ K →L[ℂ] FixedSupport m ℂ (projected e K) :=
  let L : FixedSupport d ℂ K →ₗ[ℂ] FixedSupport m ℂ (projected e K) :=
    { toFun := fun φ => ⟨fiber e φ,
        (fiber_calc e φ.contDiff (fibers e K).isCompact (image_mono φ.tsupport_subset)).1,
        fun _ hx => image_eq_zero_of_notMem_tsupport fun h =>
          hx ((image_mono φ.tsupport_subset) (fiber_support e φ.hasCompactSupport h))⟩
      map_add' := by
        intro φ ψ
        ext y
        exact integral_add (slice_integrable e φ.contDiff.continuous φ.hasCompactSupport y)
          (slice_integrable e ψ.contDiff.continuous ψ.hasCompactSupport y)
      map_smul' := by intro c φ; ext y; exact integral_smul c (fun z => φ (e.symm (y,z))) }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ℂ (Space d) ℂ ⊤ K)
        (ContDiffMapSupportedIn.withSeminorms ℂ (Space m) ℂ ⊤ (projected e K)) L (.of_real fun n => ?_)
      refine ⟨{n}, cost e K n, fun φ => ?_⟩
      rw [Finset.sup_singleton]
      apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ
        (mul_nonneg (cost_nn e K n) (apply_nonneg _ _)) n (L φ)).mpr
      exact fun y _ => fiber_estimate e φ n y }

def onTest (e : Split d m k) (hm : MapsTo (base e) U V) (φ : TestSpace ℂ U) : TestSpace ℂ V :=
  ⟨fiber e φ, (fiber_calc e φ.contDiff (φ.hasCompactSupport.image e.continuous.snd)
      (Subset.refl _)).1,
    (φ.hasCompactSupport.image (base_cont e)).of_isClosed_subset (isClosed_tsupport _)
      (fiber_support e φ.hasCompactSupport),
    (fiber_support e φ.hasCompactSupport).trans (hm.mono_left φ.tsupport_subset).image_subset⟩

def fiberMap (e : Split d m k) (hm : MapsTo (base e) U V) :
    TestSpace ℂ U →L[ℂ] TestSpace ℂ V :=
  TestFunction.mkCLM ℂ (onTest e hm)
    (by
      intro φ ψ
      ext y
      exact integral_add (slice_integrable e φ.contDiff.continuous φ.hasCompactSupport y)
        (slice_integrable e ψ.contDiff.continuous ψ.hasCompactSupport y))
    (by intro c φ; ext y; exact integral_smul c (fun z => φ (e.symm (y,z))))
    (by
      intro K hK
      have hj : (projected e K : Set (Space m)) ⊆ V := (hm.mono_left hK).image_subset
      exact ((stageInclusion ℂ hj).comp (onStage e K)).continuous)

theorem projection : Projection := by
  intro d m k e U V hm
  refine ⟨fiberMap e hm, fun _ _ => rfl, ?_⟩
  intro K hK
  refine ⟨projected e K, (hm.mono_left hK).image_subset, onStage e K, rfl, fun _ => rfl, ?_⟩
  intro n
  let c := fun i : ℕ => cost e K i * (d : ℝ)^i
  have hc (i : ℕ) : 0 ≤ c i := mul_nonneg (cost_nn e K i) (by positivity)
  let C := ∑ i ∈ Finset.Iic n, c i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hc i
  refine ⟨C, hC, fun φ => ?_⟩
  apply (coordinateSeminormFormula m ℂ _ _ _ _ (mul_nonneg hC (apply_nonneg _ _))).mpr
  intro i hi a y _
  refine (coordinateEvaluationBound m i ℂ _ a).trans ((fiber_estimate e φ i y).trans ?_)
  calc
    _ ≤ cost e K i * ((d : ℝ)^i * coordinateSupSeminorm ℂ K i φ) :=
      mul_le_mul_of_nonneg_left (frechet_le_coordinateSup ℂ K i φ) (cost_nn _ _ _)
    _ = c i * coordinateSupSeminorm ℂ K i φ := (mul_assoc _ _ _).symm
    _ ≤ C * coordinateSupSeminorm ℂ K n φ :=
      mul_le_mul (Finset.single_le_sum (f := c) (fun j _ => hc j) (Finset.mem_Iic.mpr hi))
        (coordinateSupSeminorm_monotone ℂ K hi φ) (apply_nonneg _ _) hC

lemma complete_surjection (L : Space d →L[ℝ] Space m) (h : Function.Surjective L) :
    ∃ (k : ℕ) (T : Split d m k), ∀ t, (T t).1 = L t := by
  let f := L.toLinearMap
  obtain ⟨N,hN⟩ := Submodule.exists_isCompl f.ker
  let p := f.ker.projectionOnto N hN
  have hc : IsCompl f.ker p.ker := by
    rw [show p.ker = N from Submodule.ker_projectionOnto hN]
    exact hN
  let A := f.equivProdOfSurjectiveOfIsCompl p (LinearMap.range_eq_top.mpr h)
    (Submodule.range_projectionOnto hN) hc
  let B := (stdOrthonormalBasis ℝ f.ker).repr.toLinearEquiv
  exact ⟨Module.finrank ℝ f.ker, (A.trans ((LinearEquiv.refl ℝ _).prodCongr B)).toContinuousLinearEquiv,
    fun _ => rfl⟩

lemma volume_split (T : Split d m k) : ∃ e : Split d m k, MeasurePreserving e := by
  let E := WithLp 2 (Space m × Space k)
  let A := WithLp.prodContinuousLinearEquiv 2 ℝ (Space m) (Space k)
  have he : Module.finrank ℝ E = d := by
    rw [show Module.finrank ℝ E = Module.finrank ℝ (Space d) from
      (A.trans T.symm).toLinearEquiv.finrank_eq]
    simp [Space]
  let B := ((stdOrthonormalBasis ℝ E).reindex (finCongr he)).repr.symm
  exact ⟨B.toContinuousLinearEquiv.trans A,
    (WithLp.volume_preserving_ofLp _ _).comp B.measurePreserving⟩

lemma inverse_chart {G : Space d → Space d} (hg : ContDiffOn ℝ ∞ G U)
    {x : Space d} (hx : x ∈ U) {A : Space d ≃L[ℝ] Space d}
    (ha : HasFDerivAt G (A : Space d →L[ℝ] Space d) x) :
    ∃ (W P : Opens (Space d)) (g : SmoothChart P W),
      x ∈ W ∧ W ≤ U ∧ g.toFun = G := by
  have h := hg.contDiffAt (U.isOpen.mem_nhds hx)
  let H := h.toOpenPartialHomeomorph G ha (by simp)
  have hxs : x ∈ H.source := h.mem_toOpenPartialHomeomorph_source ha (by simp)
  let R := {t | (fderiv ℝ G t).IsInvertible}
  have hr : IsOpen ((U : Set _) ∩ R) :=
    (hg.continuousOn_fderiv_of_isOpen U.isOpen (by simp)).isOpen_inter_preimage
      U.isOpen ContinuousLinearMap.isOpen_setOfPred_isInvertible
  let W : Opens (Space d) := ⟨H.source ∩ ((U : Set _) ∩ R), H.open_source.inter hr⟩
  have hxw : x ∈ W := ⟨hxs,hx,A,ha.fderiv.symm⟩
  let P : Opens (Space d) := ⟨H.target ∩ H.symm ⁻¹' W,
    H.continuousOn_symm.isOpen_inter_preimage H.open_target W.isOpen⟩
  have hm : MapsTo H W P := fun t ht => ⟨H.map_source ht.1,
    show H.symm (H t) ∈ W by rwa [H.left_inv ht.1]⟩
  have hi : ContDiffOn ℝ ∞ H.symm P := by
    intro y hy
    have hw : H.symm y ∈ W := hy.2
    obtain ⟨L,hL⟩ := hw.2.2
    have hd := hg.contDiffAt (U.isOpen.mem_nhds hw.2.1)
    have hder : HasFDerivAt H (L : Space d →L[ℝ] Space d) (H.symm y) := by
      rw [hL]
      exact (hd.differentiableAt (by simp)).hasFDerivAt
    exact (H.contDiffAt_symm hy.1 hder hd).contDiffWithinAt
  exact ⟨W,P,⟨H,H.symm,hm,fun _ hy => hy.2,fun _ ht => H.left_inv ht.1,
    fun _ hy => H.right_inv hy.1,hg.mono (fun _ ht => ht.2.1),hi⟩,
    hxw,fun _ ht => ht.2.1,rfl⟩

lemma restrict_chart {W P : Opens (Space d)} (g : SmoothChart P W) (Q : Opens (Space d))
    (hq : Q ≤ P) {x : Space d} (hx : x ∈ W) (hxq : g.toFun x ∈ Q) :
    ∃ (D : Opens (Space d)) (a : SmoothChart Q D), x ∈ D ∧ D ≤ W ∧ a.toFun = g.toFun := by
  let D : Opens (Space d) := ⟨(W : Set _) ∩ g.toFun ⁻¹' Q,
    g.smooth.continuousOn.isOpen_inter_preimage W.isOpen Q.isOpen⟩
  have hm : MapsTo g.invFun Q D := by
    intro y hy
    exact ⟨g.inv_mapsTo (hq hy), show g.toFun (g.invFun y) ∈ Q by rwa [g.right_inv _ (hq hy)]⟩
  exact ⟨D,⟨g.toFun,g.invFun,fun _ h => h.2,hm,fun t ht => g.left_inv t ht.1,
    fun y hy => g.right_inv y (hq hy),g.smooth.mono inter_subset_left,g.inv_smooth.mono hq⟩,
    ⟨hx,hxq⟩,inter_subset_left,rfl⟩

theorem localCharts : LocalCharts := by
  intro d m U V F hm hf x hx hs
  obtain ⟨k,T,hT⟩ := complete_surjection (fderiv ℝ F x) hs
  obtain ⟨e,he⟩ := volume_split T
  let L := (ContinuousLinearMap.snd ℝ (Space m) (Space k)).comp T.toContinuousLinearMap
  let G := fun t => e.symm (F t, L t)
  have hg : ContDiffOn ℝ ∞ G U :=
    e.symm.contDiff.comp_contDiffOn (hf.prodMk L.contDiff.contDiffOn)
  have hder : HasFDerivAt G ((T.trans e.symm) : Space d →L[ℝ] Space d) x := by
    have h1 := ((hf.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have ht : (fderiv ℝ F x).prod L = T.toContinuousLinearMap := by
      ext t
      · exact congrArg (fun z : Space m => z _) (hT t).symm
      · rfl
    have h2 := h1.prodMk L.hasFDerivAt
    rw [ht] at h2
    exact e.symm.hasFDerivAt.comp x h2
  obtain ⟨W,P,g,hxw,hw,hg'⟩ := inverse_chart hg hx hder
  have heq (t : Space d) : base e (g.toFun t) = F t := by simp [base,hg',G]
  let p := e (g.toFun x)
  have hp : e.symm ⁻¹' (P : Set _) ∈ 𝓝 (p.1,p.2) := by
    apply (P.isOpen.preimage e.symm.continuous).mem_nhds
    simpa [p] using g.mapsTo hxw
  obtain ⟨b,hb,z,hz,hbz⟩ := mem_nhds_prod_iff.mp hp
  let B : Opens (Space m) := ⟨interior b ∩ V, isOpen_interior.inter V.isOpen⟩
  let Z : Opens (Space k) := ⟨interior z,isOpen_interior⟩
  let Q : Opens (Space d) := ⟨e ⁻¹' ((B : Set _) ×ˢ (Z : Set _)),
    (B.isOpen.prod Z.isOpen).preimage e.continuous⟩
  have hq : Q ≤ P := by
    intro t ht
    have hmem : e.symm (e t) ∈ P :=
      hbz (show e t ∈ b ×ˢ z from ⟨interior_subset ht.1.1, interior_subset ht.2⟩)
    rwa [e.symm_apply_apply] at hmem
  have hxq : g.toFun x ∈ Q :=
    ⟨⟨mem_interior_iff_mem_nhds.mpr hb, show base e (g.toFun x) ∈ V by
      rw [heq]; exact hm hx⟩,mem_interior_iff_mem_nhds.mpr hz⟩
  obtain ⟨D,a,hxd,hd,ha⟩ := restrict_chart g Q hq hxw hxq
  refine ⟨k,e,D,Q,B,Z,a,he,hxd,hd.trans hw,fun _ h => h.2,rfl,?_⟩
  rw [ha]
  exact fun t _ => heq t

end JointAnalysis.AN11.PullbackCharts
