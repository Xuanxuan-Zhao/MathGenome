import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FiberPolar
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneFrames
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable section
open MeasureTheory Set JointExpansions.AN19
open scoped ENNReal Matrix Matrix.Norms.Frobenius
namespace JointExpansions.AN16.FiberPolar
open RotationMeasure PlaneFrames
set_option maxHeartbeats 900000
variable {d n : ℕ}

private abbrev Rplus := Ioi (0 : ℝ)
private def radial (d : ℕ) (q : E n → ℝ≥0∞) (w : Direction n) :=
  ∫⁻ r, q (r.val • w.val) ∂Measure.volumeIoiPow (d-1)

private lemma radial_meas (q : E n → ℝ≥0∞) (hq : Measurable q) :
    Measurable (radial d q) :=
  (show Measurable (fun p : Direction n × Rplus => q (p.2.val • p.1.val)) by
    fun_prop).lintegral_prod_right

private lemma polar [NeZero n] (q : E n → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ x, q x ∂euclideanVolume n) = ∫⁻ w, radial n q w ∂surfaceMeasure n := by
  have : NullSingletonClass (euclideanVolume n) := by unfold euclideanVolume; infer_instance
  have := (PolarVolume.sphere n).1
  let e := (homeomorphUnitSphereProd (E n)).toMeasurableEquiv
  have h := (MeasurePreserving.symm e (PolarVolume.polar n)).lintegral_comp
    (hq.comp measurable_subtype_coe)
  rw [lintegral_prod _ (show Measurable (fun p => (q ∘ Subtype.val) (e.symm p)) from (hq.comp measurable_subtype_coe).comp e.symm.measurable).aemeasurable] at h
  simp only [Function.comp_apply] at h
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl q, restrict_compl_singleton] at h
  exact h.symm

private lemma weighted [NeZero n] (hd : 1 ≤ d) (hn : d < n)
    (q : E n → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ x, ENNReal.ofReal (weight d n x) * q x ∂euclideanVolume n) =
      ∫⁻ w, radial d q w ∂surfaceMeasure n := by
  rw [polar _ (by unfold weight; fun_prop)]
  refine lintegral_congr fun w => ?_
  unfold radial Measure.volumeIoiPow
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by unfold weight; fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun r => ?_
  have hr : 0 < r.val := r.property
  simp only [Pi.mul_apply, weight, norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere,
    mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  rw [show n-1 = d-1 + (n-d) by omega, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hr.ne')]

private def coord (W : Plane d n) : E d ≃ₗᵢ[ℝ] W.space :=
  (stdOrthonormalBasis ℝ (E d)).equiv (stdOrthonormalBasis ℝ W.space)
    (finCongr (by rw [W.rank]; simp [E]))

private def point (W : Plane d n) (p : O n × E d) : E n :=
  rotation p.1 (coord W p.2).val

private lemma point_meas (W : Plane d n) : Measurable (point W) :=
  ((op_cont.comp continuous_fst).clm_apply
    (continuous_subtype_val.comp ((coord W).continuous.comp continuous_snd))).measurable

private def frame (W : Plane d n) (Q : O n) : E d ≃ₗᵢ[ℝ] (rotatePlane Q W).space :=
  ((coord W).trans ((rotation Q).submoduleMap W.space)).trans
    (.ofEq _ _ (rotate_space Q W).symm)

private lemma descend [NeZero n] (W : Plane d n) {B : Type} [MeasurableSpace B]
    (g : Plane d n → B) (h : Measurable (fun Q => g (rotatePlane Q W))) : Measurable g := by
  obtain ⟨hc, _⟩ := haar n
  have he : Topology.IsEmbedding (@planeProjection d n) :=
    ⟨⟨rfl⟩, fun _ _ e => plane_ext (Submodule.starProjection_inj.mp e)⟩
  have := he.t2Space
  have := he.secondCountableTopology
  have hcomplete : CompleteSpace (O n) := complete_of_compact
  have : TopologicalSpace.IsCompletelyMetrizableSpace (O n) :=
    @MetricSpace.toIsCompletelyMetrizableSpace (O n) _ hcomplete
  have hproper : ProperSpace (O n) := @proper_of_compact (O n) _ hc
  have : SecondCountableTopology (O n) := @secondCountable_of_proper (O n) _ hproper
  have : PolishSpace (O n) := PolishSpace.mk
  have : StandardBorelSpace (O n) := standardBorel_of_polish
  exact ((orbit_cont W).measurable.measurable_comp_iff_of_surjective (move W)).mp h


private abbrev law (n : ℕ) := normalized (induced n)
private def embedDir (W : Plane d n) (w : Direction d) : Direction n :=
  ⟨(coord W w.val).val, by rw [mem_sphere_zero_iff_norm]; change ‖coord W w.val‖ = 1; simp⟩

private lemma average [NeZero n] [NeZero d] (hd : 1 ≤ d) (hn : d < n) (W : Plane d n)
    (q : E n → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ p, q (point W p) ∂(law n).prod (euclideanVolume d)) =
    area d / area n * ∫⁻ x, ENNReal.ofReal (weight d n x) * q x ∂euclideanVolume n := by
  obtain ⟨_, _, _, _, _, hp, _⟩ := haar n
  have := (PolarVolume.sphere d).1
  have := (PolarVolume.sphere n).1
  have hm : Measurable (fun p => q (point W p)) := hq.comp (point_meas W)
  let g := fun (Q : O n) (w : Direction d) => radial d q (act Q (embedDir W w))
  have he : Continuous (embedDir W) :=
    (continuous_subtype_val.comp ((coord W).continuous.comp continuous_subtype_val)).subtype_mk _
  have hg : Measurable (Function.uncurry g) :=
    (radial_meas q hq).comp (contAct.comp (continuous_fst.prodMk (he.comp continuous_snd))).measurable
  have : SFinite (euclideanVolume d) := by unfold euclideanVolume; infer_instance
  rw [weighted hd hn q hq, lintegral_prod _ hm.aemeasurable]
  trans ∫⁻ Q, ∫⁻ w, g Q w ∂surfaceMeasure d ∂law n
  · refine lintegral_congr fun Q => ?_
    rw [polar _ (show Measurable (fun x => q (point W (Q,x))) from
      hm.comp (measurable_const.prodMk measurable_id))]
    refine lintegral_congr fun w => lintegral_congr fun r => ?_
    simp only [point, embedDir, act, map_smul, Submodule.coe_smul_of_tower]
  rw [lintegral_lintegral_swap hg.aemeasurable]
  have inner (w : Direction d) : (∫⁻ Q, g Q w ∂law n) =
      (area n)⁻¹ * ∫⁻ v, radial d q v ∂surfaceMeasure n := by
    have a : MeasurePreserving (fun Q => act Q (embedDir W w)) (law n)
        (normalized (surfaceMeasure n)) :=
      ⟨(contAct.comp (continuous_id.prodMk continuous_const)).measurable, sphereOrbit _⟩
    exact (a.lintegral_comp (radial_meas q hq)).trans (lintegral_smul_measure _ _)
  simp_rw [inner]
  rw [lintegral_const, mul_comm, ← mul_assoc, div_eq_mul_inv]
  rfl

private def density (d n : ℕ) (x : E n) := ENNReal.ofReal (weight d n x)

private lemma dens_meas : Measurable (density d n) := by unfold density weight; fun_prop

private lemma law_map [NeZero n] [NeZero d] (hd : 1 ≤ d) (hn : d < n) (W : Plane d n) :
    ((law n).prod (euclideanVolume d)).map (point W) =
      (area d / area n) • (euclideanVolume n).withDensity (density d n) := by
  ext s hs
  let q := s.indicator (fun _ => (1 : ℝ≥0∞))
  have hq : Measurable q := measurable_const.indicator hs
  rw [← lintegral_indicator_fun_one hs, ← lintegral_indicator_fun_one hs]
  change (∫⁻ a, q a ∂_) = ∫⁻ a, q a ∂_
  rw [lintegral_map hq (point_meas W),
    lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ dens_meas hq]
  exact average hd hn W q hq


private lemma area_pos (n : ℕ) [NeZero n] : area n ≠ 0 := (PolarVolume.sphere n).2.2.ne'
private lemma area_fin (n : ℕ) [NeZero n] : area n ≠ ⊤ := by
  have := (PolarVolume.sphere n).1
  exact measure_ne_top _ _

private lemma bochner [NeZero n] [NeZero d] (hd : 1 ≤ d) (hn : d < n) (W : Plane d n)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (q : E n → B) (hq : StronglyMeasurable q)
    (hi : Integrable (fun x => weight d n x • q x) (euclideanVolume n)) :
    Integrable (q ∘ point W) ((law n).prod (euclideanVolume d)) ∧
    (∫ p, q (point W p) ∂(law n).prod (euclideanVolume d)) =
      (area d / area n).toReal • ∫ x, weight d n x • q x ∂euclideanVolume n := by
  have ht : ∀ᵐ x ∂euclideanVolume n, density d n x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he (x : E n) : (density d n x).toReal = weight d n x :=
    ENNReal.toReal_ofReal (by unfold weight; positivity)
  rw [← integrable_map_measure hq.aestronglyMeasurable (point_meas W).aemeasurable,
    ← integral_map (point_meas W).aemeasurable hq.aestronglyMeasurable, law_map hd hn,
    integral_smul_measure, integral_withDensity_eq_integral_toReal_smul dens_meas ht]
  simp_rw [he]
  refine ⟨Integrable.smul_measure ?_ (ENNReal.div_ne_top (area_fin d) (area_pos n)), trivial⟩
  rw [integrable_withDensity_iff_integrable_smul' dens_meas ht]
  simpa only [he] using hi

private lemma family {A : Type} [MeasurableSpace A] {μ : Measure A}
    (hd : 1 ≤ d) (hn : d < n) (W : Plane d n)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (P : A → Plane d n)
    (hp : MeasurePreserving P μ (c • planeProbability W)) :
    onSpaces μ d (c * (area d / area n)) (fun a => (P a).space) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨_, _, _, _, _, hprob, _⟩ := haar n
  have : NeZero d := ⟨by omega⟩
  have : SFinite (euclideanVolume d) := by unfold euclideanVolume; infer_instance
  let π := fun Q => rotatePlane Q W
  have hm : Measurable π := (orbit_cont W).measurable
  have he : planeProbability W = (law n).map π := rfl
  constructor
  · intro q hq
    let F := fun V : Plane d n => ∫⁻ z : V.space, q z.val ∂subspaceVolume V.space
    have hf (Q : O n) : F (π Q) = ∫⁻ z, q (point W (Q,z)) ∂euclideanVolume d :=
      ((frame W Q).measurePreserving.lintegral_comp
        (hq.comp measurable_subtype_coe)).symm
    have hq' : Measurable (fun p => q (point W p)) := hq.comp (point_meas W)
    have hF : Measurable F := by
      apply descend W
      change Measurable (fun Q => F (π Q))
      simp_rw [hf]
      exact hq'.lintegral_prod_right
    refine ⟨hF.comp hp.measurable, (hp.lintegral_comp hF).trans ?_⟩
    rw [lintegral_smul_measure, he, lintegral_map hF hm, smul_eq_mul, mul_assoc]
    simp_rw [hf]
    rw [← lintegral_prod _ hq'.aemeasurable, average hd hn]
    exact hq
  · intro B _ _ _ _ q hq hi
    let : MeasurableSpace B := borel B
    have : BorelSpace B := ⟨rfl⟩
    let F := fun V : Plane d n => ∫ z : V.space, q z.val ∂subspaceVolume V.space
    have hf (Q : O n) : F (π Q) = ∫ z, q (point W (Q,z)) ∂euclideanVolume d :=
      ((frame W Q).measurePreserving.integral_comp
        (frame W Q).toHomeomorph.measurableEmbedding (fun z => q z.val)).symm
    have hF : StronglyMeasurable F := by
      apply Measurable.stronglyMeasurable
      apply descend W
      change Measurable (fun Q => F (π Q))
      simp_rw [hf]
      exact ((hq.comp_measurable (point_meas W)).integral_prod_right').measurable
    obtain ⟨hint,heq⟩ := bochner hd hn W q hq hi
    change Integrable (F ∘ P) μ ∧ (∫ a, F (P a) ∂μ) = _
    rw [← integrable_map_measure hF.aestronglyMeasurable hp.measurable.aemeasurable,
      ← integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable, hp.map_eq,
      integral_smul_measure, he, integral_map hm.aemeasurable hF.aestronglyMeasurable,
      ENNReal.toReal_mul, mul_smul]
    constructor
    · apply Integrable.smul_measure _ hc
      rw [integrable_map_measure hF.aestronglyMeasurable hm.aemeasurable]
      simp_rw [Function.comp_def, hf]
      exact hint.integral_prod_left
    · simp_rw [hf]
      rw [← heq]
      exact congrArg (fun x : B => c.toReal • x) (integral_prod _ hint).symm

theorem planes : Expected.planes := by
  intro d n hd hn W
  simpa only [one_smul, one_mul, id_eq] using
    family hd hn W (c := 1) ENNReal.one_ne_top id
      (μ := planeProbability W) (by rw [one_smul]; exact MeasurePreserving.id _)

theorem offsets : Expected.offsets := by
  intro d n hd hn W
  obtain ⟨C,hC,hp⟩ := complement hd hn
  simpa only [one_mul, hC] using
    family (d := n-d) (by omega) (by omega) (C W) (c := 1) ENNReal.one_ne_top C
      (μ := planeProbability W) (by rw [one_smul]; exact hp W _)

private lemma oriented [NeZero n] (hd : 1 ≤ d) (hn : d < n) (P : Direction n → Plane d n)
    (hp : ∀ W, MeasurePreserving P (normalized (surfaceMeasure n)) (planeProbability W)) :
    onSpaces (surfaceMeasure n) d (area d) (fun v => (P v).space) := by
  have := (RotationMeasure.sphere n).1
  obtain ⟨v⟩ := nonempty_of_isProbabilityMeasure (normalized (surfaceMeasure n))
  have h := hp (P v)
  rw [← ENNReal.mul_div_cancel (b := area d) (area_pos n) (area_fin n)]
  apply family hd hn (P v) (area_fin n) P
  refine ⟨h.measurable, ?_⟩
  rw [← h.map_eq, normalized, Measure.map_smul _ h.measurable.aemeasurable,
    smul_smul, ← show area n = surfaceMeasure n univ from rfl, ENNReal.mul_inv_cancel (area_pos n) (area_fin n), one_smul]

theorem hyperplanes : Expected.hyperplanes := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨L,H,h,_,hp⟩ := directions hn
  simpa only [fun v => (h v).2.1] using oriented (by omega) (by omega) H hp

theorem lines : Expected.lines := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨L,H,h,hp,_⟩ := directions hn
  have hs : onSpaces (surfaceMeasure n) 1 2 (fun v => Submodule.span ℝ {v.val}) := by
    simpa only [fun v => (h v).1, show area 1 = 2 from PolarVolume.zeroSphere.2] using
      oriented le_rfl (by omega) L hp
  constructor
  · intro q hq
    have he (v : Direction n) : (∫⁻ t, q (t • v.val) ∂offsetVolume) =
        ∫⁻ z : Submodule.span ℝ {v.val}, q z.val ∂subspaceVolume _ :=
      (FiberVolume.unitLine v).lintegral_comp (hq.comp measurable_subtype_coe)
    simp_rw [he]
    exact hs.1 q hq
  · intro B _ _ _ _ q hq hi
    have he (v : Direction n) : (∫ t, q (t • v.val) ∂offsetVolume) =
        ∫ z : Submodule.span ℝ {v.val}, q z.val ∂subspaceVolume _ :=
      (FiberVolume.unitLine v).integral_comp
        (LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) v.val
          (by simp)).toHomeomorph.measurableEmbedding (fun z => q z.val)
    simp_rw [he]
    exact hs.2 q hq hi

end JointExpansions.AN16.FiberPolar
