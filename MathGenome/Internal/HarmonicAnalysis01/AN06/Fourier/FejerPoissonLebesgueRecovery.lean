import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.CircleKernelDomination
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.BallDifferentiation
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.FejerPoissonLebesgueRecovery

/-! Fejér and Poisson recovery on the period-one circle. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace AN06.Fourier

open CircleKernelDominationSpec (μ)

local notation "UnitCircle" => CircleKernelDominationSpec.Circle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def realCoordinate : Euclidean 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    rw [norm_eq_sqrt_sum]
    change ‖x default‖ = _
    rw [Fintype.sum_unique, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private lemma realCoordinate_measurePreserving :
    MeasurePreserving realCoordinate volume volume :=
  (measurePreserving_funUnique (volume : Measure ℝ) (Fin 1)).comp
    (coordinates_measurePreserving 1)

private lemma periodOne_measurePreserving (a : ℝ) :
    MeasurePreserving (fun t : ℝ => (t : UnitCircle)) (volume.restrict (Ioc a (a + 1))) μ := by
  simpa only [inv_one, ENNReal.ofReal_one, one_smul] using P102.Periodic.interval_measure 1 a

/-- The pullback of a Haar-integrable function is integrable near every real point. -/
private lemma periodicLift_locallyIntegrable {f : UnitCircle → ℂ} (hf : Integrable f μ) :
    LocallyIntegrable (fun t : ℝ => f (t : UnitCircle)) volume := by
  intro x
  refine ⟨Ioc (x - 1 / 2) (x - 1 / 2 + 1), ?_, ?_⟩
  · exact mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Ioc_self
  · exact (periodOne_measurePreserving (x - 1 / 2)).integrable_comp_of_integrable hf

private lemma ae_periodicLift_lebesguePoints {f : UnitCircle → ℂ} (hf : Integrable f μ) :
    ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun r : ℝ =>
        (volume.real (ball x r))⁻¹ * ∫ y in ball x r, ‖f (y : UnitCircle) - f (x : UnitCircle)‖)
        (𝓝[>] 0) (𝓝 0) := by
  let e := realCoordinate.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := realCoordinate_measurePreserving
  let g : ℝ → ℂ := fun t => f (t : UnitCircle)
  have hg : LocallyIntegrable (g ∘ e) volume := by
    intro x
    obtain ⟨s, hs, hi⟩ := periodicLift_locallyIntegrable hf (e x)
    refine ⟨e ⁻¹' s, ?_, ?_⟩
    · exact realCoordinate.continuous.continuousAt.preimage_mem_nhds hs
    · exact (hmp.restrict_preimage_emb e.measurableEmbedding s).integrable_comp_of_integrable hi
  have hdiff := AN06.Maximal.ae_differentiation_by_balls (g ∘ e) hg
  filter_upwards [(hmp.symm e).quasiMeasurePreserving.ae hdiff] with x hx
  have ht := hx.1
  unfold AN06.Maximal.IsLebesguePoint Specs.AN06.Maximal.IsLebesguePoint at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro r
  have hball : e ⁻¹' ball x r = ball (e.symm x) r := by
    ext y
    change dist (e y) x < r ↔ dist y (e.symm x) < r
    have hd : dist (e y) (e (e.symm x)) = dist y (e.symm x) :=
      realCoordinate.dist_map y (e.symm x)
    rw [e.apply_symm_apply] at hd
    rw [hd]
  have hres := hmp.restrict_preimage measurableSet_ball (s := ball x r)
  rw [hball] at hres
  change (volume.real (ball (e.symm x) r))⁻¹ *
      (∫ y in ball (e.symm x) r, ‖g (e y) - g (e (e.symm x))‖) =
    (volume.real (ball x r))⁻¹ * ∫ y in ball x r, ‖g y - g x‖
  rw [e.apply_symm_apply,
    ← hmp.measureReal_preimage (s := ball x r) measurableSet_ball.nullMeasurableSet, hball]
  congr 1
  exact hres.integral_comp e.measurableEmbedding (fun y => ‖g y - g x‖)

private lemma lebesgueValue_of_periodicLift {f : UnitCircle → ℂ} (hf : Integrable f μ) (x : ℝ)
    (hx : Tendsto (fun r : ℝ =>
      (volume.real (ball x r))⁻¹ * ∫ y in ball x r, ‖f (y : UnitCircle) - f (x : UnitCircle)‖)
      (𝓝[>] 0) (𝓝 0)) : CircleLebesgueValue f (x : UnitCircle) (f (x : UnitCircle)) := by
  apply hx.congr'
  filter_upwards
    [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with r hrhalf
  change r < 1 / 2 at hrhalf
  let I := Ioc (x - 1 / 2) (x - 1 / 2 + 1)
  let q : ℝ → UnitCircle := fun t => (t : UnitCircle)
  have hI : I ⊆ closedBall x (1 / 2) := by
    rw [Real.closedBall_eq_Icc]
    intro y hy
    exact ⟨hy.1.le, by linarith [hy.2]⟩
  have hsmall : closedBall x r ⊆ I := by
    rw [Real.closedBall_eq_Icc]
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpre : q ⁻¹' closedBall (q x) r ∩ I = closedBall x r := by
    have h := AddCircle.coe_real_preimage_closedBall_inter_eq (p := (1 : ℝ)) (ε := r) I
      (by simpa using hI)
    simpa only [abs_one, ite_eq_left hrhalf, inter_eq_left.mpr hsmall] using h
  have hmp := (periodOne_measurePreserving (x - 1 / 2)).restrict_preimage
    (s := closedBall (q x) r) measurableSet_closedBall
  change MeasurePreserving q ((volume.restrict I).restrict (q ⁻¹' closedBall (q x) r)) _ at hmp
  rw [Measure.restrict_restrict (hmp.measurable measurableSet_closedBall), hpre] at hmp
  let err : UnitCircle → ℝ := fun t => ‖f t - f (q x)‖
  have hErr : Integrable err μ := (hf.sub (integrable_const _)).norm
  have hIntegral : (∫ t in closedBall x r, err (q t)) =
      ∫ t in closedBall (q x) r, err t ∂μ := by
    rw [← hmp.map_eq]
    apply (integral_map hmp.aemeasurable _).symm
    rw [hmp.map_eq]
    exact hErr.aestronglyMeasurable.restrict
  have hVolume : volume.real (closedBall x r) = μ.real (closedBall (q x) r) := by
    have hm := congrArg (fun ν : Measure UnitCircle => ν.real univ) hmp.map_eq
    simpa only [measureReal_def, Measure.map_apply hmp.measurable MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ] using hm
  have hAE : ball x r =ᵐ[(volume : Measure ℝ)] closedBall x r := by
    rw [Real.ball_eq_Ioo, Real.closedBall_eq_Icc]
    exact Ioo_ae_eq_Icc
  change (volume.real (ball x r))⁻¹ * (∫ y in ball x r, err (q y)) =
    (∫ t in closedBall (q x) r, err t ∂μ) / μ.real (closedBall (q x) r)
  rw [setIntegral_congr_set hAE, measureReal_congr hAE, hIntegral, hVolume, div_eq_mul_inv, mul_comm]

/-- Almost every point has the chosen representative's value as its Lebesgue value. -/
theorem ae_circle_lebesgue_points : FejerPoissonLebesgueRecoverySpec.AECircleLebesguePoints := by
  intro f hf
  let e := AddCircle.equivIoc (1 : ℝ) 0
  have hmp : MeasurePreserving (fun x : UnitCircle => ((e x : Ioc (0 : ℝ) (0 + 1)) : ℝ))
      μ (volume.restrict (Ioc (0 : ℝ) (0 + 1))) := by
    have hvol := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
    rw [ENNReal.ofReal_one, one_smul] at hvol
    change MeasurePreserving _ (AddCircle.haarAddCircle (T := 1)) _
    rw [← hvol]
    exact (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc 1)
  have hreal := (ae_periodicLift_lebesguePoints hf).filter_mono
    (ae_restrict_le (s := Ioc (0 : ℝ) (0 + 1)))
  filter_upwards [hmp.quasiMeasurePreserving.ae hreal] with x hx
  have h := lebesgueValue_of_periodicLift hf (e x) hx
  simpa only [e, AddCircle.coe_equivIoc] using h

/-- Both means recover the input almost everywhere with respect to Haar probability. -/
theorem ae_fejer_poisson_recovery : FejerPoissonLebesgueRecoverySpec.AEFejerPoissonRecovery := by
  intro f hf
  filter_upwards [ae_circle_lebesgue_points f hf] with x hx
  exact ⟨fejer_lebesgue_recovery f hf x (f x) hx,
    abel_radial_lebesgue_recovery f hf x (f x) hx⟩

theorem abel_lp_recovery : FejerPoissonLebesgueRecoverySpec.AbelLpRecovery := by
  intro p hp hpfin f hf
  exact ⟨fun r hr hr1 => P102.Periodic.abel_memLp 1 hr hr1 f p,
    P102.Periodic.abel_memLp_limit 1 hp hpfin.ne hf⟩

theorem abel_uniform_recovery : FejerPoissonLebesgueRecoverySpec.AbelUniformRecovery := by
  intro f hf
  exact P102.Periodic.abel_uniform_recovery 1 ⟨f, hf⟩

theorem fejer_poisson_lebesgue_recovery :
    FejerPoissonLebesgueRecoverySpec.FejerPoissonLebesgueRecovery :=
  ⟨fejer_cesaro_eq_convolution, poissonKernel_formula, abelMean_eq_convolution,
    fejer_lebesgue_recovery, abel_radial_lebesgue_recovery, ae_fejer_poisson_recovery,
    circleSummation_maximal_bound, abel_nontangential_recovery, abel_lp_recovery,
    abel_uniform_recovery⟩

end AN06.Fourier
