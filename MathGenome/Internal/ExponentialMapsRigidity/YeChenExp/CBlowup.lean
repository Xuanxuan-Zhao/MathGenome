import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CBlowup
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDiffDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace YeChenExp

private lemma affine_hasDerivAt (x a z : ℂ) :
    HasDerivAt (fun w => x + a * w) a z := by
  simpa using ((hasDerivAt_id z).const_mul a).const_add x

private lemma affine_holomorphic (x a : ℂ) :
    D12Complex.HolomorphicOn univ (fun z => x + a * z) :=
  ⟨isOpen_univ, fun z _ => (affine_hasDerivAt x a z).differentiableAt⟩

private lemma affine_injective (x : ℂ) {a : ℂ} (ha : a ≠ 0) :
    Function.Injective (fun z => x + a * z) :=
  fun _ _ h => mul_left_cancel₀ ha (add_left_cancel h)

private lemma affine_continuous (x a : ℂ) : Continuous (fun z => x + a * z) := by
  fun_prop

private lemma affine_phase_norm {a : ℂ} (ha : a ≠ 0) :
    ‖starRingEnd ℂ a / a‖ = 1 := by
  rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr ha)]

private lemma affine_pullback (μ : ℂ → ℂ) (x a z : ℂ) :
    pullback (fun w => x + a * w) μ z = μ (x + a * z) * (starRingEnd ℂ a / a) := by
  change μ (x + a * z) * (starRingEnd ℂ (deriv (fun w => x + a * w) z) /
    deriv (fun w => x + a * w) z) = _
  rw [(affine_hasDerivAt x a z).deriv]

private lemma norm_affine_pullback_sub (μ : ℂ → ℂ) (x e : ℂ) {a : ℂ}
    (ha : a ≠ 0) (z : ℂ) :
    ‖pullback (fun w => x + a * w) μ z - μ e * (starRingEnd ℂ a / a)‖ =
      ‖μ (x + a * z) - μ e‖ := by
  rw [affine_pullback, ← sub_mul, norm_mul, affine_phase_norm ha, mul_one]

private lemma bounded_coefficient_integrable {μ : ℂ → ℂ}
    (hm : AEMeasurable μ planeArea) (hb : ∀ z, ‖μ z‖ ≤ 1)
    {K : Set ℂ} (hK : IsCompact K) : IntegrableOn μ K planeArea :=
  Measure.integrableOn_of_bounded hK.measure_lt_top.ne hm.aestronglyMeasurable
    (ae_of_all _ hb)

private lemma affine_pullback_integrable {μ : ℂ → ℂ}
    (hm : AEMeasurable μ planeArea) (hb : ∀ z, ‖μ z‖ ≤ 1)
    (x : ℂ) {a : ℂ} (ha : a ≠ 0) {K : Set ℂ} (hK : IsCompact K) :
    IntegrableOn (pullback (fun z => x + a * z) μ) K planeArea := by
  let S : ℂ → ℂ := fun z => x + a * z
  have hi := bounded_coefficient_integrable hm hb (hK.image (affine_continuous x a))
  have hweighted := (D12Complex.ConformalArea.integral_complex_changeOfVariables
    univ K S (affine_holomorphic x a) (affine_injective x ha).injOn
    hK.measurableSet.nullMeasurableSet (subset_univ K) μ hi).1
  have hderiv (z : ℂ) : deriv S z = a := (affine_hasDerivAt x a z).deriv
  simp only [hderiv] at hweighted
  have hscaled := hweighted.mul_const ((starRingEnd ℂ a / a) / (‖a‖ ^ 2 : ℝ))
  have hfun : pullback S μ = fun z =>
      μ (S z) * (↑(‖a‖ ^ 2 : ℝ) : ℂ) *
        ((starRingEnd ℂ a / a) / (‖a‖ ^ 2 : ℝ)) := by
    funext z
    rw [show pullback S μ z = μ (S z) * (starRingEnd ℂ a / a) from
      affine_pullback μ x a z]
    have hnonzero : (↑(‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
    field_simp
  rw [show (fun z => x + a * z) = S from rfl, hfun]
  exact hscaled

private lemma affine_integral_error_bound {μ : ℂ → ℂ}
    (hm : AEMeasurable μ planeArea) (hb : ∀ z, ‖μ z‖ ≤ 1)
    (x e : ℂ) {a : ℂ} (ha : a ≠ 0) {K : Set ℂ} (hK : IsCompact K)
    {R : ℝ} (hR : 0 < R) (himage : (fun z => x + a * z) '' K ⊆ disk e (R * ‖a‖)) :
    (∫ z in K, ‖pullback (fun w => x + a * w) μ z -
        μ e * (starRingEnd ℂ a / a)‖ ∂planeArea) ≤
      (Real.pi * R ^ 2) * meanNormError μ e (R * ‖a‖) := by
  let S : ℂ → ℂ := fun z => x + a * z
  let g : ℂ → ℝ := fun y => ‖μ y - μ e‖
  have hgi : ∀ {B : Set ℂ}, IsCompact B → IntegrableOn g B planeArea := by
    intro B hB
    exact ((bounded_coefficient_integrable hm hb hB).sub (integrableOn_const hB.measure_lt_top.ne)).norm
  have hdisk : IntegrableOn g (disk e (R * ‖a‖)) planeArea :=
    (hgi (isCompact_closedBall e (R * ‖a‖))).mono_set Metric.ball_subset_closedBall
  have hchange := (D12Complex.ConformalArea.integral_real_changeOfVariables
    univ K S (affine_holomorphic x a) (affine_injective x ha).injOn
    hK.measurableSet.nullMeasurableSet (subset_univ K) g
    (hgi (hK.image (affine_continuous x a)))).2
  have hderiv (z : ℂ) : deriv S z = a := (affine_hasDerivAt x a z).deriv
  simp only [hderiv] at hchange
  simp_rw [mul_comm _ (‖a‖ ^ 2), integral_const_mul] at hchange
  have hle := setIntegral_mono_set hdisk (ae_of_all _ fun y => norm_nonneg (μ y - μ e))
    (Filter.Eventually.of_forall himage)
  have ha' : 0 < ‖a‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)
  simp_rw [norm_affine_pullback_sub μ x e ha]
  change (∫ z in K, g (S z) ∂planeArea) ≤
    (Real.pi * R ^ 2) * ((∫ y in disk e (R * ‖a‖), g y ∂planeArea) /
      (Real.pi * (R * ‖a‖) ^ 2))
  have hfactor : Real.pi * R ^ 2 ≠ 0 :=
    ne_of_gt (mul_pos Real.pi_pos (sq_pos_of_pos hR))
  rw [mul_pow, ← mul_assoc, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hfactor]
  apply (le_div_iff₀ ha').2
  rw [mul_comm, ← hchange]
  exact hle

theorem uniformDifferentiationOn_singleton :
    Specs.YeChenExp.CBlowup.uniformDifferentiationOn_singleton_type := by
  intro μ p hp hunit
  refine ⟨singleton_nonempty p, isCompact_singleton, ?_, ?_, ?_⟩
  · simpa only [mem_singleton_iff, forall_eq]
  · exact Eventually.of_forall fun t => by simp
  · simpa only [image_singleton, csSup_singleton] using hp.2

theorem affine_blowup_error : Specs.YeChenExp.CBlowup.affine_blowup_error_type := by
  intro l μ E hm hb hE x a e ha hlim hdist he K hK
  obtain ⟨C, hC, hnear⟩ := hdist
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).1 hK.isBounded
  let R := C + max r 1
  have hR : 0 < R := add_pos hC (lt_of_lt_of_le zero_lt_one (le_max_right r 1))
  let radius : ℕ → ℝ := fun n => R * ‖a n‖
  have hrad : Tendsto radius l (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => mul_pos hR (norm_pos_iff.mpr (ha n))⟩
    simpa [radius] using (tendsto_const_nhds (x := R)).mul hlim.norm
  have htop := hE.2.2.2.2.comp hrad
  have hupper := (tendsto_const_nhds (x := Real.pi * R ^ 2)).mul htop
  apply squeeze_zero' (Eventually.of_forall fun n =>
    setIntegral_nonneg_of_ae (ae_of_all _ fun z => norm_nonneg _)) _ (by simpa using hupper)
  filter_upwards [hnear, hrad.eventually hE.2.2.2.1] with n hn hbd
  have himage : (fun z => x n + a n * z) '' K ⊆ disk (e n) (radius n) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ < max r 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hr hz :
      ‖z‖ < r).trans_le (le_max_left r 1)
    change dist (x n + a n * z) (e n) < radius n
    calc
      dist (x n + a n * z) (e n) ≤
          dist (x n + a n * z) (x n) + dist (x n) (e n) := dist_triangle _ _ _
      _ = ‖a n‖ * ‖z‖ + Metric.infDist (x n) E := by
        rw [(he n).2, dist_eq_norm, add_sub_cancel_left, norm_mul]
      _ ≤ ‖a n‖ * ‖z‖ + C * ‖a n‖ := add_le_add (le_refl _) hn
      _ < radius n := by
        dsimp [radius, R]
        rw [add_mul, add_comm (C * ‖a n‖), mul_comm (max r 1)]
        exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz' (norm_pos_iff.mpr (ha n))) (le_refl _)
  exact (affine_integral_error_bound hm hb (x n) (e n) (ha n) hK hR himage).trans
    (mul_le_mul_of_nonneg_left (le_csSup hbd (mem_image_of_mem _ (he n).1))
      (mul_nonneg Real.pi_pos.le (sq_nonneg R)))

theorem affine_blowup : Specs.YeChenExp.CBlowup.affine_blowup_type := by
  intro U μ E hm hb hE x a ha hlim hdist
  have hnearest (n : ℕ) : ∃ e ∈ E, dist (x n) e = Metric.infDist (x n) E := by
    obtain ⟨p, hp, hdist⟩ := hE.2.1.exists_infDist_eq_dist hE.1 (x n)
    exact ⟨p, hp, hdist.symm⟩
  choose e hmem he using hnearest
  let cₙ : ℕ → ℂ := fun n => μ (e n) * (starRingEnd ℂ (a n) / a n)
  have hcₙ (n : ℕ) : ‖cₙ n‖ = 1 := by
    rw [show cₙ n = μ (e n) * (starRingEnd ℂ (a n) / a n) from rfl,
      norm_mul, affine_phase_norm (ha n), hE.2.2.1 _ (hmem n), mul_one]
  let : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let phase : ℕ → Metric.sphere (0 : ℂ) 1 :=
    fun n => ⟨cₙ n, by simpa [Metric.mem_sphere, dist_zero_right] using hcₙ n⟩
  obtain ⟨c, hphase, _⟩ := ultralimit_existsUnique U.1 phase
  have hc : Tendsto cₙ (freeFilter U) (𝓝 (c : ℂ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hphase
  refine ⟨e, c, fun n => ⟨hmem n, he n⟩, ?_, hc, ?_⟩
  · exact (dist_zero_right (c : ℂ)).symm.trans (Metric.mem_sphere.mp c.property)
  intro K hK _
  have hfi (n : ℕ) := affine_pullback_integrable hm hb (x n) (ha n) hK
  have hcint : IntegrableOn (fun _ : ℂ => (c : ℂ)) K planeArea :=
    integrableOn_const hK.measure_lt_top.ne
  refine ⟨hcint, Eventually.of_forall fun n => ⟨subset_univ _, hfi n⟩, ?_⟩
  have herr := affine_blowup_error (freeFilter U) μ E hm hb hE x a e ha hlim hdist
    (fun n => ⟨hmem n, he n⟩) hK
  have hconst := (tendsto_const_nhds (x := planeArea.real K)).mul
    ((hc.sub (tendsto_const_nhds (x := (c : ℂ)))).norm)
  have hsum := herr.add hconst
  apply squeeze_zero (fun n => setIntegral_nonneg_of_ae (ae_of_all _ fun z => norm_nonneg _))
    _ (by simpa [cₙ] using hsum)
  intro n
  let f := pullback (fun z => x n + a n * z) μ
  have hvary : IntegrableOn (fun _ : ℂ => cₙ n) K planeArea :=
    integrableOn_const hK.measure_lt_top.ne
  have hchange := integral_mono ((hfi n).sub hcint).norm
    (((hfi n).sub hvary).norm.add (integrableOn_const hK.measure_lt_top.ne))
    (fun z => calc
      ‖f z - (c : ℂ)‖ = ‖(f z - cₙ n) + (cₙ n - (c : ℂ))‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖f z - cₙ n‖ + ‖cₙ n - (c : ℂ)‖ := norm_add_le _ _)
  simp only [Pi.add_apply] at hchange
  rw [integral_add ((hfi n).sub hvary).norm
    (integrableOn_const hK.measure_lt_top.ne), setIntegral_const, smul_eq_mul] at hchange
  exact hchange

end YeChenExp
