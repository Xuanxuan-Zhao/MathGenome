import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MDistortion
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Geo05.MCoefficients

open Geo05.MDistortion
open Geo0701.ModelIdentities (contDiff_s deriv_s_zero hasDerivAt_deriv_s s_div_tendsto s_pos s_zero)

theorem s_normalized (k : ℝ) :
    s k 0 = 0 ∧ deriv (s k) 0 = 1 ∧
      ∀ r : ℝ, HasDerivAt (deriv (s k)) (-k * s k r) r ∧
        deriv (deriv (s k)) r + k * s k r = 0 := by
  refine ⟨s_zero k, deriv_s_zero k, fun r => ⟨hasDerivAt_deriv_s k r, ?_⟩⟩
  rw [(hasDerivAt_deriv_s k r).deriv, neg_mul, neg_add_cancel]

theorem S_continuous (K N : ℝ) : Continuous (S K N) :=
  (contDiff_s _).continuous

theorem S_pos (K N r : ℝ) (hr : 0 < r) (hD : ENNReal.ofReal r < D K N) :
    0 < S K N r :=
  s_pos ((Geo0701.ModelFunctions.mem_comparisonInterval (K / (N - 1)) r).2 ⟨hr, hD⟩)

theorem w_continuous (K N : ℝ) (hN : 1 < N) : Continuous (w K N) :=
  (S_continuous K N).rpow_const fun _ => Or.inr (sub_nonneg.mpr hN.le)

theorem w_pos (K N r : ℝ) (hr : 0 < r) (hD : ENNReal.ofReal r < D K N) :
    0 < w K N r :=
  Real.rpow_pos_of_pos (S_pos K N r hr hD) _

theorem V_pos (K N r : ℝ) (hN : 1 < N) (hr : 0 < r)
    (hD : ENNReal.ofReal r < D K N) :
    IntervalIntegrable (w K N) volume 0 r ∧ 0 < V K N r := by
  have hi : IntervalIntegrable (w K N) volume 0 r :=
    (w_continuous K N hN).intervalIntegrable _ _
  refine ⟨hi, intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun u hu => ?_) hr⟩
  exact w_pos K N u hu.1 ((ENNReal.ofReal_le_ofReal hu.2.le).trans_lt hD)

private theorem scaled_lt_D {K N t r : ℝ} (ht : t < 1) (hr : 0 < r)
    (hD : ENNReal.ofReal r < D K N) : ENNReal.ofReal (t * r) < D K N :=
  (ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos (sub_pos.mpr ht) hr])).trans_lt hD

private theorem tau_of_pos_below {K N t r : ℝ} (hr : 0 < r)
    (hD : ENNReal.ofReal r < D K N) :
    tau K N t r = ENNReal.ofReal
      (t ^ (1 / N) * (S K N (t * r) / S K N r) ^ (1 - 1 / N)) := by
  simp [tau, hr.ne', hD.not_ge]

theorem tau_pos_finite (K N t r : ℝ) (_hN : 1 < N) (ht : 0 < t) (ht' : t < 1)
    (hr : 0 ≤ r) (hD : ENNReal.ofReal r < D K N) :
    0 < tau K N t r ∧ tau K N t r < ⊤ := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [tau, ht]
  rw [tau_of_pos_below hr hD]
  have hratio := div_pos (S_pos K N (t * r) (mul_pos ht hr) (scaled_lt_D ht' hr hD))
    (S_pos K N r hr hD)
  exact ⟨ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hratio _)),
    ENNReal.ofReal_lt_top⟩

theorem tau_rpow (K N t r : ℝ) (hN : 1 < N) (ht : 0 < t) (ht' : t < 1)
    (hr : 0 < r) (hD : ENNReal.ofReal r < D K N) :
    (tau K N t r).toReal ^ N = t * w K N (t * r) / w K N r := by
  have hN0 : N ≠ 0 := by linarith
  have hS := S_pos K N r hr hD
  have hSt := S_pos K N (t * r) (mul_pos ht hr) (scaled_lt_D ht' hr hD)
  have hratio := (div_pos hSt hS).le
  have hexp : (1 - 1 / N) * N = N - 1 := by field_simp
  rw [tau_of_pos_below hr hD, ENNReal.toReal_ofReal
    (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hratio _)),
    Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hratio _),
    ← Real.rpow_mul ht.le, ← Real.rpow_mul hratio, div_mul_cancel₀ 1 hN0, Real.rpow_one,
    hexp, Real.div_rpow hSt.le hS.le, w, w, mul_div_assoc]

/-- The radial power law in the extended nonnegative reals. -/
theorem tau_rpow_ennreal (K N t r : ℝ) (hN : 1 < N) (ht : 0 < t) (ht' : t < 1)
    (hr : 0 < r) (hD : ENNReal.ofReal r < D K N) :
    (tau K N t r) ^ N = ENNReal.ofReal (t * w K N (t * r) / w K N r) := by
  nth_rw 1 [← ENNReal.ofReal_toReal (tau_pos_finite K N t r hN ht ht' hr.le hD).2.ne]
  rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith : 0 ≤ N),
    tau_rpow K N t r hN ht ht' hr hD]

private theorem S_ratio_tendsto (K N t : ℝ) (ht : 0 < t) :
    Tendsto (fun r => S K N (t * r) / S K N r) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
  have hscale : Tendsto (fun r : ℝ => t * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous (fun r : ℝ => t * r) := continuous_const.mul continuous_id
      simpa only [mul_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos ht (show 0 < r from hr)
  have h : Tendsto (fun r => S K N r / r) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    s_div_tendsto (K / (N - 1))
  have h' : Tendsto (fun r => t * ((S K N (t * r) / (t * r)) / (S K N r / r)))
      (𝓝[>] (0 : ℝ)) (𝓝 t) := by
    simpa only [div_one, mul_one, Function.comp_apply, Pi.div_apply] using
      ((h.comp hscale).div h one_ne_zero).const_mul t
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := (show 0 < r from hr).ne'
  by_cases hs : S K N r = 0
  · simp [hs]
  field_simp [ht.ne', hr0, hs]

theorem tau_continuousOn (K N t : ℝ) (_hN : 1 < N) (ht : 0 < t) (ht' : t < 1) :
    ContinuousOn (tau K N t) {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r < D K N} := by
  let A := {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r < D K N}
  let B := {r : ℝ | 0 < r ∧ ENNReal.ofReal r < D K N}
  let F := fun v : ℝ => ENNReal.ofReal (t ^ (1 / N) * v ^ (1 - 1 / N))
  have hF (v : ℝ) (hv : v ≠ 0) : ContinuousAt F v :=
    ENNReal.continuous_ofReal.continuousAt.comp <|
      (Real.continuousAt_rpow_const v _ (Or.inl hv)).const_mul _
  have hS := S_continuous K N
  have hA : A ⊆ insert 0 B := by
    intro r hr
    rcases (show 0 ≤ r ∧ ENNReal.ofReal r < D K N from hr).1.eq_or_lt with rfl | hp
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨hp, hr.2⟩
  intro r hr
  rcases (show 0 ≤ r ∧ ENNReal.ofReal r < D K N from hr).1.eq_or_lt with rfl | hp
  · apply ContinuousWithinAt.mono _ hA
    apply continuousWithinAt_insert.mpr
    have h := (hF t ht.ne').tendsto.comp ((S_ratio_tendsto K N t ht).mono_left
      (nhdsWithin_mono _ (show B ⊆ Ioi 0 from fun _ hz => hz.1)))
    have hval : F t = tau K N t 0 := by
      simp only [F, tau, ite_true, ← Real.rpow_add ht]
      rw [show 1 / N + (1 - 1 / N) = 1 by ring, Real.rpow_one]
    rw [hval] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (tau_of_pos_below hu.1 hu.2).symm
  · have hRatio : ContinuousAt (fun u => S K N (t * u) / S K N u) r :=
      (hS.comp (continuous_const.mul continuous_id)).continuousAt.div hS.continuousAt
        (S_pos K N r hp hr.2).ne'
    have hv : S K N (t * r) / S K N r ≠ 0 := by
      exact (div_pos (S_pos K N (t * r) (mul_pos ht hp) (scaled_lt_D ht' hp hr.2))
        (S_pos K N r hp hr.2)).ne'
    have hc : ContinuousAt (fun u => F (S K N (t * u) / S K N u)) r :=
      (hF _ hv).comp (f := fun u => S K N (t * u) / S K N u) hRatio
    apply hc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ hr
    have hnear : ∀ᶠ u in 𝓝[A] r, u ∈ Ioi (0 : ℝ) :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hp)
    filter_upwards [hnear, self_mem_nhdsWithin] with u hu huA
    exact tau_of_pos_below hu huA.2

/-- A positive lower bound up to and across a finite cutoff, away from radius zero. -/
theorem tau_lower_bound_at_cutoff (K N t a R : ℝ) (hN : 1 < N) (ht : 0 < t) (ht' : t < 1)
    (ha : 0 < a) (haR : a ≤ R) (hD : D K N = ENNReal.ofReal R) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, a ≤ r → ENNReal.ofReal c ≤ tau K N t r := by
  have hR : 0 < R := ha.trans_le haR
  have hscaled (r : ℝ) (hr : r ∈ Icc a R) : 0 < S K N (t * r) := by
    apply S_pos K N (t * r) (mul_pos ht (ha.trans_le hr.1))
    rw [hD, ENNReal.ofReal_lt_ofReal_iff hR]
    exact (mul_le_mul_of_nonneg_left hr.2 ht.le).trans_lt (mul_lt_of_lt_one_left hR ht')
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_forall_le'
    ((S_continuous K N).comp (continuous_const.mul continuous_id)).continuousOn hscaled
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := R)).bddAbove_image
    (S_continuous K N).continuousOn
  let c := t ^ (1 / N) * (m / max 1 M) ^ (1 - 1 / N)
  have hMpos : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have hmM := div_pos hm hMpos
  refine ⟨c, mul_pos (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hmM _), ?_⟩
  intro r hr
  have hrpos := ha.trans_le hr
  by_cases hbelow : ENNReal.ofReal r < D K N
  · have hinterval : r ∈ Icc a R :=
      ⟨hr, ((ENNReal.ofReal_lt_ofReal_iff hR).1 (hD ▸ hbelow)).le⟩
    have hSr := S_pos K N r hrpos hbelow
    have hratio : m / max 1 M ≤ S K N (t * r) / S K N r :=
      div_le_div₀ (hscaled r hinterval).le (hmin r hinterval) hSr
        ((hM ⟨r, hinterval, rfl⟩).trans (le_max_right _ _))
    have hexp : 0 ≤ 1 - 1 / N := sub_nonneg.mpr
      ((div_le_iff₀ (show 0 < N by linarith)).2 (by simpa using hN.le))
    rw [tau_of_pos_below hrpos hbelow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hmM.le hratio hexp) (Real.rpow_nonneg ht.le _))
  · simp [tau, hrpos.ne', le_of_not_gt hbelow]

theorem tau_measurable (K N t : ℝ) : Measurable (tau K N t) := by
  have hp : Measurable (fun v : ℝ => v ^ (1 - 1 / N)) := by
    apply ContinuousOn.measurable_of_countable_compl (s := ({0} : Set ℝ)ᶜ)
    · intro v hv
      exact (Real.continuousAt_rpow_const v _ (Or.inl (show v ≠ 0 from hv))).continuousWithinAt
    · simpa only [compl_compl] using countable_singleton (0 : ℝ)
  have hS := S_continuous K N
  have hratio : Measurable (fun r => S K N (t * r) / S K N r) :=
    ((hS.comp (continuous_const.mul continuous_id)).measurable).div hS.measurable
  unfold tau
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite (measurableSet_le measurable_const ENNReal.measurable_ofReal)
      measurable_const (ENNReal.measurable_ofReal.comp ((hp.comp hratio).const_mul _)))

theorem D_mono (K N N' : ℝ) (hN : 1 < N) (hNN' : N ≤ N') : D K N ≤ D K N' := by
  rw [D_eq K N hN, D_eq K N' (hN.trans_le hNN')]
  by_cases hK : 0 < K
  · rw [ite_eq_left hK, ite_eq_left hK]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sub_le_sub_right hNN' 1) hK.le))
      Real.pi_pos.le)
  · simp [hK]

theorem tau_clamped (K N t L : ℝ) (hN : 1 < N) (ht : 0 < t) (ht' : t < 1)
    (hL : 0 ≤ L) (hD : ENNReal.ofReal L < D K N) :
    let f : ℝ → ℝ := fun r => (tau K N t (min (max 0 r) L)).toReal
    Continuous f ∧ (∃ M : ℝ, ∀ r : ℝ, |f r| ≤ M) ∧
      ∀ r ∈ Icc 0 L, ENNReal.ofReal (f r) = tau K N t r := by
  let c : ℝ → ℝ := fun r => min (max 0 r) L
  have hc : Continuous c := (continuous_const.max continuous_id).min continuous_const
  have hc_mem (r : ℝ) : c r ∈ Icc 0 L :=
    ⟨le_min (le_max_left _ _) hL, min_le_right _ _⟩
  have hsub : Icc 0 L ⊆ {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r < D K N} :=
    fun _ hr => ⟨hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt hD⟩
  have hfin (r : ℝ) (hr : r ∈ Icc 0 L) : tau K N t r ≠ ⊤ :=
    (tau_pos_finite K N t r hN ht ht' hr.1 (hsub hr).2).2.ne
  have hreal : ContinuousOn (fun r => (tau K N t r).toReal) (Icc 0 L) :=
    ENNReal.continuousOn_toReal.comp ((tau_continuousOn K N t hN ht ht').mono hsub) hfin
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hreal.abs
  change Continuous (fun r => (tau K N t (c r)).toReal) ∧
    (∃ M : ℝ, ∀ r : ℝ, |(tau K N t (c r)).toReal| ≤ M) ∧
    ∀ r ∈ Icc 0 L, ENNReal.ofReal (tau K N t (c r)).toReal = tau K N t r
  refine ⟨hreal.comp_continuous hc hc_mem, ⟨M, fun r => hM ⟨c r, hc_mem r, rfl⟩⟩, ?_⟩
  intro r hr
  have hcr : c r = r := by simp [c, max_eq_right hr.1, min_eq_left hr.2]
  rw [hcr, ENNReal.ofReal_toReal (hfin r hr)]

end Geo05.MCoefficients
