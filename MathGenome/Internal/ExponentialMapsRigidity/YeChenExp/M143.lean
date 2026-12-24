import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M143
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoRadialLimit
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNoConstantLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra
import Mathlib.MeasureTheory.Function.Jacobian

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNoConstantLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MNoRadialLimit
noncomputable section

open Filter Set MeasureTheory Function
open scoped Topology
open Specs.YeChenExp
open Specs.YeChenExp.M143

namespace YeChenExp

private def multiplication (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

@[simp] private lemma multiplication_apply (a z : ℂ) : multiplication a z = a * z := rfl

private lemma multiplication_det (a : ℂ) : (multiplication a).det = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_apply]

private lemma multiplication_qmp {a : ℂ} (ha : a ≠ 0) :
    QuasiMeasurePreserving (fun z : ℂ => a * z) volume volume :=
  Measure.ContinuousLinearMap.quasiMeasurePreserving volume (multiplication a) (by
    rw [multiplication_det]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha))

private lemma integral_mul_argument {a : ℂ} {K : Set ℂ}
    (ha : a ≠ 0) (hK : MeasurableSet K) (f : ℂ → ℝ) :
    (∫ z in K, f (a * z)) = (∫ z in (fun z => a * z) '' K, f z) / ‖a‖ ^ 2 := by
  have hinj : Injective (fun z : ℂ => a * z) := fun _ _ h => mul_left_cancel₀ ha h
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
    hK (fun x _ => (multiplication a).hasFDerivAt.hasFDerivWithinAt (x := x))
    hinj.injOn f
  simp only [multiplication_apply, multiplication_det, abs_of_nonneg (sq_nonneg ‖a‖),
    smul_eq_mul, integral_const_mul] at h
  exact (eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))).mpr (by
    change _ = ∫ z in (multiplication a) '' K, f z
    rw [h, mul_comm])

private lemma phase_norm {a : ℂ} (ha : a ≠ 0) : ‖starRingEnd ℂ a / a‖ = 1 := by
  rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr ha)]

private lemma coeff_measurable {c : ℂ} {μ : ℂ → ℂ} (h : MRegime.MRegime c μ) :
    AEMeasurable μ volume := h.1.2.2.2.1.1

private lemma coeff_modulus {c : ℂ} {μ : ℂ → ℂ} (h : MRegime.MRegime c μ) :
    ∀ᵐ z ∂volume, ‖μ z‖ = 0 ∨ ‖μ z‖ = 1 := by
  obtain ⟨E, _, _, _, hE⟩ := h.1.2.2.2.1.2
  filter_upwards [hE] with z hz
  by_cases hzE : z ∈ E
  · right
    simpa [hzE] using hz
  · left
    simpa [hzE] using hz

private lemma scaled_modulus {c : ℂ} {μ : ℂ → ℂ} (h : MRegime.MRegime c μ)
    {a : ℂ} (ha : a ≠ 0) :
    ∀ᵐ z ∂volume, ‖scaledField μ a z‖ = 0 ∨ ‖scaledField μ a z‖ = 1 := by
  filter_upwards [(multiplication_qmp ha).ae (coeff_modulus h)] with z hz
  simpa only [scaledField, norm_mul, phase_norm ha, mul_one] using hz

private lemma scaled_integrable {c : ℂ} {μ : ℂ → ℂ} (h : MRegime.MRegime c μ)
    {a : ℂ} (ha : a ≠ 0) {K : Set ℂ} (hK : IsCompact K) :
    IntegrableOn (scaledField μ a) K volume := by
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  refine Integrable.of_bound ?_ 1 ?_
  · change AEStronglyMeasurable (fun z => μ (a * z) * _) _
    exact (((coeff_measurable h).comp_quasiMeasurePreserving (multiplication_qmp ha)).mul
      aemeasurable_const).aestronglyMeasurable.mono_ac Measure.restrict_le_self.absolutelyContinuous
  · apply ae_restrict_of_ae
    filter_upwards [scaled_modulus h ha] with z hz
    rcases hz with hz | hz <;> simp [hz]

private lemma integrable_constant {K : Set ℂ} (hK : IsCompact K) (a : ℂ) :
    IntegrableOn (fun _ => a) K volume := integrableOn_const hK.measure_lt_top.ne

private lemma tendsto_integral_mono {l : Filter ℕ} {F G : ℕ → ℝ}
    (hF : ∀ᶠ n in l, 0 ≤ F n) (hFG : ∀ᶠ n in l, F n ≤ G n)
    (hG : Tendsto G l (𝓝 0)) : Tendsto F l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG hF hFG

private lemma integrable_mul_argument {a : ℂ} {K : Set ℂ}
    (ha : a ≠ 0) (hK : MeasurableSet K) {f : ℂ → ℝ}
    (hf : IntegrableOn f ((fun z => a * z) '' K) volume) :
    IntegrableOn (fun z => f (a * z)) K volume := by
  have hinj : Injective (fun z : ℂ => a * z) := fun _ _ h => mul_left_cancel₀ ha h
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure ℂ) hK
    (fun x _ => (multiplication a).hasFDerivAt.hasFDerivWithinAt (x := x))
    hinj.injOn f).mp hf
  simp only [multiplication_apply, multiplication_det, abs_of_nonneg (sq_nonneg ‖a‖)] at h
  exact (integrable_smul_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)) (fun z => f (a * z))).mp h

private lemma integral_error_le {K : Set ℂ} {f g : ℂ → ℂ} {F G : ℂ → ℝ}
    (hf : IntegrableOn f K volume) (hg : IntegrableOn g K volume)
    (hF : IntegrableOn F K volume) (hG : IntegrableOn G K volume)
    (h : ∀ z ∈ K, ‖f z - g z‖ ≤ F z + G z) (hK : MeasurableSet K) :
    (∫ z in K, ‖f z - g z‖) ≤ (∫ z in K, F z) + ∫ z in K, G z := by
  rw [← integral_add hF hG]
  exact integral_mono_ae (hf.sub hg).norm (hF.add hG) ((ae_restrict_iff' hK).2 (ae_of_all _ h))

private def undoRotation (a : ℂ) : ℂ := (‖a‖ : ℂ) / a

private lemma undo_norm {a : ℂ} (ha : a ≠ 0) : ‖undoRotation a‖ = 1 := by
  simp [undoRotation, norm_ne_zero_iff.mpr ha]

private lemma undo_ne_zero {a : ℂ} (ha : a ≠ 0) : undoRotation a ≠ 0 := by
  intro h
  simpa [h] using undo_norm ha

private lemma scaled_undo (μ : ℂ → ℂ) {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    scaledField μ a (undoRotation a * z) * (starRingEnd ℂ (undoRotation a) / undoRotation a) =
      μ ((‖a‖ : ℂ) * z) := by
  have h : a * undoRotation a = (‖a‖ : ℂ) := by
    unfold undoRotation
    field_simp
  rw [scaledField, ← mul_assoc a, h, mul_assoc, div_mul_div_comm, ← map_mul, h]
  rw [show starRingEnd ℂ (‖a‖ : ℂ) = (‖a‖ : ℂ) from Complex.conj_ofReal _]
  simp [norm_ne_zero_iff.mpr ha]

private lemma rotate_limit {c : ℂ} {μ : ℂ → ℂ} (hμ : MRegime.MRegime c μ)
    {l : Filter ℕ} {s : ℕ → ℂ} (hs : ∀ n, s n ≠ 0)
    {D : Set ℂ} (hD : ∀ u : ℂ, ‖u‖ = 1 → ∀ z ∈ D, u * z ∈ D)
    {ν g : ℂ → ℂ} (hg : ∀ K : Set ℂ, IsCompact K → K ⊆ D → IntegrableOn g K volume)
    (hν : Field.LocallyL1ConvergesOn l (fun _ => D) D (fun n => scaledField μ (s n)) ν)
    {err : ℕ → ℝ} (herr : Tendsto err l (𝓝 0))
    (hpoint : ∀ n z, z ∈ D →
      ‖ν (undoRotation (s n) * z) *
        (starRingEnd ℂ (undoRotation (s n)) / undoRotation (s n)) - g z‖ ≤ err n) :
    Field.LocallyL1ConvergesOn l (fun _ => D) D
      (fun n z => μ ((‖s n‖ : ℂ) * z)) g := by
  intro K hK hKD
  have hKn := hg K hK hKD
  have hA (n : ℕ) : IntegrableOn (fun z => μ ((‖s n‖ : ℂ) * z)) K volume := by
    have hn : (‖s n‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hs n)
    have hphase : starRingEnd ℂ (‖s n‖ : ℂ) / (‖s n‖ : ℂ) = 1 := by
      rw [Complex.conj_ofReal, div_self hn]
    have heq : scaledField μ (‖s n‖ : ℂ) = fun z => μ ((‖s n‖ : ℂ) * z) := by
      funext z
      simp only [scaledField, hphase, mul_one]
    rw [← heq]
    exact scaled_integrable hμ hn hK
  refine ⟨hKn, Eventually.of_forall (fun n => ⟨hKD, hA n⟩), ?_⟩
  let L := (fun p : ℂ × ℂ => p.1 * p.2) '' (Base.T ×ˢ K)
  have hL : IsCompact L := ((isCompact_sphere (0 : ℂ) 1).prod hK).image (by fun_prop)
  have hLD : L ⊆ D := by
    rintro _ ⟨⟨u,z⟩, ⟨hu,hz⟩, rfl⟩
    exact hD u (by simpa [Base.T, Metric.mem_sphere, dist_zero_right] using hu) z (hKD hz)
  obtain ⟨hνL, hAL, hlim⟩ := hν hL hLD
  let B (n : ℕ) : ℝ := (∫ z in L, ‖scaledField μ (s n) z - ν z‖) +
    (volume K).toReal * err n
  have hB : Tendsto B l (𝓝 0) := by simpa [B] using hlim.add (tendsto_const_nhds.mul herr)
  apply tendsto_integral_mono (G := B) (Eventually.of_forall fun _ => integral_nonneg fun _ =>
    norm_nonneg _) _ hB
  filter_upwards [hAL] with n hn
  let u := undoRotation (s n)
  have hu : ‖u‖ = 1 := undo_norm (hs n)
  have hu0 : u ≠ 0 := undo_ne_zero (hs n)
  have hsub : (fun z => u * z) '' K ⊆ L := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(u,z), ⟨by simpa [Base.T, Metric.mem_sphere, dist_zero_right] using hu, hz⟩, rfl⟩
  let F := fun z => ‖scaledField μ (s n) z - ν z‖
  have hF : IntegrableOn F L volume := (hn.2.sub hνL).norm
  have hbound := integral_error_le (hA n) hKn
    (integrable_mul_argument hu0 hK.measurableSet (hF.mono_set hsub))
    (integrableOn_const (C := err n) hK.measure_lt_top.ne) (fun z hz => ?_) hK.measurableSet
  · calc
      _ ≤ (∫ z in K, F (u * z)) + ∫ _ in K, err n := hbound
      _ ≤ B n := by
        rw [integral_mul_argument hu0 hK.measurableSet, hu, one_pow, div_one, setIntegral_const]
        exact add_le_add (setIntegral_mono_set hF (ae_of_all _ fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall hsub)) (by simp [smul_eq_mul, Measure.real])
  · rw [← scaled_undo μ (hs n) z]
    let p := starRingEnd ℂ u / u
    calc
      _ ≤ ‖scaledField μ (s n) (u * z) * p - ν (u * z) * p‖ + ‖ν (u * z) * p - g z‖ :=
        by simpa only [dist_eq_norm] using
          dist_triangle (scaledField μ (s n) (u * z) * p) (ν (u * z) * p) (g z)
      _ ≤ _ := by
        rw [← sub_mul, norm_mul, phase_norm hu0, mul_one]
        exact add_le_add le_rfl (hpoint n z (hKD hz))


theorem no_scaled_radial_limit_conditional
    (hRadial : MNoRadialLimit.no_radial_limit_type) : no_scaled_radial_limit_type := by
  intro c μ Γ hμ hΓ l _ hl s hs hs0 ω hω h
  apply hRadial c μ Γ hμ hΓ l hl (fun n => ‖s n‖)
    (fun n => norm_pos_iff.mpr (hs n)) (by simpa using hs0.norm) ω hω
  refine rotate_limit hμ hs (ν := fun z => ω * (z / starRingEnd ℂ z))
    (g := fun z => ω * (z / starRingEnd ℂ z)) (err := fun _ => 0) ?_ ?_ h tendsto_const_nhds ?_
  · intro u hu z hz
    exact mul_ne_zero (norm_ne_zero_iff.mp (by simp [hu])) hz
  · intro K hK hKD
    exact (h hK hKD).1
  · intro n z hz
    let u := undoRotation (s n)
    have hu : u ≠ 0 := undo_ne_zero (hs n)
    have hz' : z ≠ 0 := hz
    have heq : ω * ((u * z) / starRingEnd ℂ (u * z)) * (starRingEnd ℂ u / u) =
        ω * (z / starRingEnd ℂ z) := by
      simp only [map_mul]
      field_simp [hu, hz']
    change ‖_ - _‖ ≤ (0 : ℝ)
    rw [heq, sub_self, norm_zero]

private lemma small_reciprocal_index (ε : ℝ) (hε : 0 < ε) (R : ℝ) :
    ∃ k : ℕ, 0 < k ∧ R ≤ k ∧ 1 / (k : ℝ) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (max R (1 / ε)))
  have hp : 0 < (k : ℝ) := (le_max_left _ _).trans_lt hk
  have hr : R < (k : ℝ) := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hk)
  have hq : 1 / ε < (k : ℝ) := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hk)
  refine ⟨k, by exact_mod_cast hp, hr.le, (div_lt_iff₀ hp).2 ?_⟩
  simpa [mul_comm] using (div_lt_iff₀ hε).mp hq

private lemma constant_subsequence {U : FreeUltrafilter} {r : ℕ → ℝ}
    {f : ℕ → ℂ → ℂ} {ω : ℂ} (hr : Tendsto r (freeFilter U) (𝓝 0))
    (h : Field.LocallyL1ConvergesOn (freeFilter U) (fun _ => univ) univ f (fun _ => ω)) :
    ∃ t : ℕ → ℕ, Tendsto (r ∘ t) atTop (𝓝 0) ∧
      Field.LocallyL1ConvergesOn atTop (fun _ => univ) univ (f ∘ t) (fun _ => ω) := by
  let K (k : ℕ) := Metric.closedBall (0 : ℂ) (k : ℝ)
  let A (k : ℕ) := {n | ‖r n‖ < 1 / (k : ℝ) ∧ IntegrableOn (f n) (K k) volume ∧
      (∫ z in K k, ‖f n z - ω‖) < 1 / (k : ℝ)}
  have hA (k : ℕ) (hk : 0 < k) : A k ∈ freeFilter U := by
    have hp : 0 < 1 / (k : ℝ) := by positivity
    obtain ⟨_, hfi, he⟩ := h (isCompact_closedBall (0 : ℂ) (k : ℝ)) (subset_univ _)
    have hr' := (Metric.tendsto_nhds.1 hr) _ hp
    have he' := (tendsto_order.1 he).2 _ hp
    filter_upwards [hr', hfi, he'] with n hn hi hj
    exact ⟨by simpa [dist_zero_right] using hn, hi.2, hj⟩
  obtain ⟨t, _, ht⟩ := subsequence_mem_eventually U A hA
  refine ⟨t, Metric.tendsto_nhds.2 (fun ε hε => ?_), ?_⟩
  · obtain ⟨k,hk,_,he⟩ := small_reciprocal_index ε hε 0
    filter_upwards [ht k hk] with n hn
    simpa [dist_zero_right] using hn.1.trans he
  · intro L hL _
    obtain ⟨R,hR⟩ := hL.isBounded.subset_closedBall 0
    refine ⟨integrable_constant hL ω, ?_, Metric.tendsto_nhds.2 (fun ε hε => ?_)⟩
    · obtain ⟨k,hk,hRk,_⟩ := small_reciprocal_index 1 one_pos R
      exact (ht k hk).mono fun n hn =>
        ⟨subset_univ _, hn.2.1.mono_set (hR.trans (Metric.closedBall_subset_closedBall hRk))⟩
    · obtain ⟨k,hk,hRk,he⟩ := small_reciprocal_index ε hε R
      filter_upwards [ht k hk] with n hn
      have hh : L ⊆ K k := hR.trans (Metric.closedBall_subset_closedBall hRk)
      have hi := (hn.2.1.sub (integrable_constant (isCompact_closedBall (0 : ℂ) (k : ℝ)) ω)).norm
      have hmono := setIntegral_mono_set hi (ae_of_all _ fun _ => norm_nonneg _)
        (Eventually.of_forall hh)
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hmono.trans_lt (hn.2.2.trans he)

theorem no_scaled_constant_limit_conditional
    (hConstant : MNoConstantLimit.no_constant_limit_type) : no_scaled_constant_limit_type := by
  intro c μ Γ hμ hΓ l _ hl s hs hs0 ω hω h
  let U₀ := Ultrafilter.of l
  let U : FreeUltrafilter := ⟨U₀, (Ultrafilter.of_le l).trans hl⟩
  have hUl : freeFilter U ≤ l := Ultrafilter.of_le l
  let u := fun n => undoRotation (s n)
  have hTc : IsCompact Base.T := isCompact_sphere _ _
  have huT : Base.T ∈ (U₀.map u).toFilter := by
    change ∀ᶠ n in U₀.toFilter, u n ∈ Base.T
    exact Eventually.of_forall fun n => by
      simpa [Base.T, Metric.mem_sphere, dist_zero_right] using undo_norm (hs n)
  obtain ⟨v,hv,hvu⟩ := hTc.ultrafilter_le_nhds' (U₀.map u) huT
  have hvu' : Tendsto u (freeFilter U) (𝓝 v) := hvu
  have hvn : ‖v‖ = 1 := by simpa [Base.T, Metric.mem_sphere, dist_zero_right] using hv
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by simp [hvn])
  let ω' := ω * (starRingEnd ℂ v / v)
  have hω' : ‖ω'‖ = 1 := by
    dsimp only [ω']
    rw [norm_mul, phase_norm hv0, mul_one]
    simpa [Base.T, Metric.mem_sphere, dist_zero_right] using hω
  have hωlim : Tendsto (fun n => ω * (starRingEnd ℂ (u n) / u n)) (freeFilter U) (𝓝 ω') :=
    tendsto_const_nhds.mul ((Complex.continuous_conj.continuousAt.tendsto.comp hvu').div hvu' hv0)
  have herr : Tendsto (fun n => ‖ω * (starRingEnd ℂ (u n) / u n) - ω'‖)
      (freeFilter U) (𝓝 0) := by simpa using (hωlim.sub (tendsto_const_nhds (x := ω'))).norm
  have hU : Field.LocallyL1ConvergesOn (freeFilter U) (fun _ => univ) univ
      (fun n => scaledField μ (s n)) (fun _ => ω) := by
    intro K hK hKD
    obtain ⟨hi,hj,hk⟩ := h hK hKD
    exact ⟨hi, hj.filter_mono hUl, hk.mono_left hUl⟩
  have hrot := rotate_limit hμ hs (D := univ) (g := fun _ => ω') (fun _ _ _ _ => mem_univ _)
    (fun _ hK _ => integrable_constant hK _) hU herr (fun _ _ _ => le_rfl)
  obtain ⟨t,ht,hconv⟩ := constant_subsequence (U := U) (r := fun n => ‖s n‖)
    (ω := ω') (by simpa using (hs0.mono_left hUl).norm) hrot
  exact hConstant c μ Γ hμ hΓ (fun n => ‖s (t n)‖) ω'
    (fun n => norm_pos_iff.mpr (hs (t n))) ht hω' hconv


private lemma constant_limit_unit {c : ℂ} {μ : ℂ → ℂ} (hμ : MRegime.MRegime c μ)
    {l : Filter ℕ} [l.NeBot] {s : ℕ → ℂ} (hs : ∀ n, s n ≠ 0)
    {a : ℂ} (ha : a ≠ 0)
    (h : Field.LocallyL1ConvergesOn l (fun _ => univ) univ
      (fun n => scaledField μ (s n)) (fun _ => a)) : a ∈ Base.T := by
  suffices ‖a‖ = 1 by simpa [Base.T, Metric.mem_sphere, dist_zero_right]
  by_contra hne
  let K := Metric.closedBall (0 : ℂ) 1
  let d := min ‖a‖ |1 - ‖a‖|
  have hK : IsCompact K := isCompact_closedBall _ _
  have hd : 0 < d := lt_min (norm_pos_iff.mpr ha)
    (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))
  have hvol : 0 < (volume K).toReal :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : ℂ) one_pos).ne' hK.measure_lt_top.ne
  obtain ⟨hi,hj,hk⟩ := h hK (subset_univ K)
  have hbound : ∀ᶠ n in l, (volume K).toReal * d ≤ ∫ z in K, ‖scaledField μ (s n) z - a‖ := by
    filter_upwards [hj] with n hn
    have heq : (∫ _ in K, d) = (volume K).toReal * d := by rw [setIntegral_const]; rfl
    rw [← heq]
    apply integral_mono_ae (integrableOn_const hK.measure_lt_top.ne) (hn.2.sub hi).norm
    filter_upwards [ae_restrict_of_ae (scaled_modulus hμ (hs n))] with z hz
    apply le_trans _ (abs_norm_sub_norm_le _ _)
    rcases hz with hz | hz
    · rw [hz, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)]
      exact min_le_left _ _
    · rw [hz]
      exact min_le_right _ _
  exact (not_le_of_gt (mul_pos hvol hd))
    (le_of_tendsto_of_tendsto tendsto_const_nhds hk hbound)

private lemma scaled_positive_mul (μ : ℂ → ℂ) (a : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    scaledField μ (a * (r : ℂ)) z = scaledField μ a ((r : ℂ) * z) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [scaledField, mul_assoc, map_mul, Complex.conj_ofReal]
  rw [mul_div_mul_right _ _ hr']

private lemma eventually_dilate_inside {l : Filter ℕ} {η : ℕ → ℝ}
    (hη : Tendsto η l (𝓝 0)) {K : Set ℂ} (hK : IsCompact K) {V : Set ℂ}
    (hV : V ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ n in l, (fun z : ℂ => (η n : ℂ) * z) '' K ⊆ V := by
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  have hR' : 0 < max R 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [(Metric.tendsto_nhds.1 hη) _ (div_pos hδ hR')] with n hn
  rintro _ ⟨z,hz,rfl⟩
  apply hδV
  have hzR0 : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  have hzR : ‖z‖ ≤ max R 1 := hzR0.trans (le_max_left _ _)
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real]
  exact (mul_le_mul_of_nonneg_left hzR (abs_nonneg _)).trans_lt
    ((lt_div_iff₀ hR').mp (by simpa [dist_zero_right, Real.norm_eq_abs] using hn))

theorem no_scaled_continuous_limit_conditional
    (hConstant : MNoConstantLimit.no_constant_limit_type) : no_scaled_continuous_limit_type := by
  intro c μ Γ hμ hΓ l _ hl s hs hs0 V ν hV hν hν0 h
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.1 hV
  let L := Metric.closedBall (0 : ℂ) (d / 2)
  have hL : IsCompact L := isCompact_closedBall _ _
  have hLV : L ⊆ V := (Metric.closedBall_subset_ball (by linarith : d / 2 < d)).trans hball
  have hLn : L ∈ 𝓝 (0 : ℂ) := Metric.closedBall_mem_nhds _ (by positivity)
  obtain ⟨hνL,hAL,hE⟩ := h hL hLV
  let E (n : ℕ) : ℝ := ∫ z in L, ‖scaledField μ (s n) z - ν z‖
  let η (n : ℕ) := √(√(E n + ‖s n‖))
  have hEn (n : ℕ) : 0 ≤ E n := integral_nonneg fun _ => norm_nonneg _
  have hηp (n : ℕ) : 0 < η n :=
    Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (hEn n)
      (norm_pos_iff.mpr (hs n))))
  have hη : Tendsto η l (𝓝 0) := by
    have ht : Tendsto (fun n => E n + ‖s n‖) l (𝓝 0) := by simpa using hE.add hs0.norm
    simpa [η, Function.comp_def] using
      (Real.continuous_sqrt.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp ht)
  have hrate (n : ℕ) : E n / η n ^ 2 ≤ η n ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos (hηp n))).2
    have hh : η n ^ 2 = √(E n + ‖s n‖) := Real.sq_sqrt (Real.sqrt_nonneg _)
    rw [hh, ← pow_two, Real.sq_sqrt (by positivity : 0 ≤ E n + ‖s n‖)]
    exact le_add_of_nonneg_right (norm_nonneg _)
  let t (n : ℕ) := s n * (η n : ℂ)
  have ht (n : ℕ) : t n ≠ 0 := mul_ne_zero (hs n) (by exact_mod_cast (hηp n).ne')
  have ht0 : Tendsto t l (𝓝 0) := by
    have hηC : Tendsto (fun n => (η n : ℂ)) l (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hη
    simpa [t] using hs0.mul hηC
  have hnew : Field.LocallyL1ConvergesOn l (fun _ => univ) univ
      (fun n => scaledField μ (t n)) (fun _ => ν 0) := by
    intro K hK _
    have hconst := integrable_constant hK (ν 0)
    have hint (n : ℕ) := scaled_integrable hμ (ht n) hK
    refine ⟨hconst, Eventually.of_forall fun n => ⟨subset_univ _, hint n⟩,
      (tendsto_order.2 ⟨fun ε hε => Eventually.of_forall (fun _ =>
        hε.trans_le (integral_nonneg fun _ => norm_nonneg _)), fun ε hε => ?_⟩)⟩
    let M := (volume K).toReal
    let δ := ε / (2 * (M + 1))
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hδM : M * δ < ε / 2 := by
      calc
        M * δ < (M + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
        _ = ε / 2 := by dsimp [δ]; field_simp
    have hη2 : Tendsto (fun n => η n ^ 2) l (𝓝 0) := by simpa using hη.pow 2
    have hnear : {z | ‖ν z - ν 0‖ < δ} ∈ 𝓝 (0 : ℂ) :=
      (Metric.tendsto_nhds.1 hν.tendsto _ hδ).mono fun _ hz => by simpa [dist_eq_norm] using hz
    filter_upwards [hAL, eventually_dilate_inside hη hK hLn,
      eventually_dilate_inside hη hK hnear, (tendsto_order.1 hη2).2 (ε / 2) (by positivity)]
      with n hn hnL hnNear hnη
    let r : ℂ := (η n : ℂ)
    have hr : r ≠ 0 := by
      dsimp [r]
      exact_mod_cast (hηp n).ne'
    let F := fun z => ‖scaledField μ (s n) z - ν z‖
    have hF : IntegrableOn F L volume := (hn.2.sub hνL).norm
    have hpoint (z : ℂ) (hz : z ∈ K) :
        ‖scaledField μ (t n) z - ν 0‖ ≤ F (r * z) + δ := by
      rw [show scaledField μ (t n) z = scaledField μ (s n) (r * z) from
        scaled_positive_mul μ _ (hηp n) z]
      have hzNear : ‖ν (r * z) - ν 0‖ < δ := hnNear ⟨z,hz,rfl⟩
      exact (by simpa only [dist_eq_norm, F] using
        dist_triangle (scaledField μ (s n) (r * z)) (ν (r * z)) (ν 0) :
        ‖scaledField μ (s n) (r * z) - ν 0‖ ≤ F (r * z) + ‖ν (r * z) - ν 0‖).trans
          (add_le_add le_rfl hzNear.le)
    have hi := integral_error_le (hint n) hconst
      (integrable_mul_argument hr hK.measurableSet (hF.mono_set hnL))
      (integrableOn_const (C := δ) hK.measure_lt_top.ne) hpoint hK.measurableSet
    have hmono := setIntegral_mono_set hF (ae_of_all _ fun _ => norm_nonneg _)
      (Eventually.of_forall hnL)
    have hchange : (∫ z in K, F (r * z)) ≤ η n ^ 2 := by
      rw [integral_mul_argument hr hK.measurableSet, show ‖r‖ = η n by
        simp [r, abs_of_pos (hηp n)]]
      exact (div_le_div_of_nonneg_right hmono (sq_nonneg _)).trans (hrate n)
    rw [setIntegral_const] at hi
    exact hi.trans_lt (by
      have hsum := add_le_add hchange (show (volume.real K) • δ ≤ M * δ from le_rfl)
      linarith)
  exact no_scaled_constant_limit_conditional hConstant c μ Γ hμ hΓ l hl t ht ht0 (ν 0)
    (constant_limit_unit hμ ht hν0 hnew) hnew

end YeChenExp

theorem _root_.«YeChenExp».«no_scaled_constant_limit» : _root_.«Specs».«YeChenExp».«M143».«no_scaled_constant_limit_type» :=
  @_root_.«YeChenExp».«no_scaled_constant_limit_conditional» (@_root_.«YeChenExp».«no_constant_limit»)
theorem _root_.«YeChenExp».«no_scaled_continuous_limit» : _root_.«Specs».«YeChenExp».«M143».«no_scaled_continuous_limit_type» :=
  @_root_.«YeChenExp».«no_scaled_continuous_limit_conditional» (@_root_.«YeChenExp».«no_constant_limit»)
theorem _root_.«YeChenExp».«no_scaled_radial_limit» : _root_.«Specs».«YeChenExp».«M143».«no_scaled_radial_limit_type» :=
  @_root_.«YeChenExp».«no_scaled_radial_limit_conditional» (@_root_.«YeChenExp».«no_radial_limit»)
