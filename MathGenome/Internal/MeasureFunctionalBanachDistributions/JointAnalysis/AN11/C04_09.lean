import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_09
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CriticalMoments
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PowerSharpness
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_07
import Mathlib.Analysis.SpecialFunctions.Exponential

open MeasureTheory TopologicalSpace Filter Metric P102.U4 P102.Fractional
open scoped ENNReal Topology
namespace JointAnalysis.AN11

/-- Compare the kth summand of exp k with its whole series. -/
private lemma seriesTerm {D a b : ℝ} (hD : 0 < D) (ha : 0 < a) (hb : 0 < b)
    (k : ℕ) (hk : 0 < k) :
    ((2 * D ^ a * b * Real.exp 1)⁻¹ ^ k / k.factorial) *
      (D * (b * k) ^ (1 / a)) ^ (a * k) ≤ (1/2 : ℝ) ^ k := by
  have hs := NormedSpace.expSeries_div_hasSum_exp (k : ℝ)
  have he : (k : ℝ)^k / k.factorial ≤ Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one, Real.exp_eq_exp_ℝ, ← hs.tsum_eq]
    exact hs.summable.le_tsum k (fun i _ => by positivity)
  rw [Real.rpow_mul_natCast (by positivity), Real.mul_rpow hD.le (by positivity),
    ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ ha.ne', Real.rpow_one]
  calc
    _ = (1 / 2 : ℝ)^k * (((k : ℝ)^k / k.factorial) / Real.exp 1 ^ k) := by
      simp only [mul_pow, inv_pow, div_pow, one_pow]
      field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 he)

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}

/-- Compare moment a*k to b*k so that even the first moment uses the high-q bound. -/
private lemma momentBound {f : X → E} (hf : AEStronglyMeasurable f μ)
    {C M a b : ℝ} (hC : 0 < C) (hM : 1 ≤ M) (hμ : μ Set.univ ≤ ENNReal.ofReal M)
    (ha : 1 ≤ a) (hb : a ≤ b) (k : ℕ) (hk : 0 < k)
    (h : eLpNorm f (ENNReal.ofReal (b * k)) μ ≤
      ENNReal.ofReal (C * (b * k) ^ (1 / a))) :
    (∫⁻ x, ‖f x‖ₑ ^ (a * k) ∂μ) ≤
      ENNReal.ofReal ((C * M * (b * k) ^ (1 / a)) ^ (a * k)) := by
  have h1 : 1 ≤ a * k := one_le_mul_of_one_le_of_one_le ha (by exact_mod_cast hk)
  have hab := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) k)
  have hpos : 0 < a * k := by linarith
  have hbpos : 0 < b * k := hpos.trans_le hab
  have hl := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hab) hf
  rw [ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_ofReal hbpos.le] at hl
  have hm : μ Set.univ ^ (1 / (a * k) - 1 / (b * k)) ≤ ENNReal.ofReal M := by
    refine (ENNReal.rpow_le_rpow hμ (sub_nonneg.mpr (one_div_le_one_div_of_le hpos hab))).trans ?_
    conv_rhs => rw [← ENNReal.rpow_one (ENNReal.ofReal M)]
    exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr hM)
      ((sub_le_self _ (by positivity)).trans ((div_le_one hpos).mpr h1))
  rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hpos, ← ENNReal.ofReal_rpow_of_nonneg
    (by positivity) hpos.le]
  apply ENNReal.rpow_le_rpow _ hpos.le
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hpos.le] at hl
  refine hl.trans ((mul_le_mul' h hm).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity), mul_right_comm]

/-- Tonelli followed by a geometric majorant for all terms of positive degree. -/
private lemma expBound {f : X → E} (hf : AEStronglyMeasurable f μ)
    {C M a b : ℝ} (hC : 0 < C) (hM : 1 ≤ M) (hμ : μ Set.univ ≤ ENNReal.ofReal M)
    (ha : 1 ≤ a) (hb : a ≤ b)
    (h : ∀ k : ℕ, 0 < k → eLpNorm f (ENNReal.ofReal (b * k)) μ ≤
      ENNReal.ofReal (C * (b * k) ^ (1 / a))) :
    (∫⁻ x, ENNReal.ofReal (Real.exp
      ((2 * (C * M) ^ a * b * Real.exp 1)⁻¹ * ‖f x‖ ^ a)) ∂μ) ≤
        ENNReal.ofReal (M + 2) := by
  have hb' : 0 < b := by linarith
  let c := (2 * (C * M) ^ a * b * Real.exp 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let F := fun (k : ℕ) (x : X) =>
    ENNReal.ofReal (c ^ k / k.factorial) * ‖f x‖ₑ ^ (a * k)
  have hF (x : X) : ENNReal.ofReal (Real.exp (c * ‖f x‖ ^ a)) = ∑' k, F k x := by
    have hs := NormedSpace.expSeries_div_hasSum_exp (c * ‖f x‖ ^ a)
    rw [Real.exp_eq_exp_ℝ, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun i => by positivity) hs.summable]
    apply tsum_congr
    intro k
    unfold F
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_mul_natCast (norm_nonneg _), mul_pow]
    congr 1
    ring
  have hm (k : ℕ) : AEMeasurable (F k) μ :=
    aemeasurable_const.mul (hf.enorm.pow_const _)
  change (∫⁻ x, ENNReal.ofReal (Real.exp (c * ‖f x‖ ^ a)) ∂μ) ≤ _
  simp_rw [hF]
  rw [lintegral_tsum hm, ENNReal.tsum_eq_add_tsum_ite 0,
    ENNReal.ofReal_add (by positivity) (by norm_num)]
  apply add_le_add
  · simpa [F] using hμ
  have hg : HasSum (fun k : ℕ => (1/2 : ℝ)^k) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  rw [← hg.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hg.summable]
  apply ENNReal.tsum_le_tsum
  intro k
  split
  · exact bot_le
  next hk =>
    have hk' := Nat.pos_of_ne_zero hk
    unfold F
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (momentBound hf hC hM hμ ha hb k hk' (h k hk')) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (seriesTerm (by positivity) (by linarith) hb' k hk')

theorem higherCriticalIntegrability : Expected.HigherCriticalIntegrability := by
  refine ⟨?_, criticalIntegrability⟩
  intro n 𝕜 _ Ω hΩ m hm hmd p hp hp1
  have hp' : 1 < p := by
    rw [hp, one_lt_div (by positivity : 0 < (m : ℝ))]
    exact_mod_cast hmd
  have hp0 : 0 < p := by linarith
  constructor
  · obtain ⟨C,hC,hq⟩ := criticalMoments 𝕜 Ω hΩ m hm hmd p hp
    let a := p / (p - 1)
    have ha : 1 ≤ a := (one_le_div (by linarith : 0 < p - 1)).mpr (by linarith)
    have he : 1 - 1 / p = 1 / a := by
      unfold a
      rw [one_div (p / (p - 1)), inv_div]
      field_simp
    have hB : Bornology.IsBounded (Ω : Set (Space (n+1))) := by
      have hi := (hΩ.2.1.isCompact_closure.image (geometryCoordinates n).continuous).isBounded
      apply hi.subset
      intro x hx
      obtain ⟨y,rfl⟩ := (geometryCoordinates n).surjective x
      exact ⟨y, subset_closure hx, rfl⟩
    let μ := volume.restrict (Ω : Set (Space (n+1)))
    have hfin : μ Set.univ ≠ ⊤ := by
      simp only [μ, Measure.restrict_apply_univ]
      exact hB.measure_lt_top.ne
    let M := (μ Set.univ).toReal + 1
    have hM : 1 ≤ M := by unfold M; simp
    have hμ : μ Set.univ ≤ ENNReal.ofReal M := by
      unfold M
      exact (ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hb : 0 < p + a := by linarith
    refine ⟨(2 * (C*M)^a * (p+a) * Real.exp 1)⁻¹, M + 2, by positivity,
      by positivity, fun u hu => ?_⟩
    apply expBound (Lp.aestronglyMeasurable _) hC hM hμ ha (by linarith : a ≤ p + a)
    intro k hk
    have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have hl : p ≤ (p+a) * k := by nlinarith
    refine (hq _ hl u).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [he]
    exact mul_le_of_le_one_right (by positivity) hu
  · rintro ⟨z,hz⟩ a c ha hc
    obtain ⟨R,hR,hr⟩ := Metric.isOpen_iff.mp Ω.isOpen z hz
    obtain ⟨φ,hφ,ht⟩ := powerSharpness hm hmd 𝕜 Ω z R hR hr (ENNReal.ofReal p)
      (congrArg ENNReal.ofReal hp)
    have ht' := ht a c (by rwa [ENNReal.toReal_ofReal hp0.le]) hc
    apply top_unique
    apply le_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp ht')
    filter_upwards with i
    obtain ⟨u,hu,hun⟩ := (hφ i).2
    refine le_iSup_of_le u (le_iSup_of_le hun ?_)
    rw [hu]
    let g := fun x => Real.exp (c * ‖φ i x‖ ^ a)
    change ENNReal.ofReal (∫ x in ball z R, g x) ≤ _
    by_cases hi : IntegrableOn g (ball z R) volume
    · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le)]
      refine (lintegral_mono_set hr).trans (le_of_eq (lintegral_congr_ae ?_))
      filter_upwards [testToDomainLp_ae Ω (ENNReal.ofReal p) (φ i)] with x hx
      simp only [g, hx]
    · rw [integral_undef hi, ENNReal.ofReal_zero]
      exact bot_le

end JointAnalysis.AN11
