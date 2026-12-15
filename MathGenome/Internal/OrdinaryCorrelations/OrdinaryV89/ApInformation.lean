import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApInformation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped ENNReal BigOperators

namespace OrdinaryV89.ApInformation

open private law_eq_condExp law_mem_unit integrable_of_unit_bound
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy
open private correctedTerm correctedTerm_nonneg relativeEntropy_eq_sum_correctedTerm from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivergence

open Specs (posteriorEntropy posteriorDivergence)

variable {α Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F G K : MeasurableSpace Ω} {C : Ω → α}

local notation "law[" m "," μ "]" => @conditionalLaw _ _ m μ
local notation "H[" m "," μ "]" => @posteriorEntropy _ _ m μ
local notation "D[" m "," μ "]" => @posteriorDivergence _ _ m μ

theorem posteriorTower : Specs.PosteriorTower := by
  intro α Ω m _ _ μ _ F G C hFG hG hC a
  let _ : MeasurableSpace Ω := m
  exact (condExp_congr_ae (law_eq_condExp (G := G) hC a)).trans
    ((condExp_condExp_of_le hFG hG).trans (law_eq_condExp (G := F) hC a).symm)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem setIntegral_weight {p q w : Ω → ℝ} (hF : F ≤ m)
    (hp : Integrable p μ) (hpw : Integrable (p * w) μ)
    (hw : Measurable[F] w) (ht : μ[p | F] =ᵐ[μ] q)
    {s : Set Ω} (hs : MeasurableSet[F] s) :
    ∫ ω in s, p ω * w ω ∂μ = ∫ ω in s, q ω * w ω ∂μ := by
  have h := condExp_mul_of_stronglyMeasurable_right hw.stronglyMeasurable hpw hp
  change (∫ ω in s, (p * w) ω ∂μ) = _
  rw [← setIntegral_condExp hF hpw hs]
  exact integral_congr_ae (ae_restrict_le (h.trans (ht.mul Filter.EventuallyEq.rfl)))

theorem posteriorZero : Specs.PosteriorZero := by
  intro α Ω m _ _ _ μ _ F G C hFG hG hC
  classical
  let _ : MeasurableSpace Ω := m
  simp only [ae_all_iff]
  intro a
  let p := fun ω => law[m, μ] G C ω a
  let q := fun ω => law[m, μ] F C ω a
  let w : Ω → ℝ := {ω | q ω = 0}.indicator 1
  have hm : Measurable[F] q := conditionalLaw_measurable (m := m) μ F C a
  have hw : Measurable[F] w := measurable_const.indicator (hm (measurableSet_singleton 0))
  have hb (ω : Ω) : w ω ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : ω ∈ {ω | q ω = 0} <;> simp [w, h]
  have hp := integrable_of_unit_bound ((conditionalLaw_measurable (m := m) μ G C a).mono hG le_rfl)
    (law_mem_unit hG hC a)
  have hi := hp.mul_bdd (hw.mono (hFG.trans hG) le_rfl).aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]
      exact (hb ω).2)
  have ht := posteriorTower μ hFG hG hC a
  have hz := setIntegral_weight (hFG.trans hG) hp hi hw ht MeasurableSet.univ
  rw [Measure.restrict_univ] at hz
  have hqw : (fun ω => q ω * w ω) = 0 := by
    ext ω
    by_cases h : q ω = 0 <;> simp [w, h]
  rw [hqw] at hz
  change (∫ ω, p ω * w ω ∂μ) = ∫ _ : Ω, (0 : ℝ) ∂μ at hz
  rw [integral_zero] at hz
  have hnon : 0 ≤ᵐ[μ] p * w :=
    (law_mem_unit hG hC a).mono fun ω h => mul_nonneg h.1 (hb ω).1
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnon hi).mp hz] with ω hω hq
  change q ω = 0 at hq
  simpa [w, hq] using hω

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Monotone truncation extends the integral identity to nonnegative unbounded weights. -/
private theorem setLIntegral_weight {p q w : Ω → ℝ} (hF : F ≤ m)
    (hp : Integrable p μ) (hp0 : 0 ≤ᵐ[μ] p) (hq0 : 0 ≤ᵐ[μ] q)
    (hw : Measurable[F] w) (hw0 : ∀ ω, 0 ≤ w ω) (ht : μ[p | F] =ᵐ[μ] q)
    {s : Set Ω} (hs : MeasurableSet[F] s) :
    ∫⁻ ω in s, ENNReal.ofReal (p ω * w ω) ∂μ =
      ∫⁻ ω in s, ENNReal.ofReal (q ω * w ω) ∂μ := by
  let u (n : ℕ) (ω : Ω) := min (w ω) (n : ℝ)
  have hum (n : ℕ) : Measurable[F] (u n) := hw.min measurable_const
  have hu0 (n : ℕ) (ω : Ω) : 0 ≤ u n ω := le_min (hw0 ω) (Nat.cast_nonneg n)
  have hi (n : ℕ) : Integrable (p * u n) μ :=
    hp.mul_bdd ((hum n).mono hF le_rfl).aestronglyMeasurable
      (c := n) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hu0 n ω)]
        exact min_le_right ..)
  have hqn (n : ℕ) : Integrable (q * u n) μ := by
    have hq : Integrable q μ := integrable_condExp.congr ht
    exact hq.mul_bdd ((hum n).mono hF le_rfl).aestronglyMeasurable
      (c := n) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hu0 n ω)]
        exact min_le_right ..)
  have hmct {r : Ω → ℝ} (hr : AEStronglyMeasurable[m] r μ) (hr0 : 0 ≤ᵐ[μ] r) :
      (∫⁻ ω in s, ENNReal.ofReal (r ω * w ω) ∂μ) =
        ⨆ n, ∫⁻ ω in s, ENNReal.ofReal (r ω * u n ω) ∂μ := by
    have hmeas (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (r ω * u n ω))
        (μ.restrict s) :=
      ((hr.aemeasurable.mul ((hum n).mono hF le_rfl).aemeasurable).ennreal_ofReal).restrict
    rw [← lintegral_iSup' hmeas]
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_le hr0] with ω hω
      obtain ⟨n, hn⟩ := exists_nat_ge (w ω)
      apply le_antisymm
      · exact le_iSup_of_le n (by simp [u, min_eq_left hn])
      · exact iSup_le fun j => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (min_le_left ..) hω)
    · filter_upwards [ae_restrict_le hr0] with ω hω
      apply monotone_nat_of_le_succ
      intro n
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (min_le_min_left _ (by exact_mod_cast Nat.le_succ n)) hω)
  rw [hmct hp.aestronglyMeasurable hp0, hmct (integrable_condExp.congr ht).aestronglyMeasurable hq0]
  congr 1
  funext n
  change (∫⁻ ω in s, ENNReal.ofReal ((p * u n) ω) ∂μ) =
    ∫⁻ ω in s, ENNReal.ofReal ((q * u n) ω) ∂μ
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n).restrict (ae_restrict_le
        (hp0.mono fun ω h => mul_nonneg h (hu0 n ω))),
      ← ofReal_integral_eq_lintegral_ofReal (hqn n).restrict (ae_restrict_le
        (hq0.mono fun ω h => mul_nonneg h (hu0 n ω)))]
  exact congrArg ENNReal.ofReal (setIntegral_weight (m := m) hF hp (hi n) (hum n) ht hs)


private theorem integrable_negMulLog {q : Ω → ℝ} (hq : Measurable[m] q)
    (hqu : ∀ᵐ ω ∂μ, q ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω => Real.negMulLog (q ω)) μ :=
  integrable_of_unit_bound (Real.continuous_negMulLog.measurable.comp hq)
    (hqu.mono fun _ h => ⟨Real.negMulLog_nonneg h.1 h.2,
      (Real.negMulLog_le_one_sub_self h.1).trans (sub_le_self _ h.1)⟩)

private noncomputable def crossTerm (p q : ℝ) : ℝ :=
  p * max 0 (-Real.log q)

private theorem crossTerm_self {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1) :
    crossTerm q q = Real.negMulLog q := by
  rw [crossTerm, max_eq_right (neg_nonneg.mpr (Real.log_nonpos hq0 hq)),
    Real.negMulLog_eq_neg]
  ring

private theorem crossTerm_integral {p q : Ω → ℝ} (hF : F ≤ m)
    (hp : Integrable p μ) (hp0 : 0 ≤ᵐ[μ] p) (hq : Measurable[F] q)
    (hqu : ∀ᵐ ω ∂μ, q ω ∈ Set.Icc (0 : ℝ) 1) (ht : μ[p | F] =ᵐ[μ] q) :
    Integrable (fun ω => crossTerm (p ω) (q ω)) μ ∧
    ∀ s, MeasurableSet[F] s →
      (∫ ω in s, crossTerm (p ω) (q ω) ∂μ) = ∫ ω in s, Real.negMulLog (q ω) ∂μ := by
  let _ : MeasurableSpace Ω := m
  let w := fun ω => max 0 (-Real.log (q ω))
  have hw : Measurable[F] w := measurable_const.max (Real.measurable_log.comp hq).neg
  have hw0 (ω : Ω) : 0 ≤ w ω := le_max_left _ _
  have hqm := hq.mono hF le_rfl
  have hqu0 := hqu.mono fun _ h => h.1
  have hqint := integrable_negMulLog hqm hqu
  have hqae : (fun ω => q ω * w ω) =ᵐ[μ] fun ω => Real.negMulLog (q ω) :=
    hqu.mono fun _ h => crossTerm_self h.1 h.2
  have hpw0 : 0 ≤ᵐ[μ] (fun ω => crossTerm (p ω) (q ω)) :=
    hp0.mono fun ω h => mul_nonneg h (hw0 ω)
  have hqw0 : 0 ≤ᵐ[μ] (fun ω => q ω * w ω) :=
    hqu0.mono fun ω h => mul_nonneg h (hw0 ω)
  have hqw : Integrable (fun ω => q ω * w ω) μ := hqint.congr hqae.symm
  have hpw : Integrable (fun ω => crossTerm (p ω) (q ω)) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hp.aestronglyMeasurable.mul (hw.mono hF le_rfl).aestronglyMeasurable) hpw0).mp
    have hh := setLIntegral_weight hF hp hp0 hqu0 hw hw0 ht MeasurableSet.univ
    rw [Measure.restrict_univ] at hh
    exact hh.trans_ne ((lintegral_ofReal_ne_top_iff_integrable hqw.aestronglyMeasurable hqw0).mpr hqw)
  refine ⟨hpw, fun s hs => ?_⟩
  exact (setIntegral_weight hF hp hpw hw ht hs).trans
    (integral_congr_ae (ae_restrict_le hqae))

variable [Fintype α]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem entropyReal_sum {p : α → ℝ} (hp : IsProbabilityVector p) :
    entropyReal p = ∑ a, Real.negMulLog (p a) := by
  simp only [entropyReal, ApEntropyDefsSpec.entropyReal, ApEntropyDefsSpec.entropy, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ =>
    Real.negMulLog_nonneg (hp.1 a) (hp.le_one a)), ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (hp.1 a) (hp.le_one a)

private theorem posteriorEntropy_integrable (hF : F ≤ m) (hC : Measurable[m] C) :
    Integrable (H[m, μ] F C) μ := by
  let _ : MeasurableSpace Ω := m
  have hi (a : α) : Integrable (fun ω => Real.negMulLog (law[m, μ] F C ω a)) μ :=
    integrable_negMulLog ((conditionalLaw_measurable (m := m) μ F C a).mono hF le_rfl)
      (law_mem_unit hF hC a)
  exact (integrable_finsetSum _ fun a _ => hi a).congr
    ((conditionalLaw_ae_isProbabilityVector μ hF hC).mono fun _ h => (entropyReal_sum h).symm)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem divergence_formula {p q : α → ℝ} (hp : IsProbabilityVector p)
    (hq : IsProbabilityVector q) (hc : Covers p q) :
    let v := ∑ a, (crossTerm (p a) (q a) - Real.negMulLog (p a))
    0 ≤ v ∧ relativeEntropy p q = ENNReal.ofReal v := by
  have hterm (a : α) :
      relativeEntropyTerm (p a) (q a) = crossTerm (p a) (q a) - Real.negMulLog (p a) := by
    by_cases hz : p a = 0
    · simp [relativeEntropyTerm, ApEntropyDefsSpec.relativeEntropyTerm, crossTerm, hz]
    · have hp' := lt_of_le_of_ne (hp.1 a) (Ne.symm hz)
      have hq' := hc a hp'
      simp only [relativeEntropyTerm, ApEntropyDefsSpec.relativeEntropyTerm, crossTerm,
        max_eq_right (neg_nonneg.mpr (Real.log_nonpos hq'.le (hq.le_one a))),
        Real.negMulLog_eq_neg, Real.log_div hz hq'.ne']
      ring
  have he : ∑ a, correctedTerm (p a) (q a) =
      ∑ a, (crossTerm (p a) (q a) - Real.negMulLog (p a)) := by
    have hp1 : ∑ a, p a = 1 := by
      simpa only [tsum_fintype] using IsProbabilityVector.tsum_eq_one hp
    have hq1 : ∑ a, q a = 1 := by
      simpa only [tsum_fintype] using IsProbabilityVector.tsum_eq_one hq
    simp only [correctedTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hterm, hp1, hq1]
    ring
  constructor
  · exact he ▸ Finset.sum_nonneg (fun a _ => correctedTerm_nonneg (hp.1 a) (hq.1 a) (hc a))
  · rw [relativeEntropy_eq_sum_correctedTerm hp hq hc, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun a _ => correctedTerm_nonneg (hp.1 a) (hq.1 a) (hc a)),
      he]

private theorem divergence_data (hFG : F ≤ G) (hG : G ≤ m) (hC : Measurable[m] C) :
    Integrable (fun ω => (D[m, μ] F G C ω).toReal) μ ∧
    (D[m, μ] F G C) =ᵐ[μ] (fun ω => ENNReal.ofReal ((D[m, μ] F G C ω).toReal)) ∧
    ∀ s, MeasurableSet[F] s →
      (∫ ω in s, (D[m, μ] F G C ω).toReal ∂μ) =
        (∫ ω in s, H[m, μ] F C ω ∂μ) - (∫ ω in s, H[m, μ] G C ω ∂μ) := by
  let _ : MeasurableSpace Ω := m
  let p := law[m, μ] G C
  let q := law[m, μ] F C
  let h := fun (r : Ω → α → ℝ) (a : α) ω => Real.negMulLog (r ω a)
  let cross := fun (a : α) ω => crossTerm (p ω a) (q ω a)
  let v := fun ω => ∑ a, (cross a - h p a) ω
  have hF := hFG.trans hG
  have hpm := conditionalLaw_measurable (m := m) μ G C
  have hqm := conditionalLaw_measurable (m := m) μ F C
  have hp := conditionalLaw_ae_isProbabilityVector μ hG hC
  have hq := conditionalLaw_ae_isProbabilityVector μ hF hC
  have hz := posteriorZero μ hFG hG hC
  have hv : ∀ᵐ ω ∂μ, 0 ≤ v ω ∧ D[m, μ] F G C ω = ENNReal.ofReal (v ω) := by
    filter_upwards [hp, hq, hz] with ω hp hq hz
    exact divergence_formula hp hq (fun a ha => lt_of_le_of_ne (hq.1 a)
      (Ne.symm (fun e => ha.ne' (hz a e))))
  have hreal : (fun ω => (D[m, μ] F G C ω).toReal) =ᵐ[μ] v :=
    hv.mono fun ω h => by
      change (D[m, μ] F G C ω).toReal = v ω
      rw [h.2, ENNReal.toReal_ofReal h.1]
  have hx (a : α) : Integrable (cross a) μ ∧ ∀ s, MeasurableSet[F] s →
      (∫ ω in s, cross a ω ∂μ) = ∫ ω in s, h q a ω ∂μ :=
    crossTerm_integral hF
      (integrable_of_unit_bound ((hpm a).mono hG le_rfl) (law_mem_unit hG hC a))
      ((law_mem_unit hG hC a).mono fun _ h => h.1) (hqm a) (law_mem_unit hF hC a)
      (posteriorTower μ hFG hG hC a)
  have hip (a : α) : Integrable (h p a) μ :=
    integrable_negMulLog ((hpm a).mono hG le_rfl) (law_mem_unit hG hC a)
  have hiq (a : α) : Integrable (h q a) μ :=
    integrable_negMulLog ((hqm a).mono hF le_rfl) (law_mem_unit hF hC a)
  refine ⟨(integrable_finsetSum _ fun a _ => (hx a).1.sub (hip a)).congr hreal.symm,
    ?_, fun s hs => ?_⟩
  · filter_upwards [hv, hreal] with ω hh hr
    exact hh.2.trans (congrArg ENNReal.ofReal hr.symm)
  · rw [integral_congr_ae (ae_restrict_le hreal)]
    change _ = (∫ ω in s, entropyReal (q ω) ∂μ) - (∫ ω in s, entropyReal (p ω) ∂μ)
    rw [show v = fun ω => ∑ a, (cross a - h p a) ω from rfl,
      integral_finsetSum _ (fun a _ => ((hx a).1.sub (hip a)).restrict),
      integral_congr_ae (ae_restrict_le (hq.mono fun _ h => entropyReal_sum h)),
      integral_congr_ae (ae_restrict_le (hp.mono fun _ h => entropyReal_sum h)),
      integral_finsetSum _ (fun a _ => (hiq a).restrict),
      integral_finsetSum _ (fun a _ => (hip a).restrict), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      change (∫ ω in s, cross a ω - h p a ω ∂μ) = _
      rw [integral_sub (hx a).1.restrict (hip a).restrict, (hx a).2 s hs]


private theorem divergence_setLIntegral (hFG : F ≤ G) (hG : G ≤ m) (hC : Measurable[m] C)
    {s : Set Ω} (hs : MeasurableSet[F] s) :
    (∫⁻ ω in s, D[m, μ] F G C ω ∂μ) =
      ENNReal.ofReal ((∫ ω in s, H[m, μ] F C ω ∂μ) - (∫ ω in s, H[m, μ] G C ω ∂μ)) := by
  let _ : MeasurableSpace Ω := m
  obtain ⟨hi, ha, he⟩ := divergence_data (μ := μ) hFG hG hC
  rw [lintegral_congr_ae (ae_restrict_le ha),
    ← ofReal_integral_eq_lintegral_ofReal hi.restrict
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg), he s hs]

theorem expectedDivergence : Specs.ExpectedDivergence := by
  intro α Ω m _ _ _ μ _ F G C hFG hG hC
  let _ : MeasurableSpace Ω := m
  have hF := hFG.trans hG
  have hEF := conditionalEntropyReal_eq_integral μ hF C (conditionalEntropy_ne_top_of_finite μ F C)
  have hEG := conditionalEntropyReal_eq_integral μ hG C (conditionalEntropy_ne_top_of_finite μ G C)
  change _ = ENNReal.ofReal (@conditionalEntropyReal α Ω m μ F C -
    @conditionalEntropyReal α Ω m μ G C)
  rw [hEF, hEG]
  change _ = ENNReal.ofReal ((∫ ω, H[m, μ] F C ω ∂μ) - (∫ ω, H[m, μ] G C ω ∂μ))
  simpa only [Measure.restrict_univ] using
    divergence_setLIntegral (μ := μ) hFG hG hC (s := Set.univ) MeasurableSet.univ

theorem eventDivergence : Specs.EventDivergence := by
  intro α Ω m _ _ _ μ _ K F G C s hKF hFG hG hC hs hpos
  let _ : MeasurableSpace Ω := m
  have hreal : 0 < (μ s).toReal := ENNReal.toReal_pos hpos (measure_ne_top μ s)
  rw [divergence_setLIntegral (μ := μ) hFG hG hC (hKF s hs),
    ENNReal.ofReal_div_of_pos hreal, ENNReal.ofReal_toReal (measure_ne_top μ s)]

theorem conditionalDivergenceTelescope : Specs.ConditionalDivergenceTelescope := by
  intro α Ω m _ _ _ μ _ K F n C hKF hstep hn hC
  let _ : MeasurableSpace Ω := m
  have hchain {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : F i ≤ F j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hik ih =>
      exact (ih (Nat.le_of_succ_le hj)).trans (hstep k (Nat.lt_of_succ_le hj))
  have hKm : K ≤ m := hKF.trans ((hchain (Nat.zero_le n) le_rfl).trans hn)
  have hFm {j : ℕ} (hj : j ≤ n) : F j ≤ m := (hchain hj le_rfl).trans hn
  let d : ℕ → Ω → ℝ := fun j ω => (D[m, μ] (F j) (F (j + 1)) C ω).toReal
  let E : ℕ → Ω → ℝ := fun j => H[m, μ] (F j) C
  have hdata (j : ℕ) (hj : j < n) := divergence_data (μ := μ) (hstep j hj)
    (hFm (Nat.succ_le_of_lt hj)) hC
  have hInt : Integrable (fun ω => ∑ j ∈ Finset.range n, d j ω) μ :=
    integrable_finsetSum _ (fun j hj => (hdata j (Finset.mem_range.mp hj)).1)
  have hErr : Integrable (fun ω => E 0 ω - E n ω) μ :=
    (posteriorEntropy_integrable (hFm (Nat.zero_le n)) hC).sub
      (posteriorEntropy_integrable hn hC)
  constructor
  · intro j hj
    have ht := divergence_setLIntegral (μ := μ) (hstep j hj)
      (hFm (Nat.succ_le_of_lt hj)) hC (s := Set.univ) MeasurableSet.univ
    rw [Measure.restrict_univ] at ht
    exact ht.trans_ne ENNReal.ofReal_ne_top
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hKm hInt
      (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    rw [setIntegral_condExp hKm hErr hs,
      integral_sub (posteriorEntropy_integrable (hFm (Nat.zero_le n)) hC).restrict
        (posteriorEntropy_integrable hn hC).restrict,
      integral_finsetSum _ (fun j hj => (hdata j (Finset.mem_range.mp hj)).1.restrict)]
    calc
      _ = ∑ j ∈ Finset.range n, ((∫ ω in s, E j ω ∂μ) - (∫ ω in s, E (j + 1) ω ∂μ)) := by
        have he := congrArg Neg.neg (Finset.sum_range_sub (fun j => ∫ ω in s, E j ω ∂μ) n)
        simpa only [← Finset.sum_neg_distrib, neg_sub] using he.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        have hsj : MeasurableSet[F j] s := (hKF.trans (hchain (Nat.zero_le j)
          (Nat.le_of_lt (Finset.mem_range.mp hj)))) s hs
        exact ((hdata j (Finset.mem_range.mp hj)).2.2 s hsj).symm

end OrdinaryV89.ApInformation
