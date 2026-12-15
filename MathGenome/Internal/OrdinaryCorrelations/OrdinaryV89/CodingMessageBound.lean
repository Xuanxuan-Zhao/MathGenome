import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMessageBound
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropyDefs
import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators MeasureTheory ProbabilityTheory

namespace OrdinaryV89.CodingMessageBound

private theorem lintegral_mul_condLExp {Ω : Type*} [m : MeasurableSpace Ω] {G : MeasurableSpace Ω}
    {μ : @Measure Ω m} [IsProbabilityMeasure μ] (hG : G ≤ m)
    {X w : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) (hw : Measurable[G] w) :
    (∫⁻ x, w x * X x ∂μ) = ∫⁻ x, w x * μ⁻[X|G] x ∂μ := by
  have he : (μ.withDensity X).trim hG = (@Measure.withDensity Ω m μ (@condLExp Ω m G μ X)).trim hG := by
    refine @Measure.ext Ω G _ _ (fun s hs => ?_)
    rw [trim_measurableSet_eq hG hs, trim_measurableSet_eq hG hs,
      withDensity_apply _ (hG s hs), withDensity_apply _ (hG s hs),
      setLIntegral_condLExp hG μ X hs]
  simp_rw [mul_comm (w _)]
  change (∫⁻ x, (X * w) x ∂μ) = ∫⁻ x, ((@condLExp Ω m G μ X) * w) x ∂μ
  rw [← lintegral_withDensity_eq_lintegral_mul₀ hX (hw.mono hG le_rfl).aemeasurable,
    ← lintegral_withDensity_eq_lintegral_mul _ (measurable_condLExp' G μ X)
      (hw.mono hG le_rfl), ← lintegral_trim hG hw, he, lintegral_trim hG hw]

section Message

variable {Ω V : Type*} [m : MeasurableSpace Ω] [MeasurableSpace V]
  [MeasurableSingletonClass V] [Fintype V]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
  (hG : G ≤ m) {C : Ω → V} (hC : Measurable[m] C)

include hG hC in
private theorem message_surprisal :
    (∀ᵐ ω ∂μ, 0 < (@conditionalLaw V Ω m μ G C) ω (C ω)) ∧
    Integrable (fun ω => -Real.log ((@conditionalLaw V Ω m μ G C) ω (C ω))) μ ∧
    (∫ ω, -Real.log ((@conditionalLaw V Ω m μ G C) ω (C ω)) ∂μ) =
      (@conditionalEntropyReal V Ω m μ G C) := by
  classical
  let _ : MeasurableSpace Ω := m
  let p := (@conditionalLaw V Ω m μ G C)
  let A (v : V) := C ⁻¹' {v}
  have hA (v : V) : MeasurableSet (A v) := hC (measurableSet_singleton v)
  have hp (v : V) : Measurable[G] (fun ω => p ω v) :=
    @conditionalLaw_measurable V Ω m μ G C v
  have hprob : ∀ᵐ ω ∂μ, IsProbabilityVector (p ω) :=
    conditionalLaw_ae_isProbabilityVector μ hG hC
  have htrim (v : V) : (μ.restrict (A v)).trim hG =
      (μ.withDensity fun ω => ENNReal.ofReal (p ω v)).trim hG := by
    refine @Measure.ext Ω G _ _ (fun s hs => ?_)
    rw [trim_measurableSet_eq hG hs, trim_measurableSet_eq hG hs,
      Measure.restrict_apply (hG s hs), withDensity_apply _ (hG s hs),
      conditionalLaw_setLIntegral μ hG hC v hs]
  have hpos : ∀ᵐ ω ∂μ, 0 < p ω (C ω) := by
    have he (v : V) : ∀ᵐ ω ∂μ, C ω = v → p ω v ≠ 0 := by
      rw [ae_iff]
      have hs : MeasurableSet[G] {ω | p ω v = 0} := (hp v) (measurableSet_singleton 0)
      have hh := conditionalLaw_setLIntegral μ hG hC v hs
      have hz : (∫⁻ ω in {ω | p ω v = 0}, ENNReal.ofReal (p ω v) ∂μ) = 0 := by
        rw [← lintegral_zero (μ := μ.restrict {ω | p ω v = 0})]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (hG _ hs)] with ω hw
        exact ENNReal.ofReal_eq_zero.mpr (le_of_eq hw)
      have he : {ω | ¬ (C ω = v → p ω v ≠ 0)} = {ω | p ω v = 0} ∩ C ⁻¹' {v} := by
        ext ω
        simp [Set.mem_inter_iff, and_comm]
      rw [he]
      exact hh.symm.trans hz
    filter_upwards [ae_all_iff.2 he, hprob] with ω heω hpr
    exact lt_of_le_of_ne (hpr.1 _) (Ne.symm (heω (C ω) rfl))
  let L (v : V) (ω : Ω) := ENNReal.ofReal (-Real.log (p ω v))
  have hL (v : V) : Measurable[G] (L v) := (hp v).log.neg.ennreal_ofReal
  let F (ω : Ω) := ENNReal.ofReal (-Real.log (p ω (C ω)))
  have hsum : F = fun ω => ∑ v, (A v).indicator (L v) ω := by
    ext ω
    symm
    rw [Finset.sum_eq_single (C ω)]
    · simp [F, A, L]
    · intro v _ hv
      have hnot : ω ∉ A v := by simpa [A, eq_comm] using hv
      simp [hnot]
    · simp
  have hFm : Measurable F := by
    rw [hsum]
    exact Finset.measurable_sum _ fun v _ => ((hL v).mono hG le_rfl).indicator (hA v)
  have hInt (v : V) : (∫⁻ ω in A v, L v ω ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (p ω v) * L v ω ∂μ := by
    change _ = ∫⁻ ω, ((fun x => ENNReal.ofReal (p x v)) * L v) ω ∂μ
    rw [← lintegral_trim hG (hL v), htrim v, lintegral_trim hG (hL v),
      lintegral_withDensity_eq_lintegral_mul _ ((hp v).mono hG le_rfl).ennreal_ofReal
        ((hL v).mono hG le_rfl)]
  have hFint : (∫⁻ ω, F ω ∂μ) = (@conditionalEntropy V Ω m μ G C) := calc
    _ = ∑ v, ∫⁻ ω in A v, L v ω ∂μ := by
      rw [hsum, lintegral_finsetSum]
      · exact Finset.sum_congr rfl fun v _ => lintegral_indicator (hA v) (L v)
      · exact fun v _ => ((hL v).mono hG le_rfl).indicator (hA v)
    _ = ∑ v, ∫⁻ ω, ENNReal.ofReal (p ω v) * L v ω ∂μ :=
      Finset.sum_congr rfl fun v _ => hInt v
    _ = _ := by
      rw [← lintegral_finsetSum Finset.univ (f := fun v ω => ENNReal.ofReal (p ω v) * L v ω)
        (fun v _ => ((hp v).mono hG le_rfl).ennreal_ofReal.mul
        ((hL v).mono hG le_rfl))]
      apply lintegral_congr_ae
      filter_upwards [hprob] with ω hpr
      change (∑ v, _) = ApEntropyDefsSpec.entropy (p ω)
      rw [ApEntropyDefsSpec.entropy, tsum_fintype]
      apply Finset.sum_congr rfl
      intro v _
      dsimp [L]
      rw [← ENNReal.ofReal_mul (hpr.1 v)]
      congr 1
      rw [Real.negMulLog_eq_neg]
      ring
  have hFfin : (∫⁻ ω, F ω ∂μ) ≠ ∞ := hFint.trans_ne
    (conditionalEntropy_ne_top_of_finite μ G C)
  have hFtop : ∀ᵐ ω ∂μ, F ω ≠ ∞ := ae_of_all _ fun _ => ENNReal.ofReal_ne_top
  have heq : (fun ω => -Real.log (p ω (C ω))) =ᵐ[μ] fun ω => (F ω).toReal := by
    filter_upwards [hprob] with ω hpr
    exact (ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos (hpr.1 _) (hpr.le_one _)))).symm
  refine ⟨hpos, ((integrable_toReal_iff hFm.aemeasurable hFtop).2 hFfin).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_toReal hFm.aemeasurable (hFtop.mono fun _ h => lt_top_iff_ne_top.mpr h),
    hFint]
  rfl

theorem messageBound : Specs.MessageBound := by
  classical
  intro Ω V m mV mVs fV μ μp G hG C hC S hS t ht b hb hbi hmoment
  let _ : MeasurableSpace Ω := m
  let p := (@conditionalLaw V Ω m μ G C)
  let X (v : V) (ω : Ω) := ENNReal.ofReal (Real.exp (t * |S v ω|))
  -- Normalize each exponential by the background bound before integrating.
  let w (v : V) (ω : Ω) := ENNReal.ofReal (p ω v * Real.exp (-b ω))
  let Y (ω : Ω) := t * |S (C ω) ω| - (-Real.log (p ω (C ω))) - b ω
  have hp (v : V) : Measurable[G] (fun ω => p ω v) := @conditionalLaw_measurable V Ω m μ G C v
  have hX (v : V) : AEMeasurable (X v) μ :=
    (((hS v).abs.aemeasurable.const_mul t).exp).ennreal_ofReal
  have hw (v : V) : Measurable[G] (w v) := ((hp v).mul hb.neg.exp).ennreal_ofReal
  obtain ⟨hpos, hsurp, hsurpInt⟩ := message_surprisal (μ := μ) hG hC
  have hprob : ∀ᵐ ω ∂μ, IsProbabilityVector (p ω) :=
    conditionalLaw_ae_isProbabilityVector μ hG hC
  have hi : Integrable (fun ω => |S (C ω) ω|) μ := by
    let F (v : V) := (C ⁻¹' {v}).indicator (fun ω => |S v ω|)
    have h : (fun ω => |S (C ω) ω|) = fun ω => ∑ v, F v ω := by
      ext ω
      symm
      rw [Finset.sum_eq_single (C ω)]
      · simp [F]
      · intro v _ hv
        have hnot : ω ∉ C ⁻¹' {v} := by simpa [eq_comm] using hv
        simp [F, hnot]
      · simp
    rw [h]
    exact integrable_finsetSum _ fun v _ => (hS v).abs.indicator (hC (measurableSet_singleton v))
  have hYi : Integrable Y μ := ((hi.const_mul t).sub hsurp).sub hbi
  have hE : (∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω)) ∂μ) ≤ 1 := calc
    _ ≤ ∫⁻ ω, ∑ v, w v ω * X v ω ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hpos] with ω hω
      have he : Real.exp (Y ω) = (p ω (C ω) * Real.exp (-b ω)) *
          Real.exp (t * |S (C ω) ω|) := by
        change 0 < p ω (C ω) at hω
        simp only [Y, sub_neg_eq_add, Real.exp_sub, Real.exp_add, Real.exp_log hω, Real.exp_neg]
        rw [div_eq_mul_inv]
        ring
      rw [he, ENNReal.ofReal_mul (mul_nonneg hω.le (Real.exp_pos _).le)]
      exact Finset.single_le_sum (f := fun v => w v ω * X v ω)
        (fun _ _ => bot_le) (Finset.mem_univ (C ω))
    _ = ∑ v, ∫⁻ ω, w v ω * X v ω ∂μ :=
      lintegral_finsetSum' _ fun v _ => ((hw v).mono hG le_rfl).aemeasurable.mul (hX v)
    _ = ∑ v, ∫⁻ ω, w v ω * μ⁻[X v|G] ω ∂μ :=
      Finset.sum_congr rfl fun v _ => lintegral_mul_condLExp hG (hX v) (hw v)
    _ = ∫⁻ ω, ∑ v, w v ω * μ⁻[X v|G] ω ∂μ := by
      rw [lintegral_finsetSum]
      exact fun v _ => ((hw v).mul (measurable_condLExp G μ _)).mono hG le_rfl
    _ ≤ 1 := by
      calc
        _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_all_iff.2 hmoment, hprob] with ω hm hpω
          calc
            _ ≤ ∑ v, w v ω * ENNReal.ofReal (Real.exp (b ω)) :=
              Finset.sum_le_sum fun v _ => mul_le_mul_right (hm v) _
            _ = ∑ v, ENNReal.ofReal (p ω v) := by
              apply Finset.sum_congr rfl
              intro v _
              dsimp [w]
              rw [← ENNReal.ofReal_mul (mul_nonneg (hpω.1 _) (Real.exp_pos _).le), mul_assoc,
                ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
            _ = 1 := by simpa only [tsum_fintype] using hpω.2
        _ = 1 := by simp
  have hEi : Integrable (fun ω => Real.exp (Y ω)) μ := by
    refine ⟨hYi.aemeasurable.exp.aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, Real.enorm_of_nonneg (Real.exp_pos _).le] using
      (hE.trans_lt ENNReal.one_lt_top)
  have hE' : (∫ ω, Real.exp (Y ω) ∂μ) ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
    rw [ofReal_integral_eq_lintegral_ofReal hEi (ae_of_all _ fun _ => (Real.exp_pos _).le),
      ENNReal.ofReal_one]
    exact hE
  -- The exponential tangent inequality gives the needed Jensen bound at zero.
  have hY : (∫ ω, Y ω + 1 ∂μ) ≤ ∫ ω, Real.exp (Y ω) ∂μ :=
    integral_mono (hYi.add (integrable_const _)) hEi fun ω => Real.add_one_le_exp (Y ω)
  rw [integral_add hYi (integrable_const _), integral_const, probReal_univ, one_smul] at hY
  have he : (∫ ω, Y ω ∂μ) =
      t * (∫ ω, |S (C ω) ω| ∂μ) - (@conditionalEntropyReal V Ω m μ G C) - ∫ ω, b ω ∂μ := by
    calc
      _ = (∫ ω, t * |S (C ω) ω| - (-Real.log (p ω (C ω))) ∂μ) - ∫ ω, b ω ∂μ :=
        integral_sub ((hi.const_mul t).sub hsurp) hbi
      _ = ((∫ ω, t * |S (C ω) ω| ∂μ) - ∫ ω, -Real.log (p ω (C ω)) ∂μ) - ∫ ω, b ω ∂μ :=
        congrArg (fun x : ℝ => x - ∫ ω, b ω ∂μ) (integral_sub (hi.const_mul t) hsurp)
      _ = _ := by rw [integral_const_mul, hsurpInt]
  rw [he] at hY
  linarith

end Message

private theorem condLExp_of_disintegrates {Ω K : Type*} [m : MeasurableSpace Ω]
    [k : MeasurableSpace K] {μ : Measure Ω} [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    (hG : G ≤ m) {R : Ω → K} (hR : AEMeasurable R μ)
    {κ : @Kernel Ω K G k} [IsMarkovKernel κ]
    (hκ : @ApDisintegration.Specs.Disintegrates Ω Ω K m G k μ id R κ)
    {g : Ω × K → ℝ≥0∞} (hg : Measurable[G.prod k] g) :
    (fun ω => ∫⁻ r, g (ω, r) ∂κ ω) =ᵐ[μ] μ⁻[fun ω => g (ω, R ω)|G] := by
  let _ : MeasurableSpace Ω := m
  have hgm : Measurable[G] (fun ω => ∫⁻ r, g (ω, r) ∂κ ω) :=
    hg.lintegral_kernel_prod_right'
  apply ae_eq_condLExp hG μ _ hgm
  intro s hs
  have hJ := hκ
  unfold ApDisintegration.Specs.Disintegrates at hJ
  rw [← trim_eq_map hG] at hJ
  simp only [id_eq] at hJ
  have hmeas : @Measurable Ω Ω m G id := fun _ h => hG _ h
  let _ : MeasurableSpace (Ω × K) := G.prod k
  have hmap : @AEMeasurable Ω (Ω × K) (G.prod k) m (fun ω => (ω, R ω)) μ :=
    @AEMeasurable.prodMk Ω Ω K m G k μ id R
      ⟨id, hmeas, Filter.EventuallyEq.rfl⟩ hR
  have hset : MeasurableSet[G.prod k] (s ×ˢ (Set.univ : Set K)) := hs.prod MeasurableSet.univ
  have hcomp := @Measure.setLIntegral_compProd Ω K G k (μ.trim hG) κ _ _ g hg
    s hs Set.univ MeasurableSet.univ
  simp only [setLIntegral_univ] at hcomp
  rw [← setLIntegral_trim hG hgm hs, ← hcomp, hJ, ← lintegral_indicator hset,
    lintegral_map' (hg.indicator hset).aemeasurable hmap, ← lintegral_indicator (hG s hs)]
  apply lintegral_congr
  intro ω
  by_cases hω : ω ∈ s <;> simp [hω]

private theorem bounded_independent_exp_abs {ι : Type*} [Fintype ι]
    (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (hi : iIndepFun (fun i (r : ι → ℝ) => r i) ν)
    (hr : ∀ i, (∀ᵐ r ∂ν, |r i| ≤ 1) ∧ (∫ r, r i ∂ν) = 0)
    (a : ι → ℝ) (t : ℝ) :
    (∫⁻ r, ENNReal.ofReal (Real.exp (t * |∑ i, a i * r i|)) ∂ν) ≤
      ENNReal.ofReal (2 * Real.exp ((∑ i, a i ^ 2) * t ^ 2 / 2)) := by
  let c (i : ι) : ℝ≥0 := ⟨a i ^ 2, sq_nonneg _⟩
  let T (r : ι → ℝ) := ∑ i, a i * r i
  have hbase (i : ι) : HasSubgaussianMGF (fun r : ι → ℝ => r i) 1 ν := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (measurable_pi_apply i).aemeasurable ((hr i).1.mono fun _ hx => abs_le.mp hx) (hr i).2
    norm_num at h
    exact h
  have hscaled (i : ι) : HasSubgaussianMGF (fun r : ι → ℝ => a i * r i) (c i) ν := by
    have h := (hbase i).const_mul (a i)
    change HasSubgaussianMGF _ (c i * 1) ν at h
    rwa [mul_one] at h
  have hind : iIndepFun (fun i (r : ι → ℝ) => a i * r i) ν :=
    hi.comp (fun i x => a i * x) (fun _ => measurable_const.mul measurable_id)
  have hsum : HasSubgaussianMGF T (∑ i, c i) ν :=
    HasSubgaussianMGF.sum_of_iIndepFun hind (fun i _ => hscaled i)
  have hM (u : ℝ) :
      (∫⁻ r, ENNReal.ofReal (Real.exp (u * T r)) ∂ν) ≤
        ENNReal.ofReal (Real.exp ((∑ i, a i ^ 2) * u ^ 2 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hsum.integrable_exp_mul u)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have hc : ((∑ i, c i : ℝ≥0) : ℝ) = ∑ i, a i ^ 2 := by
      exact NNReal.coe_sum _ _
    simpa only [mgf, hc] using hsum.mgf_le u
  have hpos := hM t
  have hneg := hM (-t)
  rw [neg_sq] at hneg
  have hpt : ∀ r, Real.exp (t * |T r|) ≤ Real.exp (t * T r) + Real.exp (-t * T r) := by
    intro r
    rcases le_total 0 (T r) with h | h
    · rw [abs_of_nonneg h]
      linarith [Real.exp_pos (-t * T r)]
    · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
      linarith [Real.exp_pos (t * T r)]
  calc
    _ ≤ ∫⁻ r, ENNReal.ofReal (Real.exp (t * T r)) +
        ENNReal.ofReal (Real.exp (-t * T r)) ∂ν := by
      apply lintegral_mono
      intro r
      simpa only [ENNReal.ofReal_add (Real.exp_pos (t * T r)).le
        (Real.exp_pos (-t * T r)).le] using ENNReal.ofReal_le_ofReal (hpt r)
    _ ≤ _ := by
      rw [lintegral_add_left' (hsum.integrable_exp_mul t).aemeasurable.ennreal_ofReal,
        two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      exact add_le_add hpos hneg

theorem boundedResiduals : Specs.BoundedResiduals := by
  classical
  intro Ω V ι m mV mVs fV fι μ μp G hG C hC R hR κ hMarkov hκ hRκ ρ f hρ hf hρb hfb t ht
  let _ : MeasurableSpace Ω := m
  let S (v : V) (ω : Ω) := ∑ i, ρ i ω * R ω i * f i v ω
  let D (ω : Ω) := ∑ i, (ρ i ω) ^ 2
  let b (ω : Ω) := Real.log 2 + 2 * t ^ 2 * D ω
  obtain ⟨M, hM⟩ := hρb
  have hD : Measurable[G] D := Finset.measurable_sum _ fun i _ => (hρ i).pow_const 2
  have hb : Measurable[G] b := measurable_const.add (measurable_const.mul hD)
  have hρint (i : ι) : Integrable (fun ω => (ρ i ω) ^ 2) μ := by
    refine (integrable_const (M ^ 2)).mono' ((hρ i).mono hG le_rfl |>.pow_const 2
      |>.aestronglyMeasurable) ?_
    filter_upwards [hM] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hω i).1 (hω i).2 2
  have hDi : Integrable D μ := integrable_finsetSum _ fun i _ => hρint i
  have hbi : Integrable b μ := (integrable_const _).add (hDi.const_mul _)
  have hRa (i : ι) : ∀ᵐ ω ∂μ, |R ω i| ≤ 1 := by
    let A := {r : ι → ℝ | ¬ |r i| ≤ 1}
    have hA : MeasurableSet A := (measurableSet_le (by simpa only [Real.norm_eq_abs] using (measurable_pi_apply i : Measurable fun r : ι → ℝ => r i).norm) measurable_const).compl
    let g (p : Ω × (ι → ℝ)) := A.indicator (fun _ => (1 : ℝ≥0∞)) p.2
    have hg : Measurable[G.prod inferInstance] g :=
      (measurable_const.indicator hA).comp measurable_snd
    have he := condLExp_of_disintegrates hG hR hκ hg
    have hz : ∀ᵐ ω ∂μ, μ⁻[fun x => g (x, R x)|G] ω = 0 := by
      filter_upwards [he, hRκ] with ω heω hω
      rw [← heω]
      change (∫⁻ r, A.indicator (fun _ => (1 : ℝ≥0∞)) r ∂κ ω) = 0
      change (∫⁻ r, A.indicator (1 : (ι → ℝ) → ℝ≥0∞) r ∂κ ω) = 0
      rw [lintegral_indicator_one hA]
      exact (hω.2 i).1
    have hzero : (∫⁻ ω, g (ω, R ω) ∂μ) = 0 := by
      rw [← lintegral_condLExp hG μ, lintegral_congr_ae hz, lintegral_zero]
    have hAm : Measurable (A.indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hA
    have ha := (lintegral_eq_zero_iff' (hAm.comp_aemeasurable hR)).mp hzero
    filter_upwards [ha] with ω hω
    by_contra hn
    simp [A, hn] at hω
  have hSi (v : V) : Integrable (S v) μ := by
    apply integrable_finsetSum
    intro i _
    have hRi : AEMeasurable (fun ω => R ω i) μ := (measurable_pi_apply i).comp_aemeasurable hR
    refine (integrable_const (2 * M)).mono' ((((hρ i).mono hG le_rfl).aemeasurable.mul hRi).mul
      ((hf i v).mono hG le_rfl).aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hRa i, hM, hfb] with ω hr hω hfv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hω i).1]
    calc
      _ ≤ (ρ i ω * 1) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr (hω i).1) (hfv i v)
          (abs_nonneg _) (mul_nonneg (hω i).1 zero_le_one)
      _ ≤ 2 * M := by nlinarith [(hω i).2]
  have hmgf (v : V) : ∀ᵐ ω ∂μ,
      μ⁻[fun x => ENNReal.ofReal (Real.exp (t * |S v x|))|G] ω ≤
        ENNReal.ofReal (Real.exp (b ω)) := by
    let g (p : Ω × (ι → ℝ)) :=
      ENNReal.ofReal (Real.exp (t * |∑ i, ρ i p.1 * f i v p.1 * p.2 i|))
    have hg : Measurable[G.prod inferInstance] g := by
      let _ : MeasurableSpace (Ω × (ι → ℝ)) := G.prod inferInstance
      have hsum : Measurable[G.prod inferInstance] (fun p : Ω × (ι → ℝ) =>
          ∑ i, ρ i p.1 * f i v p.1 * p.2 i) :=
        Finset.measurable_sum _ fun i _ => (((hρ i).mul (hf i v)).comp measurable_fst).mul
          ((measurable_pi_apply i).comp measurable_snd)
      simpa only [Real.norm_eq_abs] using (hsum.norm.const_mul t).exp.ennreal_ofReal
    have he := condLExp_of_disintegrates hG hR hκ hg
    have hfun : (fun ω => g (ω, R ω)) = fun ω => ENNReal.ofReal (Real.exp (t * |S v ω|)) := by
      funext ω
      dsimp [g, S]
      congr 4
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hfun] at he
    filter_upwards [he, hRκ, hM, hfb] with ω heω hω hρω hfω
    rw [← heω]
    have h := bounded_independent_exp_abs (κ ω) hω.1 hω.2 (fun i => ρ i ω * f i v ω) t
    refine h.trans ?_
    dsimp [b]
    rw [Real.exp_add, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    apply ENNReal.ofReal_le_ofReal
    gcongr
    have hs : (∑ i, (ρ i ω * f i v ω) ^ 2) ≤ 4 * D ω := by
      dsimp [D]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_pow]
      have hsq : (f i v ω) ^ 2 ≤ 4 := by
        rw [← sq_abs]
        nlinarith [pow_le_pow_left₀ (abs_nonneg (f i v ω)) (hfω i v) 2]
      calc
        _ ≤ (ρ i ω) ^ 2 * 4 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = _ := mul_comm _ _
    calc
      _ ≤ (4 * D ω) * t ^ 2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have h := messageBound μ G hG C hC S hSi t ht b hb hbi hmgf
  have hbInt : (∫ ω, b ω ∂μ) = Real.log 2 + 2 * t ^ 2 * (∫ ω, D ω ∂μ) := by
    dsimp [b]
    rw [integral_add (integrable_const _) (hDi.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
  rw [hbInt] at h
  apply (le_div_iff₀ ht).2
  change (∫ ω, |S (C ω) ω| ∂μ) * t ≤ _
  linarith

end OrdinaryV89.CodingMessageBound
