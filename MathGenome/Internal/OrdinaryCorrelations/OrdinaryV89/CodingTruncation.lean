import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTruncation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMessageBound
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bern
import Mathlib.Probability.Moments.Variance
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

namespace OrdinaryV89.CodingTruncation

open private condLExp_of_disintegrates from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMessageBound
open private mgf_sum_bound exp_integrable from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bern

private noncomputable def truncate (α x : ℝ) : ℝ :=
  min (max 0 x) α⁻¹

private theorem measurable_truncate (α : ℝ) : Measurable (truncate α) :=
  (measurable_const.max measurable_id).min measurable_const

private theorem truncate_mem {α : ℝ} (hα : 0 < α) (x : ℝ) :
    0 ≤ truncate α x ∧ truncate α x ≤ α⁻¹ :=
  ⟨le_min (le_max_left ..) (inv_nonneg.mpr hα.le), min_le_right ..⟩

private theorem truncate_le {α x : ℝ} (hx : 0 ≤ x) : truncate α x ≤ x := by
  simp [truncate, max_eq_right hx]

private theorem truncate_error {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    |x - truncate α x| ≤ α * x ^ 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (truncate_le hx))]
  unfold truncate
  rw [max_eq_right hx]
  by_cases h : x ≤ α⁻¹
  · rw [min_eq_left h, sub_self]
    positivity
  · rw [min_eq_right (le_of_not_ge h)]
    have hh : 1 ≤ α * x := by
      simpa only [mul_inv_cancel₀ hα.ne', mul_comm] using
        mul_le_mul_of_nonneg_left (le_of_not_ge h) hα.le
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hh), inv_nonneg.mpr hα.le]

private theorem integrable_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {g : Ω → ℝ} (hg : Measurable g)
    (hg2 : Integrable (fun x => g x ^ 2) ν) : Integrable g ν := by
  refine ((integrable_const (1 : ℝ)).add hg2).mono' hg.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    change |g x| ≤ 1 + g x ^ 2
    nlinarith [sq_nonneg (|g x| - 1), sq_abs (g x)]

private theorem integral_nonneg_of_disintegrates {Ω K : Type*} [m : MeasurableSpace Ω]
    [k : MeasurableSpace K] {μ : Measure Ω} [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    (hG : G ≤ m) {W : Ω → K} (hW : AEMeasurable W μ)
    {κ : @Kernel Ω K G k} [IsMarkovKernel κ]
    (hκ : @ApDisintegration.Specs.Disintegrates Ω Ω K m G k μ id W κ)
    {g : Ω × K → ℝ} (hg : Measurable[G.prod k] g) (hg0 : ∀ p, 0 ≤ g p)
    (hgi : ∀ᵐ ω ∂μ, Integrable (fun w => g (ω, w)) (κ ω))
    {B : Ω → ℝ} (hB : Integrable B μ)
    (hbound : ∀ᵐ ω ∂μ, (∫ w, g (ω, w) ∂κ ω) ≤ B ω) :
    Integrable (fun ω => g (ω, W ω)) μ ∧ (∫ ω, g (ω, W ω) ∂μ) ≤ ∫ ω, B ω ∂μ := by
  let _ : MeasurableSpace Ω := m
  let _ : MeasurableSpace (Ω × K) := G.prod k
  have hw : @AEMeasurable Ω (Ω × K) (G.prod k) m (fun ω => (ω, W ω)) μ :=
    @AEMeasurable.prodMk Ω Ω K m G k μ id W
      ⟨id, fun s hs => hG s hs, EventuallyEq.rfl⟩ hW
  have hgm : AEStronglyMeasurable (fun ω => g (ω, W ω)) μ := by
    exact (hg.comp_aemeasurable hw).aestronglyMeasurable
  have hcond := @condLExp_of_disintegrates Ω K m k μ inferInstance G hG W hW κ
    inferInstance hκ (fun p => ENNReal.ofReal (g p)) hg.ennreal_ofReal
  have hlin : (∫⁻ ω, ENNReal.ofReal (g (ω, W ω)) ∂μ) ≤ ∫⁻ ω, ENNReal.ofReal (B ω) ∂μ := by
    rw [← lintegral_condLExp hG μ, ← lintegral_congr_ae hcond]
    apply lintegral_mono_ae
    filter_upwards [hgi, hbound] with ω hi hb
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w => hg0 (ω, w))]
    exact ENNReal.ofReal_le_ofReal hb
  have hB0 : 0 ≤ᵐ[μ] B := hbound.mono fun ω hb =>
    (integral_nonneg fun w => hg0 (ω, w)).trans hb
  have hi : Integrable (fun ω => g (ω, W ω)) μ :=
    ⟨hgm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => hg0 (ω, W ω))).2
      (hlin.trans_lt ((hasFiniteIntegral_iff_ofReal hB0).1 hB.2))⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => hg0 (ω, W ω)),
    ← ofReal_integral_eq_lintegral_ofReal hB hB0] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hB0)).mp hlin

private theorem centered_truncate_exp_abs {K ι : Type*} [MeasurableSpace K] [Fintype ι]
    (ν : Measure K) [IsProbabilityMeasure ν]
    (X : ι → K → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X ν)
    (hX0 : ∀ i, ∀ᵐ x ∂ν, 0 ≤ X i x)
    (hX2 : ∀ i, Integrable (fun x => X i x ^ 2) ν)
    (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 2)
    (L : ι → ℝ) (hL : ∀ i, (∫ x, X i x ^ 2 ∂ν) ≤ L i)
    (α : ℝ) (hα : 0 < α) :
    (∫⁻ x, ENNReal.ofReal
      (Real.exp ((α / 2) * |∑ i, (truncate α (X i x) -
        (∫ y, truncate α (X i y) ∂ν)) * a i|)) ∂ν) ≤
      ENNReal.ofReal (2 * Real.exp (8 * (α / 2) ^ 2 * ∑ i, L i)) := by
  classical
  let T (i : ι) (x : K) := truncate α (X i x)
  let c (i : ι) := ∫ x, T i x ∂ν
  let Z (i : ι) (x : K) := (T i x - c i) * a i
  let S (x : K) := ∑ i, Z i x
  have hT (i : ι) : Measurable (T i) := (measurable_truncate α).comp (hX i)
  have hTi (i : ι) : Integrable (T i) ν := by
    apply Integrable.of_bound (hT i).aestronglyMeasurable α⁻¹
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncate_mem hα _).1]
      exact (truncate_mem hα _).2
  have hc (i : ι) : 0 ≤ c i ∧ c i ≤ α⁻¹ := by
    constructor
    · exact integral_nonneg fun x => (truncate_mem hα _).1
    · calc
        c i ≤ ∫ _ : K, α⁻¹ ∂ν :=
          integral_mono (hTi i) (integrable_const _) fun x => (truncate_mem hα _).2
        _ = α⁻¹ := by simp
  have hz (i : ι) : Measurable (Z i) := ((hT i).sub_const _).mul_const _
  have hz0 (i : ι) : (∫ x, Z i x ∂ν) = 0 := by
    simp [Z, integral_mul_const, integral_sub (hTi i) (integrable_const _), c]
  have hzb (i : ι) (x : K) : |Z i x| ≤ 2 * α⁻¹ := by
    have hTmem := truncate_mem hα (X i x)
    have hh : |T i x - c i| ≤ α⁻¹ := abs_le.2
      ⟨by dsimp [T]; linarith [(hc i).2, hTmem.1],
       by dsimp [T]; linarith [(hc i).1, hTmem.2]⟩
    rw [show Z i x = (T i x - c i) * a i from rfl, abs_mul, mul_comm 2]
    exact mul_le_mul hh (ha i) (abs_nonneg _) (inv_nonneg.mpr hα.le)
  have hz2 (i : ι) : (∫ x, ‖Z i x‖ ^ 2 ∂ν) ≤ 4 * L i := by
    have hcent : (∫ x, (T i x - c i) ^ 2 ∂ν) ≤ L i := calc
      _ = variance (T i) ν := (variance_eq_integral (hT i).aemeasurable).symm
      _ ≤ ∫ x, (T i x) ^ 2 ∂ν := variance_le_expectation_sq (hT i).aestronglyMeasurable
      _ ≤ ∫ x, X i x ^ 2 ∂ν := by
        refine integral_mono_ae ?_ (hX2 i) ?_
        · apply Integrable.of_bound ((hT i).pow_const 2).aestronglyMeasurable (α⁻¹ ^ 2)
          exact ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (truncate_mem hα _).1 (truncate_mem hα _).2 2
        · exact (hX0 i).mono fun x hx =>
            pow_le_pow_left₀ (truncate_mem hα _).1 (truncate_le hx) 2
      _ ≤ _ := hL i
    have hcent0 : 0 ≤ ∫ x, (T i x - c i) ^ 2 ∂ν :=
      integral_nonneg fun _ => sq_nonneg _
    have hai : (a i) ^ 2 ≤ 4 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (ha i) 2).trans_eq (by norm_num)
    simp only [Real.norm_eq_abs, sq_abs, Z, mul_pow, integral_mul_const]
    calc
      _ ≤ (∫ x, (T i x - c i) ^ 2 ∂ν) * 4 := mul_le_mul_of_nonneg_left hai hcent0
      _ ≤ 4 * L i := by linarith
  have hZi : iIndepFun Z ν :=
    hind.comp (fun i y => (truncate α y - c i) * a i)
      (fun i => ((measurable_truncate α).sub_const _).mul_const _)
  have hB : LocalUniformity.BernSpec.Bounds ν Z (2 * α⁻¹) (4 * ∑ i, L i) :=
    ⟨fun i => ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hzb i x,
      by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hz2 i⟩
  have hSe : Measurable S := Finset.measurable_sum _ (fun i _ => hz i)
  have hSb : ∀ᵐ x ∂ν, |S x| ≤ ∑ _ : ι, 2 * α⁻¹ :=
    ae_of_all _ fun x => (Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun i _ => hzb i x)
  have hM (t : ℝ) (ht : |t| = α / 2) :
      (∫⁻ x, ENNReal.ofReal (Real.exp (t * S x)) ∂ν) ≤
        ENNReal.ofReal (Real.exp (8 * (α / 2) ^ 2 * ∑ i, L i)) := by
    have ht' : |t| * (2 * α⁻¹) ≤ 1 := by
      rw [ht]
      field_simp [hα.ne']
      exact le_rfl
    have h := mgf_sum_bound hZi hz hz0 hB ht'
    have ht2 : t ^ 2 = (α / 2) ^ 2 := by rw [← sq_abs t, ht]
    have h' : mgf S ν t ≤ Real.exp (8 * (α / 2) ^ 2 * ∑ i, L i) := by
      have hS : (∑ j, Z j) = S := by ext x; simp [S, Finset.sum_apply]
      rw [hS, ht2] at h
      have he : 2 * (α / 2) ^ 2 * (4 * ∑ i, L i) = 8 * (α / 2) ^ 2 * ∑ i, L i := by ring
      rwa [he] at h
    rw [← ofReal_integral_eq_lintegral_ofReal (exp_integrable hSe hSb t)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal h'
  let t := α / 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  change (∫⁻ x, ENNReal.ofReal (Real.exp (t * |S x|)) ∂ν) ≤ _
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (t * S x)) +
          ENNReal.ofReal (Real.exp (-t * S x)) ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      rcases le_total 0 (S x) with hx | hx
      · rw [abs_of_nonneg hx]; exact le_add_right le_rfl
      · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; exact le_add_left le_rfl
    _ ≤ _ := by
      rw [lintegral_add_left' (hSe.const_mul t).exp.ennreal_ofReal.aemeasurable,
        two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      exact add_le_add (hM t (abs_of_nonneg ht)) (hM (-t) (by rw [abs_neg, abs_of_nonneg ht]))

theorem truncationBound : Specs.TruncationBound := by
  classical
  intro Ω V ι m mV mVs fV fι μ μp G hG C hC W hW κ hMarkov hκ D hD hWκ
    U f hU hf hU0 hf2 N hN _ M A K' _ _ hU2 henergy hentropy α hα
  let _ : MeasurableSpace Ω := m
  let _ : MeasurableSpace (Ω × (ι → ℝ)) := G.prod inferInstance
  let X (i : ι) (p : Ω × (ι → ℝ)) := U i p.1 * p.2 i
  let T (i : ι) (p : Ω × (ι → ℝ)) := truncate α (X i p)
  let c (i : ι) (ω : Ω) := ∫ w, T i (ω, w) ∂κ ω
  let E (ω : Ω) := ∑ i, (U i ω) ^ 2
  let L (i : ι) (ω : Ω) := D * (U i ω) ^ 2
  let B (i : ι) (ω : Ω) := α * L i ω
  let err (i : ι) (ω : Ω) := |X i (ω, W ω) - T i (ω, W ω)|
  let δ (i : ι) (ω : Ω) := |U i ω - c i ω|
  let t := α / 2
  let b (ω : Ω) := Real.log 2 + (8 * t ^ 2 * D) * E ω
  let S (v : V) (ω : Ω) := ∑ i, (T i (ω, W ω) - c i ω) * f i v ω
  have ht : 0 < t := by dsimp [t]; positivity
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hUm (i : ι) : Measurable (U i) := (hU i).mono hG le_rfl
  have hXm (i : ι) : Measurable (X i) :=
    ((hU i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)
  have hTm (i : ι) : Measurable (T i) := (measurable_truncate α).comp (hXm i)
  have hcm (i : ι) : Measurable[G] (c i) :=
    ((hTm i).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hEa : Measurable[G] E := Finset.measurable_sum _ (fun i _ => (hU i).pow_const 2)
  have hUi (i : ι) : Integrable (fun ω => (U i ω) ^ 2) μ := by
    refine hU2.mono' ((hUm i).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun i => (U i ω) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hBi (i : ι) : Integrable (B i) μ := ((hUi i).const_mul D).const_mul α
  have hTfiber (ω : Ω) (i : ι) : Integrable (fun w => T i (ω, w)) (κ ω) := by
    have hm : Measurable (fun w => T i (ω, w)) := by
      change Measurable (fun w : ι → ℝ => truncate α (U i ω * w i))
      exact (measurable_truncate α).comp ((measurable_pi_apply i : Measurable (fun w : ι → ℝ => w i)).const_mul (U i ω))
    refine Integrable.of_bound hm.aestronglyMeasurable α⁻¹ (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (truncate_mem hα _).1]
    exact (truncate_mem hα _).2
  have hc (ω : Ω) (i : ι) : 0 ≤ c i ω ∧ c i ω ≤ α⁻¹ := by
    refine ⟨integral_nonneg (fun w => (truncate_mem hα _).1), ?_⟩
    calc
      c i ω ≤ ∫ _ : ι → ℝ, α⁻¹ ∂κ ω :=
        integral_mono (hTfiber ω i) (integrable_const _) fun w => (truncate_mem hα _).2
      _ = α⁻¹ := by simp
  have hTcomp (i : ι) : AEMeasurable (fun ω => T i (ω, W ω)) μ :=
    (measurable_truncate α).comp_aemeasurable
      ((hUm i).aemeasurable.mul ((measurable_pi_apply i).comp_aemeasurable hW))
  -- Take the conditional integral of the clipping error before inserting the message.
  have hcharge (i : ι) : ∀ᵐ ω ∂μ,
      Integrable (fun w => |X i (ω, w) - T i (ω, w)|) (κ ω) ∧
      (∫ w, |X i (ω, w) - T i (ω, w)| ∂κ ω) ≤ B i ω ∧ δ i ω ≤ B i ω := by
    filter_upwards [hWκ, hU0] with ω hκω hUω
    obtain ⟨hw0, hw1, hw2, hwD⟩ := hκω.2 i
    have hwI := integrable_of_integrable_sq (measurable_pi_apply i) hw2
    have hXi : Integrable (fun w => X i (ω, w)) (κ ω) := hwI.const_mul (U i ω)
    have hXi2 : Integrable (fun w => X i (ω, w) ^ 2) (κ ω) := by
      simpa only [X, mul_pow] using hw2.const_mul (U i ω ^ 2)
    have htailInt := (hXi.sub (hTfiber ω i)).abs
    have htail : (∫ w, |X i (ω, w) - T i (ω, w)| ∂κ ω) ≤ B i ω := calc
      _ ≤ ∫ w, α * X i (ω, w) ^ 2 ∂κ ω := by
        exact integral_mono_ae htailInt (hXi2.const_mul α) <|
          hw0.mono fun w hw => truncate_error hα (mul_nonneg (hUω i) hw)
      _ = α * ((U i ω) ^ 2 * ∫ w, (w i) ^ 2 ∂κ ω) := by
        simp only [X, mul_pow, integral_const_mul]
      _ ≤ B i ω := by
        dsimp [B, L]
        rw [mul_comm D]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwD (sq_nonneg _)) hα.le
    have hmean : (∫ w, X i (ω, w) - T i (ω, w) ∂κ ω) = U i ω - c i ω := by
      rw [integral_sub hXi (hTfiber ω i)]
      simp [X, c, integral_const_mul, hw1]
    refine ⟨htailInt, htail, ?_⟩
    dsimp [δ]
    rw [← hmean, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (by simpa only [Real.norm_eq_abs] using htail)
  have hErr (i : ι) : Integrable (err i) μ ∧ (∫ ω, err i ω ∂μ) ≤ ∫ ω, B i ω ∂μ := by
    have hm : Measurable (fun p => |X i p - T i p|) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hXm i).sub (hTm i)).norm
    exact integral_nonneg_of_disintegrates hG hW hκ hm (fun _ => abs_nonneg _)
      ((hcharge i).mono fun _ h => h.1) (hBi i) ((hcharge i).mono fun _ h => h.2.1)
  have hδ (i : ι) : Integrable (δ i) μ := by
    have hm : Measurable (δ i) := by
      simpa only [δ, Real.norm_eq_abs, Pi.sub_apply] using
        ((hUm i).sub ((hcm i).mono hG le_rfl)).norm
    exact (hBi i).mono' hm.aestronglyMeasurable <| by
      simpa only [δ, Real.norm_eq_abs, abs_abs] using (hcharge i).mono (fun _ h => h.2.2)
  have hZb (ω : Ω) (i : ι) : |T i (ω, W ω) - c i ω| ≤ α⁻¹ := by
    have hTmem := truncate_mem hα (X i (ω, W ω))
    exact abs_le.2 ⟨by dsimp [T]; linarith [(hc ω i).2, hTmem.1],
      by dsimp [T]; linarith [(hc ω i).1, hTmem.2]⟩
  have hZmeas (i : ι) : AEMeasurable (fun ω => T i (ω, W ω) - c i ω) μ :=
    (hTcomp i).sub ((hcm i).mono hG le_rfl).aemeasurable
  have hS (v : V) : Integrable (S v) μ := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hm := (hZmeas i).mul ((hf i v).mono hG le_rfl).aemeasurable
    refine Integrable.of_bound hm.aestronglyMeasurable (α⁻¹ * 2) ?_
    filter_upwards [hf2] with ω hfω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hZb ω i) (hfω i v) (abs_nonneg _) (inv_nonneg.mpr hα.le)
  have hMoment (v : V) : ∀ᵐ ω ∂μ,
      μ⁻[fun x => ENNReal.ofReal (Real.exp (t * |S v x|))|G] ω ≤
        ENNReal.ofReal (Real.exp (b ω)) := by
    let g (p : Ω × (ι → ℝ)) := ENNReal.ofReal (Real.exp
      (t * |∑ i, (T i p - c i p.1) * f i v p.1|))
    have hg : Measurable g := by
      have hs : Measurable (fun p : Ω × (ι → ℝ) =>
          ∑ i, (T i p - c i p.1) * f i v p.1) :=
        Finset.measurable_sum _ fun i _ =>
          ((hTm i).sub ((hcm i).comp measurable_fst)).mul ((hf i v).comp measurable_fst)
      simpa only [g, Real.norm_eq_abs] using (hs.norm.const_mul t).exp.ennreal_ofReal
    have he := @condLExp_of_disintegrates Ω (ι → ℝ) m _ μ μp G hG W hW κ hMarkov hκ g hg
    filter_upwards [he, hWκ, hU0, hf2] with ω heω hw hu hfv
    change (∫⁻ w, g (ω, w) ∂κ ω) = μ⁻[fun x => ENNReal.ofReal (Real.exp (t * |S v x|))|G] ω at heω
    rw [← heω]
    have hx (i : ι) : Measurable (fun w : ι → ℝ => X i (ω, w)) := by
      change Measurable (fun w : ι → ℝ => U i ω * w i)
      exact (measurable_pi_apply i : Measurable (fun w : ι → ℝ => w i)).const_mul (U i ω)
    have hind : iIndepFun (fun i w => X i (ω, w)) (κ ω) :=
      hw.1.comp (fun i x => U i ω * x) (fun _ => measurable_const.mul measurable_id)
    have hx0 (i : ι) : ∀ᵐ w ∂κ ω, 0 ≤ X i (ω, w) :=
      (hw.2 i).1.mono fun w hw0 => mul_nonneg (hu i) hw0
    have hx2 (i : ι) : Integrable (fun w => X i (ω, w) ^ 2) (κ ω) := by
      simpa only [X, mul_pow] using (hw.2 i).2.2.1.const_mul (U i ω ^ 2)
    have hL (i : ι) : (∫ w, X i (ω, w) ^ 2 ∂κ ω) ≤ L i ω := by
      simp only [X, L, mul_pow, integral_const_mul]
      rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (hw.2 i).2.2.2 (sq_nonneg _)
    have hm := centered_truncate_exp_abs (κ ω) (fun i w => X i (ω, w)) hx hind hx0 hx2
      (fun i => f i v ω) (fun i => hfv i v) (fun i => L i ω) hL α hα
    refine hm.trans_eq ?_
    dsimp [b, E, L]
    rw [Real.exp_add, Real.exp_log (by norm_num : 0 < (2 : ℝ)), ← Finset.mul_sum]
    congr 2
    dsimp [t]
    ring
  have hb : Measurable[G] b := measurable_const.add (measurable_const.mul hEa)
  have hbi : Integrable b μ := (integrable_const _).add (hU2.const_mul _)
  have hSbound := CodingMessageBound.messageBound μ G hG C hC S hS t ht b hb hbi hMoment
  have hbInt : (∫ ω, b ω ∂μ) = Real.log 2 + (8 * t ^ 2 * D) * ∫ ω, E ω ∂μ := by
    dsimp [b]
    rw [integral_add (integrable_const _) (hU2.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
  rw [hbInt] at hSbound
  let target (ω : Ω) := |∑ i, U i ω * (W ω i - 1) * f i (C ω) ω|
  let cost (ω : Ω) := ∑ i, 2 * (err i ω + δ i ω)
  have hCost : Integrable cost μ :=
    integrable_finsetSum _ fun i _ => ((hErr i).1.add (hδ i)).const_mul 2
  have hSactual : Integrable (fun ω => |S (C ω) ω|) μ := by
    let F (v : V) := (C ⁻¹' {v}).indicator (fun ω => |S v ω|)
    have he : (fun ω => |S (C ω) ω|) = fun ω => ∑ v, F v ω := by
      ext ω
      symm
      rw [Finset.sum_eq_single (C ω)]
      · simp [F]
      · intro v _ hv
        have hnot : ω ∉ C ⁻¹' {v} := by simpa [eq_comm] using hv
        simp [F, hnot]
      · simp
    rw [he]
    exact integrable_finsetSum _ fun v _ => (hS v).abs.indicator (hC (measurableSet_singleton v))
  have hpt : ∀ᵐ ω ∂μ, target ω ≤ |S (C ω) ω| + cost ω := by
    filter_upwards [hf2] with ω hω
    have he (i : ι) :
        U i ω * (W ω i - 1) * f i (C ω) ω =
          (T i (ω, W ω) - c i ω) * f i (C ω) ω +
            ((X i (ω, W ω) - T i (ω, W ω)) - (U i ω - c i ω)) * f i (C ω) ω := by
      dsimp [X]
      ring
    simp only [target, S, cost, he, Finset.sum_add_distrib]
    refine (abs_add_le ..).trans (add_le_add_right ?_ _)
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have habs : |(X i (ω, W ω) - T i (ω, W ω)) - (U i ω - c i ω)| ≤
        err i ω + δ i ω := by
      simpa only [err, δ, sub_eq_add_neg, abs_neg] using
        abs_add_le (X i (ω, W ω) - T i (ω, W ω)) (-(U i ω - c i ω))
    rw [mul_comm 2]
    exact mul_le_mul habs (hω i (C ω)) (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hTarget : (∫ ω, target ω ∂μ) ≤
      (∫ ω, |S (C ω) ω| ∂μ) + ∫ ω, cost ω ∂μ := by
    have hfC (i : ι) : Measurable (fun ω => f i (C ω) ω) := by
      have hp : Measurable (fun p : Ω × V => f i p.2 p.1) :=
        measurable_from_prod_countable_left (fun v => (hf i v).mono hG le_rfl)
      exact hp.comp (measurable_id.prodMk hC)
    have hw (i : ι) : AEMeasurable (fun ω => W ω i) μ :=
      (measurable_pi_apply i).comp_aemeasurable hW
    have hm : AEMeasurable target μ := by
      have hsum : AEMeasurable (fun ω => ∑ i, U i ω * (W ω i - 1) * f i (C ω) ω) μ := by
        have he : (fun ω => ∑ i, U i ω * (W ω i - 1) * f i (C ω) ω) =
            ∑ i, fun ω => U i ω * (W ω i - 1) * f i (C ω) ω := by
          funext ω
          simp only [Finset.sum_apply]
        rw [he]
        exact Finset.aemeasurable_sum _ fun i _ =>
          ((hUm i).aemeasurable.mul ((hw i).sub_const 1)).mul (hfC i).aemeasurable
      simpa only [target, Real.norm_eq_abs] using hsum.norm
    have hi : Integrable target μ := (hSactual.add hCost).mono' hm.aestronglyMeasurable <| by
      filter_upwards [hpt] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact hω
    rw [← integral_add hSactual hCost]
    exact integral_mono_ae hi (hSactual.add hCost) hpt
  have hCostBound : (∫ ω, cost ω ∂μ) ≤ 4 * α * D * ∫ ω, E ω ∂μ := by
    have hδB (i : ι) : (∫ ω, δ i ω ∂μ) ≤ ∫ ω, B i ω ∂μ :=
      integral_mono_ae (hδ i) (hBi i) ((hcharge i).mono fun _ h => h.2.2)
    calc
      _ = ∑ i, ∫ ω, 2 * (err i ω + δ i ω) ∂μ :=
        integral_finsetSum _ (fun i _ => ((hErr i).1.add (hδ i)).const_mul 2)
      _ = ∑ i, 2 * ((∫ ω, err i ω ∂μ) + ∫ ω, δ i ω ∂μ) :=
        Finset.sum_congr rfl fun i _ => by
          rw [integral_const_mul, integral_add (hErr i).1 (hδ i)]
      _ ≤ ∑ i, 4 * ∫ ω, B i ω ∂μ :=
        Finset.sum_le_sum fun i _ => by linarith [(hErr i).2, hδB i]
      _ = _ := by
        dsimp [B, L, E]
        rw [integral_finsetSum _ (fun i _ => hUi i), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [integral_const_mul]
        ring
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.add_one_le_exp 1
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith
    simpa only [Real.log_exp] using Real.log_le_log (by norm_num : (0 : ℝ) < 2) he
  have hS' : (∫ ω, |S (C ω) ω| ∂μ) ≤
      4 * α * D * (∫ ω, E ω ∂μ) + 2 * (K' + 1) / α := by
    have hScaled : (∫ ω, |S (C ω) ω| ∂μ) * α ≤
        (4 * α * D * (∫ ω, E ω ∂μ) + 2 * (K' + 1) / α) * α := by
      rw [add_mul, div_mul_cancel₀ _ hα.ne']
      dsimp [t] at hSbound
      linarith [show 8 * (α / 2) ^ 2 * D * (∫ ω, E ω ∂μ) =
        2 * α * α * D * (∫ ω, E ω ∂μ) by ring]
    exact le_of_mul_le_mul_right hScaled hα
  have henergy' : 8 * α * D * (∫ ω, E ω ∂μ) ≤ 8 * α * D * (A * N * M) :=
    mul_le_mul_of_nonneg_left henergy (by positivity)
  change (∫ ω, target ω ∂μ) / N ≤ _
  apply (div_le_iff₀ hNr).2
  calc
    _ ≤ 8 * α * D * (A * N * M) + 2 * (K' + 1) / α := by linarith
    _ = _ := by field_simp

end OrdinaryV89.CodingTruncation
