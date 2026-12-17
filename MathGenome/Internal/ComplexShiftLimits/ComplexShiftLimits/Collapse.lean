import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Collapse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CollapseExpansion
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ShiftLaws
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits.Collapse

open ShiftSpec CollapseTransformSpec CollapseExpansionSpec
open ShiftLimits.ProcessSpec (shiftedRow finiteMarginal finiteProjection)

noncomputable section

abbrev zeroLaw := CollapseSpec.zeroLaw
abbrev geometricTransform := CollapseSpec.geometricTransform
abbrev radialSummable := CollapseSpec.radialSummable

private theorem cosineIntegral (x : ℝ) :
    (∫ s : ℝ in Set.Ioi 0, Real.exp (-s) * Real.cos (s * x)) = (1 + x ^ 2)⁻¹ := by
  let a : ℂ := -1 + (x : ℂ) * Complex.I
  have ha : a.re < 0 := by simp [a]
  have he (s : ℝ) : (Complex.exp (a * (s : ℂ))).re =
      Real.exp (-s) * Real.cos (s * x) := by
    rw [Complex.exp_re]
    simp [a, Complex.mul_re, Complex.mul_im, mul_comm]
  simp_rw [← he]
  change (∫ s : ℝ in Set.Ioi 0, RCLike.re (Complex.exp (a * (s : ℂ)))) = _
  rw [integral_re (integrableOn_exp_mul_complex_Ioi ha 0),
    integral_exp_mul_complex_Ioi ha]
  simp [Complex.div_re, Complex.normSq_apply, a, pow_two, one_div, add_comm, RCLike.re_to_complex]

theorem arctanIntegral : CollapseSpec.arctanIntegral := by
  let k (x s : ℝ) := Real.exp (-s) * Real.sin (s * x) / s
  let l (x s : ℝ) := Real.exp (-s) * Real.cos (s * x)
  have hki (x : ℝ) : IntegrableOn (k x) (Set.Ioi 0) := by
    refine ((integrableOn_exp_neg_Ioi 0).mul_const |x|).mono'
      (by
        have hm : Measurable (k x) := by dsimp [k]; fun_prop
        exact hm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hp : 0 < s := hs
    dsimp only [k]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos hp, div_le_iff₀ hp]
    calc
      Real.exp (-s) * |Real.sin (s * x)| ≤ Real.exp (-s) * |s * x| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.exp_nonneg _)
      _ = (Real.exp (-s) * |x|) * s := by rw [abs_mul, abs_of_pos hp]; ring
  have hd (x : ℝ) : HasDerivAt (fun y => ∫ s : ℝ in Set.Ioi 0, k y s) ((1 + x ^ 2)⁻¹) x := by
    rw [← cosineIntegral x]
    change HasDerivAt (fun y => ∫ s : ℝ in Set.Ioi 0, k y s)
      (∫ s : ℝ in Set.Ioi 0, l x s) x
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
      (bound := fun s => Real.exp (-s)) univ_mem ?_ (hki x) ?_ ?_
      (integrableOn_exp_neg_Ioi 0) ?_).2
    · exact Eventually.of_forall fun y => (hki y).aestronglyMeasurable
    · unfold l
      fun_prop
    · exact Eventually.of_forall fun s y _ => by
        dsimp only [l]
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs y _
      have h := ((((hasDerivAt_id y).const_mul s).sin).const_mul (Real.exp (-s))).div_const s
      have hs' : s ≠ 0 := ne_of_gt hs
      convert h using 1
      · rfl
      change Real.exp (-s) * Real.cos (s * y) = _
      simp only [id_eq, mul_one]
      field_simp
  have hd' (x : ℝ) :
      HasDerivAt (fun y => (∫ s : ℝ in Set.Ioi 0, k y s) - Real.arctan y) 0 x := by
    convert (hd x).sub (Real.hasDerivAt_arctan x) using 1
    simp [one_div]
  intro x
  refine ⟨hki x, ?_⟩
  have h := is_const_of_deriv_eq_zero (fun y => (hd' y).differentiableAt)
    (fun y => (hd' y).deriv) x 0
  exact sub_eq_zero.mp (by simpa [k] using h)

/-- The bounded arctangent test, with value zero at radius zero. -/
private def radiusScore (r : ℝ) : ℝ :=
  if r = 0 then 0 else 1 / 2 + Real.arctan (Real.log r) / Real.pi

private def score (z : ℂ) : ℝ := radiusScore ‖z‖

private theorem radiusScore_pos {r : ℝ} (hr : r ≠ 0) : 0 < radiusScore r := by
  rw [radiusScore, ite_eq_right hr]
  have h := (lt_div_iff₀ Real.pi_pos).2 (show (-1 / 2 : ℝ) * Real.pi <
      Real.arctan (Real.log r) by linarith [Real.neg_pi_div_two_lt_arctan (Real.log r)])
  linarith

private theorem radiusScore_nonneg (r : ℝ) : 0 ≤ radiusScore r := by
  by_cases hr : r = 0
  · simp [hr, radiusScore]
  · exact (radiusScore_pos hr).le

private theorem radiusScore_le_one (r : ℝ) : radiusScore r ≤ 1 := by
  by_cases hr : r = 0
  · simp [hr, radiusScore]
  · rw [radiusScore, ite_eq_right hr]
    have h := (div_lt_iff₀ Real.pi_pos).2 (show Real.arctan (Real.log r) < (1 / 2) * Real.pi by
      linarith [Real.arctan_lt_pi_div_two (Real.log r)])
    linarith

private theorem radiusScore_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    radiusScore a ≤ radiusScore b := by
  simp only [radiusScore, ite_eq_right ha.ne', ite_eq_right (ha.trans_le hab).ne']
  exact add_le_add_right (div_le_div_of_nonneg_right
    (Real.arctan_strictMono.monotone (Real.log_le_log ha hab)) Real.pi_pos.le) _

private theorem continuous_score : Continuous score := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    have hlog : Tendsto (fun z : ℂ => Real.log ‖z‖) (𝓝[≠] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun z : ℂ => ‖z‖)
        (by simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with z hz; exact norm_pos_iff.mpr hz))
    have h := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hlog
    have ht : Tendsto (fun z : ℂ => 1 / 2 + Real.arctan (Real.log ‖z‖) / Real.pi)
        (𝓝[≠] 0) (𝓝 0) := by
      have heq : (1 / 2 : ℝ) + (-(Real.pi / 2)) / Real.pi = 0 := by
        field_simp; ring
      rw [← heq]
      exact (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (h.div_const Real.pi)
    rw [ContinuousAt, ← pure_sup_nhdsNE (0 : ℂ), tendsto_sup]
    refine ⟨?_, ?_⟩
    · exact tendsto_pure_nhds score 0
    · rw [show score 0 = 0 by simp [score, radiusScore]]
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := {0}ᶜ) (a := (0 : ℂ))] with z hz
      simp [score, radiusScore, norm_eq_zero, show z ≠ 0 from hz]
  · have he : score =ᶠ[𝓝 z] fun z => 1 / 2 + Real.arctan (Real.log ‖z‖) / Real.pi := by
      filter_upwards [IsOpen.mem_nhds isClosed_singleton.isOpen_compl (show z ∈ ({0} : Set ℂ)ᶜ from hz)] with w hw
      simp [score, radiusScore, norm_eq_zero, show w ≠ 0 from hw]
    have hh : ContinuousAt (fun z : ℂ => 1 / 2 + Real.arctan (Real.log ‖z‖) / Real.pi) z :=
      continuousAt_const.add (((Real.continuous_arctan.continuousAt).comp
        (continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hz))).div_const _)
    exact hh.congr he.symm

private theorem score_zero : score 0 = 0 := by simp [score, radiusScore]

open private integral_uniformPrefix_eq_sum from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
open private integral_empirical from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ShiftLaws

private def prefixScore (a : Path ℂ) (N : Positive) (h : ℤ) : ℝ :=
  ∫ n : ℕ, score (a ((n : ℤ) + h)) ∂(uniformPrefix N : Measure ℕ)

private theorem shiftedScoreTendsto {a : Path ℂ} {N : ℕ → Positive}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hzero : Tendsto (fun j => prefixScore a (N j) 0) atTop (𝓝 0)) (h : ℤ) :
    Tendsto (fun j => prefixScore a (N j) h) atTop (𝓝 0) := by
  have hb (j : ℕ) : ‖prefixScore a (N j) h - prefixScore a (N j) 0‖ ≤
      (2 * (h.natAbs : ℝ)) / (N j : ℕ) := by
    simpa [prefixScore] using ShiftLimits.uniformPrefix_translation_bound (N j) h
      (fun i => score (a i)) 1 fun i => by
        simp [score, Real.norm_eq_abs, abs_of_nonneg (radiusScore_nonneg _), radiusScore_le_one]
  have hsmall : Tendsto (fun j => (2 * (h.natAbs : ℝ)) / (N j : ℕ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp hN)).const_mul (2 * (h.natAbs : ℝ)))
  have hd : Tendsto (fun j => prefixScore a (N j) h - prefixScore a (N j) 0) atTop (𝓝 0) :=
    squeeze_zero_norm hb hsmall
  simpa using hd.add hzero

set_option maxHeartbeats 500000 in
private theorem limit_iff_prefixScore (a : Path ℂ) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    IsShiftLimitAlong (fun _ => a) N zeroLaw ↔
      Tendsto (fun j => prefixScore a (N j) 0) atTop (𝓝 0) := by
  constructor
  · intro h
    let g := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : Path ℂ => score (x 0)) (continuous_score.comp (continuous_apply 0)) 1
      (fun x => by simp [score, Real.norm_eq_abs, abs_of_nonneg (radiusScore_nonneg _),
        radiusScore_le_one])
    have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.2) g
    have he (j : ℕ) : (∫ x, g x ∂(empiricalLaw a (N j) : Measure (Path ℂ))) =
        prefixScore a (N j) 0 :=
      integral_empirical a _ g.continuous.aestronglyMeasurable
    simp_rw [he] at hg
    simpa [g, zeroLaw, CollapseSpec.zeroLaw, score_zero] using hg
  · intro ht
    refine (ShiftLaws.finiteWindowTests (fun _ => a) N zeroLaw).2 ⟨hN, ?_⟩
    intro H g
    have hproj : Continuous (finiteProjection (E := ℂ) H) :=
      continuous_pi fun i => continuous_apply (i : ℤ)
    have he (j : ℕ) :
        (∫ x, g x ∂(finiteMarginal H (empiricalLaw a (N j)) : Measure (H → ℂ))) =
          ∫ n : ℕ, g (finiteProjection H (shiftedRow a n)) ∂(uniformPrefix (N j) : Measure ℕ) := by
      rw [finiteMarginal, ProbabilityMeasure.toMeasure_map _,
        integral_map hproj.measurable.aemeasurable g.continuous.aestronglyMeasurable]
      exact integral_empirical a _ (g.continuous.comp hproj).aestronglyMeasurable
    have hz : (∫ x, g x ∂(finiteMarginal H zeroLaw : Measure (H → ℂ))) = g 0 := by
      rw [finiteMarginal, ProbabilityMeasure.toMeasure_map _]
      change (∫ x, g x ∂((Measure.dirac (0 : Path ℂ)).map (finiteProjection H))) = g 0
      rw [Measure.map_dirac' hproj.measurable, integral_dirac]
      rfl
    simp_rw [he, hz]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt (ε / 2) (by positivity)
    have hpos : 0 < radiusScore δ := radiusScore_pos hδ.ne'
    let C := 2 * ‖g‖ / radiusScore δ
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hp (x : H → ℂ) : ‖g x - g 0‖ ≤ ε / 2 + C * ∑ h : H, score (x h) := by
      by_cases hx : dist x 0 < δ
      · have hh := hd hx
        rw [dist_eq_norm] at hh
        exact hh.le.trans (le_add_of_nonneg_right (mul_nonneg hC (Finset.sum_nonneg fun _ _ =>
          radiusScore_nonneg _)))
      · have hh : ∃ h : H, δ ≤ ‖x h‖ := by
          by_contra! hn
          apply hx
          rw [dist_pi_lt_iff hδ]
          simpa [dist_zero_right] using hn
        obtain ⟨h, hh⟩ := hh
        have hs : radiusScore δ ≤ ∑ i : H, score (x i) :=
          (radiusScore_mono hδ hh).trans
            (Finset.single_le_sum (fun i _ => radiusScore_nonneg ‖x i‖) (Finset.mem_univ h))
        calc
          ‖g x - g 0‖ ≤ 2 * ‖g‖ := by
            linarith [(norm_sub_le (g x) (g 0)), g.norm_coe_le_norm x, g.norm_coe_le_norm 0]
          _ = C * radiusScore δ := by dsimp [C]; field_simp
          _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hs hC]
    have hlim : Tendsto (fun j => ε / 2 + C * ∑ i : H, prefixScore a (N j) i) atTop (𝓝 (ε / 2)) := by
      have hsum := tendsto_finsetSum (Finset.univ : Finset H) (fun i (_ : i ∈ (Finset.univ : Finset H)) =>
        shiftedScoreTendsto hN ht (i : ℤ))
      simpa using tendsto_const_nhds.add (hsum.const_mul C)
    filter_upwards [(tendsto_order.mp hlim).2 ε (by linarith)] with j hj
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ hj
    let μ : Measure ℕ := uniformPrefix (N j)
    let X n := finiteProjection H (shiftedRow a n)
    have hi : Integrable (fun n => g (X n)) μ :=
      Integrable.of_bound (by fun_prop) ‖g‖ (Eventually.of_forall fun n => g.norm_coe_le_norm _)
    have hs (i : H) : Integrable (fun n : ℕ => score (X n i)) μ :=
      Integrable.of_bound ((continuous_score.measurable.comp (measurable_of_countable _)).aestronglyMeasurable) 1
        (Eventually.of_forall fun n => by
        simp [score, Real.norm_eq_abs, abs_of_nonneg (radiusScore_nonneg _), radiusScore_le_one])
    change ‖(∫ n, g (X n) ∂μ) - g 0‖ ≤ _
    rw [← show (∫ _ : ℕ, g 0 ∂μ) = g 0 by simp, ← integral_sub hi (integrable_const _)]
    calc
      _ ≤ ∫ n, ‖g (X n) - g 0‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ n, ε / 2 + C * ∑ i : H, score (X n i) ∂μ := by
        apply integral_mono (hi.sub (integrable_const _)).norm
          ((integrable_const _).add ((integrable_finsetSum (Finset.univ : Finset H) fun i _ => hs i).const_mul C))
        intro n
        exact hp (X n)
      _ = _ := by
        rw [integral_add (integrable_const _) ((integrable_finsetSum (Finset.univ : Finset H) fun i _ => hs i).const_mul C),
          integral_const_mul, integral_finsetSum (Finset.univ : Finset H) (fun i _ => hs i)]
        simp [prefixScore, X, μ, finiteProjection, shiftedRow]

private def weightedScore (a : Path ℂ) (W : ℝ → ℝ) (N : Positive) : ℝ :=
  (∑ n ∈ Finset.Icc 1 (N : ℕ), W ((n : ℝ) / (N : ℕ)) * score (a n)) / (N : ℕ)

private theorem prefixScore_eq_sum (a : Path ℂ) (N : Positive) :
    prefixScore a N 0 = (∑ n ∈ Finset.Icc 1 (N : ℕ), score (a n)) / (N : ℕ) := by
  rw [prefixScore, integral_uniformPrefix_eq_sum]
  have he : Finset.Icc 1 (N : ℕ) = Finset.Ico 1 ((N : ℕ) + 1) := by
    ext n
    simp
  rw [he, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp [Nat.add_comm]

private theorem weight_nonneg {W : ℝ → ℝ} (hw : IsCollapseWeight W) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ W x := by
  rcases hx.eq_or_lt with he | he
  · subst x
    have hz : W 0 = 0 := by
      have h : Set.EqOn W (fun _ => 0) (Set.Iio 0) := fun y hy =>
        by_contra fun hy0 => (not_lt_of_ge (hw.2.1 hy0).1) hy
      exact h.closure hw.1.continuous continuous_const (show (0 : ℝ) ∈ closure (Set.Iio 0) by rw [closure_Iio]; exact Set.self_mem_Iic)
    rw [hz]
  · rcases hx'.eq_or_lt with he' | he'
    · subst x
      have h : Set.EqOn W (fun _ => 0) (Set.Ioi 1) := fun y hy =>
        by_contra fun hy0 => (not_lt_of_ge (hw.2.1 hy0).2) hy
      have hz := h.closure hw.1.continuous continuous_const (show (1 : ℝ) ∈ closure (Set.Ioi 1) by
        rw [closure_Ioi]; exact Set.self_mem_Ici)
      exact hz.ge
    · exact (hw.2.2.1 x ⟨he, he'⟩).le

private theorem weighted_le_prefix {W : ℝ → ℝ} (hw : IsCollapseWeight W)
    (a : Path ℂ) (N : Positive) :
    0 ≤ weightedScore a W N ∧ weightedScore a W N ≤ prefixScore a N 0 := by
  rw [prefixScore_eq_sum, weightedScore]
  have hx (n : ℕ) (hn : n ∈ Finset.Icc 1 (N : ℕ)) : (n : ℝ) / (N : ℕ) ≤ 1 :=
    (div_le_one (by exact_mod_cast N.pos)).mpr (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
  refine ⟨div_nonneg (Finset.sum_nonneg fun n hn => ?_) (by positivity),
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => ?_) (by positivity)⟩
  · exact mul_nonneg (weight_nonneg hw _ (by positivity) (hx n hn)) (radiusScore_nonneg _)
  · exact mul_le_of_le_one_left (radiusScore_nonneg _) (hw.2.2.2 _)

private theorem edge_count (N : Positive) {δ : ℝ} (hδ : 0 < δ) :
    let S := Finset.Icc 1 (N : ℕ)
    ((S.filter (fun n : ℕ => (n : ℝ) / (N : ℕ) < δ)).card : ℝ) +
      ((S.filter (fun n : ℕ => 1 - δ < (n : ℝ) / (N : ℕ))).card : ℝ) ≤
      2 * (δ * (N : ℕ) + 1) := by
  dsimp only
  let B := Finset.range (⌊δ * ((N : ℕ) : ℝ)⌋₊ + 1)
  let S := Finset.Icc 1 (N : ℕ)
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
  have h₁ : (S.filter fun n : ℕ => (n : ℝ) / (N : ℕ) < δ).card ≤ B.card := by
    apply Finset.card_le_card
    intro n hn
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.le_floor ((div_lt_iff₀ hN).mp (Finset.mem_filter.mp hn).2).le)
  have h₂ : (S.filter fun n : ℕ => 1 - δ < (n : ℝ) / (N : ℕ)).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun n => (N : ℕ) - n)
    · intro n hn
      obtain ⟨hn, hh⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      have hnN := (Finset.mem_Icc.mp hn).2
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le (Nat.le_floor _)
      rw [Nat.cast_sub hnN]
      linarith [(lt_div_iff₀ hN).mp hh]
    · intro n hn m hm he
      have hnN := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).1).2
      have hmN := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).1).2
      dsimp at he
      omega
  have hB : (B.card : ℝ) ≤ δ * (N : ℕ) + 1 := by
    simp [B, Nat.floor_le (mul_nonneg hδ.le hN.le)]
  have h₁' : ((S.filter fun n : ℕ => (n : ℝ) / (N : ℕ) < δ).card : ℝ) ≤ B.card := by exact_mod_cast h₁
  have h₂' : ((S.filter fun n : ℕ => 1 - δ < (n : ℝ) / (N : ℕ)).card : ℝ) ≤ B.card := by exact_mod_cast h₂
  change _ + _ ≤ _
  exact (add_le_add h₁' h₂').trans (by linarith)

private theorem prefix_le_weighted {W : ℝ → ℝ} (hw : IsCollapseWeight W)
    (a : Path ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : Positive,
      prefixScore a N 0 ≤ weightedScore a W N / c + 2 * δ + 2 / (N : ℕ) := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : δ ≤ 1 - δ)) hw.1.continuous.continuousOn
  have hc := hw.2.2.1 x (show x ∈ Set.Ioo 0 1 from ⟨hδ.trans_le hx.1, by linarith [hx.2]⟩)
  refine ⟨W x, hc, fun N => ?_⟩
  let S := Finset.Icc 1 (N : ℕ)
  let t (n : ℕ) := (n : ℝ) / (N : ℕ)
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
  have hp (n : ℕ) (hn : n ∈ S) :
      score (a n) ≤ W (t n) * score (a n) / W x +
        (if t n < δ then 1 else 0) + (if 1 - δ < t n then 1 else 0) := by
    have hbase : 0 ≤ W (t n) * score (a n) / W x :=
      div_nonneg (mul_nonneg (weight_nonneg hw _ (by positivity : 0 ≤ (n : ℝ) / (N : ℕ))
        ((div_le_one hN).mpr (by exact_mod_cast (Finset.mem_Icc.mp hn).2)))
        (radiusScore_nonneg _)) hc.le
    have hscore : score (a n) ≤ 1 := radiusScore_le_one _
    by_cases hl : t n < δ <;> by_cases hr : 1 - δ < t n <;> simp only [hl, hr, ite_true, ite_false]
    · linarith
    · linarith
    · linarith
    · rw [add_zero, add_zero, le_div_iff₀ hc]
      rw [mul_comm (score (a n)) (W x)]
      exact mul_le_mul_of_nonneg_right (hmin (show t n ∈ Set.Icc δ (1 - δ) from
        ⟨le_of_not_gt hl, le_of_not_gt hr⟩)) (radiusScore_nonneg _)
  have hs := Finset.sum_le_sum hp
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one] at hs
  have hh : ((S.filter (fun n => t n < δ)).card : ℝ) +
      ((S.filter (fun n => 1 - δ < t n)).card : ℝ) ≤ 2 * (δ * (N : ℕ) + 1) :=
    edge_count N hδ
  have hb : (∑ n ∈ S, score (a n)) ≤
      (∑ n ∈ S, W (t n) * score (a n)) / W x + 2 * (δ * (N : ℕ) + 1) :=
    hs.trans (by rw [add_assoc]; exact add_le_add_right hh _)
  rw [prefixScore_eq_sum, weightedScore, div_le_iff₀ hN]
  convert hb using 1
  field_simp [hN.ne', hc.ne']; ring

private theorem weighted_tendsto_iff {W : ℝ → ℝ} (hw : IsCollapseWeight W)
    (a : Path ℂ) (N : ℕ → Positive) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => weightedScore a W (N j)) atTop (𝓝 0) ↔
      Tendsto (fun j => prefixScore a (N j) 0) atTop (𝓝 0) := by
  constructor
  · intro ht
    apply tendsto_order.mpr
    refine ⟨fun b hb => Eventually.of_forall fun j =>
      hb.trans_le ((weighted_le_prefix hw a (N j)).1.trans (weighted_le_prefix hw a (N j)).2), ?_⟩
    intro b hb
    let δ := min (1 / 4 : ℝ) (b / 8)
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ' : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    obtain ⟨c, hc, hbound⟩ := prefix_le_weighted hw a hδ hδ'
    have hinv : Tendsto (fun j => (2 : ℝ) / (N j : ℕ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp hN)).const_mul (2 : ℝ))
    have hl : Tendsto (fun j => weightedScore a W (N j) / c + 2 * δ + 2 / (N j : ℕ))
        atTop (𝓝 (2 * δ)) := by simpa using ((ht.div_const c).add_const (2 * δ)).add hinv
    have hlt : 2 * δ < b := by linarith [min_le_right (1 / 4 : ℝ) (b / 8)]
    filter_upwards [(tendsto_order.mp hl).2 b hlt] with j hj
    exact (hbound (N j)).trans_lt hj
  · intro ht
    exact squeeze_zero (fun j => (weighted_le_prefix hw a (N j)).1)
      (fun j => (weighted_le_prefix hw a (N j)).2) ht

open private positiveEmbedding map_positive_Icc from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CollapseExpansion

private theorem test_eq_weighted {f : Positive → ℂ} (h₁ : f 1 = 1)
    (hf : IsMultiplicative f) {W : ℝ → ℝ} (hw : IsCollapseWeight W) (N : Positive) :
    CollapseTransformSpec.collapseTest f W N = (weightedScore (ShiftSpec.extend f) W N : ℂ) := by
  let S := (Finset.Icc 1 N).filter (fun n => f n ≠ 0)
  let w (n : Positive) := W ((n : ℕ) / ((N : ℕ) : ℝ))
  let x (n : Positive) := Real.log ‖f n‖
  have hfN (s : ℝ) : CollapseTransformSpec.collapseTransform f W N s =
      (((N : ℕ) : ℂ)⁻¹) * ∑ n ∈ S, (w n : ℂ) * Complex.exp ((s : ℂ) * (x n : ℂ) * Complex.I) := by
    rw [ComplexShiftLimits.weightedSumIdentity f h₁ hf W hw]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    simp [livePhase, w, x, (Finset.mem_filter.mp hn).2]
  have him (s : ℝ) : (CollapseTransformSpec.collapseTransform f W N s).im =
      (((N : ℕ) : ℝ)⁻¹) * ∑ n ∈ S, w n * Real.sin (s * x n) := by
    rw [hfN]
    simp [Complex.mul_im, Complex.exp_im, Complex.inv_im, Complex.inv_re, Complex.normSq_apply]
  have hint : (∫ s : ℝ in Set.Ioi 0, Real.exp (-s) * (CollapseTransformSpec.collapseTransform f W N s).im / s) =
      (((N : ℕ) : ℝ)⁻¹) * ∑ n ∈ S, w n * Real.arctan (x n) := by
    simp_rw [him]
    have he (s : ℝ) : Real.exp (-s) * ((((N : ℕ) : ℝ)⁻¹) *
        ∑ n ∈ S, w n * Real.sin (s * x n)) / s =
        (((N : ℕ) : ℝ)⁻¹) *
          ∑ n ∈ S, w n * (Real.exp (-s) * Real.sin (s * x n) / s) := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      ring
    simp_rw [he]
    rw [integral_const_mul, integral_finsetSum S (fun n _ => (arctanIntegral (x n)).1.const_mul _)]
    simp_rw [integral_const_mul, (arctanIntegral _).2]
  have hs (n : Positive) : ShiftSpec.extend f (n : ℕ) = f n := by
    rw [ShiftSpec.extend, dite_eq_left (show 0 < ((n : ℕ) : ℤ) by exact_mod_cast n.pos)]
    rfl
  rw [CollapseTransformSpec.collapseTest, hint, hfN 0, weightedScore, ← map_positive_Icc N, Finset.sum_map]
  have he : (∑ n ∈ Finset.Icc 1 N, W ((positiveEmbedding n : ℕ) / ((N : ℕ) : ℝ)) *
      score (ShiftSpec.extend f (positiveEmbedding n : ℕ))) =
      ∑ n ∈ S, w n * (1 / 2 + Real.arctan (x n) / Real.pi) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    change w n * score (ShiftSpec.extend f (n : ℕ)) = _
    rw [hs]
    by_cases hn : f n = 0 <;> simp [hn, score, radiusScore, x]
  rw [he]
  simp only [Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one, mul_add, Finset.sum_add_distrib, div_eq_mul_inv]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  ring

/-- For a multiplicative function, the normalization is exactly the exclusion
of the identically zero case. -/
theorem value_one_iff_ne_zero {f : Positive → ℂ} (hf : IsMultiplicative f) :
    f 1 = 1 ↔ f ≠ 0 := by
  constructor
  · intro h hzero
    simp [hzero] at h
  · intro h
    obtain ⟨n, hn⟩ : ∃ n, f n ≠ 0 := by
      by_contra! hall
      exact h (funext hall)
    apply mul_right_cancel₀ hn
    simpa using (hf 1 n (Nat.coprime_one_left _)).symm

theorem multiplicativeCollapse : CollapseSpec.multiplicativeCollapse := by
  intro f h₁ hf W hw N hN
  simp_rw [test_eq_weighted h₁ hf hw]
  change IsShiftLimitAlong (fun _ => ShiftSpec.extend f) N zeroLaw ↔ _
  rw [limit_iff_prefixScore _ _ hN, ← weighted_tendsto_iff hw _ _ hN]
  constructor
  · intro h
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h
  · intro h
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp h

theorem completelyMultiplicativeCollapse : CollapseSpec.completelyMultiplicativeCollapse := by
  intro f h₁ hf W hw N hN
  have he (N : Positive) (s : ℝ) :
      geometricTransform f W N s = CollapseTransformSpec.collapseTransform f W N s := by
    simp_rw [geometricTransform, CollapseSpec.geometricTransform, CollapseTransformSpec.collapseTransform,
      ComplexShiftLimits.geometricEulerProduct f h₁ hf]
  simp_rw [he]
  exact multiplicativeCollapse f h₁ (fun m n _ => hf m n) W hw N hN

private theorem full_limit_of_score {f : Positive → ℂ}
    (hf : Tendsto (fun n : ℕ => score (extend f (n + 1 : ℕ))) atTop (𝓝 0)) :
    IsFullShiftLimit (extend f) zeroLaw := by
  unfold IsFullShiftLimit
  apply tendsto_iff_seq_tendsto.mpr
  intro N hN
  have hNat : Tendsto (fun j => (N j : ℕ)) atTop atTop :=
    tendsto_PNat_val_atTop_atTop.comp hN
  have hm := hf.cesaro.comp hNat
  have hp : Tendsto (fun j => prefixScore (extend f) (N j) 0) atTop (𝓝 0) := by
    refine hm.congr fun j => ?_
    rw [prefixScore, integral_uniformPrefix_eq_sum]
    simp [div_eq_inv_mul]
  exact ((limit_iff_prefixScore _ _ hNat).2 hp).2

theorem identicallyZeroCollapse : CollapseSpec.identicallyZeroCollapse := by
  apply full_limit_of_score
  apply tendsto_const_nhds.congr
  intro n
  simp [ShiftSpec.extend, score_zero]

private theorem radial_not_summable {f : Positive → ℂ}
    (hf : ∀ n : Positive, f n ≠ 0)
    (hlog : ∀ n : Positive, Real.log ‖f n‖ ^ 2 = Real.log (n : ℕ) ^ 2) :
    ¬ radialSummable f := by
  intro H
  let embed (p : Nat.Primes) : {p : Positive // Nat.Prime (p : ℕ) ∧ f p ≠ 0} :=
    ⟨⟨p.val, p.prop.pos⟩, p.prop, hf _⟩
  have hinj : Function.Injective embed := fun p q h =>
    Subtype.ext (congrArg (fun n : {p : Positive // Nat.Prime (p : ℕ) ∧ f p ≠ 0} =>
      (n.val : ℕ)) h)
  let c : ℝ := min 1 (Real.log 2 ^ 2)
  have hc : 0 < c := lt_min zero_lt_one (pow_pos (Real.log_pos (by norm_num)) _)
  have hs := (H.comp_injective hinj).mul_left c⁻¹
  apply Nat.Primes.not_summable_one_div
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hs
  change 1 / (p : ℝ) ≤ c⁻¹ * (min 1 (Real.log ‖f (embed p).1‖ ^ 2) / (p : ℝ))
  rw [hlog, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]
  apply min_le_min le_rfl
  have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  exact pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) (Real.log_le_log (by norm_num) hp) _

theorem reciprocalExample : CollapseSpec.reciprocalExample := by
  refine ⟨fun m n => ?_, radial_not_summable (fun n => by simp [n.ne_zero]) ?_, ?_⟩
  · change ((↑((m : ℕ) * (n : ℕ)) : ℂ))⁻¹ = _
    rw [Nat.cast_mul, mul_inv]
  · intro n
    simp [norm_inv, Real.log_inv]
  · apply full_limit_of_score
    have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℂ))⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_inv, Complex.norm_natCast]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id))
    have ht := (continuous_score.continuousAt (x := (0 : ℂ))).tendsto.comp hinv
    rw [score_zero] at ht
    refine ht.congr fun n => ?_
    simp [Function.comp_apply, ShiftSpec.extend]

theorem naturalExample : CollapseSpec.naturalExample :=
  ⟨ShiftLaws.natCastCompletelyMultiplicative,
    radial_not_summable (fun n => by simp [n.ne_zero]) (fun n => by simp),
    ShiftLaws.natCastNoShiftLimit⟩

end
end ComplexShiftLimits.Collapse
