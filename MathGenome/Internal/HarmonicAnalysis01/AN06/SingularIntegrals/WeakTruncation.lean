import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.WeakLorentz
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.Cotlar
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.StandardWeakBound
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.TruncationRealization
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.WeakTruncation
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! The weak (1,1) bound for the maximal radial truncation of a standard kernel. -/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal NNReal Topology

namespace AN06.SingularIntegrals

open AN06.Fourier (Euclidean)
open AN06.Geometry (cubeMaximal)
open AN06.Interpolation (weakSize)
open AN06.Maximal (extendedWeakSize extendedWeakSize_enorm)

noncomputable section

/-- The change of distribution level `s ↦ s ^ δ` also applies to extended values. -/
private theorem extendedWeakSize_rpow {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ) :
    extendedWeakSize μ (1 / δ) (fun x => g x ^ δ) = (extendedWeakSize μ 1 g) ^ δ := by
  let term (s : ℝ) := ENNReal.ofReal s * μ {x | ENNReal.ofReal s < g x}
  have hsup : (extendedWeakSize μ 1 g) ^ δ =
      ⨆ (s : ℝ) (_ : 0 < s), term s ^ δ := by
    change ENNReal.orderIsoRpow δ hδ
      (⨆ (s : ℝ) (_ : 0 < s), ENNReal.ofReal s * μ {x | ENNReal.ofReal s < g x} ^ (1 / (1 : ℝ))) = _
    rw [map_iSup₂]
    simp [term]
  have hlevel (s : ℝ) (hs : 0 < s) :
      ENNReal.ofReal (s ^ δ) * μ {x | ENNReal.ofReal (s ^ δ) < g x ^ δ} ^ (1 / (1 / δ)) =
        term s ^ δ := by
    have hsets : {x | ENNReal.ofReal (s ^ δ) < g x ^ δ} =
        {x | ENNReal.ofReal s < g x} := by
      ext x
      simp only [mem_ofPred_eq, ← ENNReal.ofReal_rpow_of_pos hs, ENNReal.rpow_lt_rpow_iff hδ]
    rw [hsets, one_div_one_div, ← ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.mul_rpow_of_nonneg _ _ hδ.le]
  rw [hsup]
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun ht => ?_
    let s := t ^ (1 / δ)
    have hs : 0 < s := Real.rpow_pos_of_pos ht _
    have hst : s ^ δ = t := by
      dsimp [s]
      rw [← Real.rpow_mul ht.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
    exact (hst ▸ hlevel s hs).le.trans (le_iSup₂_of_le s hs le_rfl)
  · refine iSup_le fun s => iSup_le fun hs => ?_
    exact (hlevel s hs).ge.trans
      (le_iSup₂_of_le (s ^ δ) (Real.rpow_pos_of_pos hs _) le_rfl)

theorem weakSize_norm_rpow : Specs.AN06.SingularIntegrals.weakSizeNormRpowType := by
  intro X _ μ g δ hδ _
  change weakSize μ (1 / δ) (fun x => (↑(‖g x‖ ^ δ) : ℂ)) = (weakSize μ 1 g) ^ δ
  rw [← extendedWeakSize_enorm, ← extendedWeakSize_enorm μ 1 g, ← extendedWeakSize_rpow μ _ hδ]
  congr 1
  funext x
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hδ.le, ofReal_norm]

private theorem extendedWeakSize_one_le_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ≥0∞) (B : ℝ≥0∞) :
    extendedWeakSize μ 1 g ≤ B ↔
      ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < g x} ≤ B / ENNReal.ofReal t := by
  change (⨆ (t : ℝ) (_ : 0 < t),
    ENNReal.ofReal t * μ {x | ENNReal.ofReal t < g x} ^ (1 / (1 : ℝ))) ≤ B ↔ _
  simp only [div_one, ENNReal.rpow_one, iSup_le_iff]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]

private theorem extendedWeakSize_one_add_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g h : X → ℝ≥0∞) :
    extendedWeakSize μ 1 (fun x => g x + h x) ≤
      2 * (extendedWeakSize μ 1 g + extendedWeakSize μ 1 h) := by
  refine iSup_le fun t => iSup_le fun ht => ?_
  let s := t / 2
  have hs : 0 < s := half_pos ht
  have ht' : ENNReal.ofReal t = 2 * ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    dsimp [s]
    ring
  have hsub : {x | ENNReal.ofReal t < g x + h x} ⊆
      {x | ENNReal.ofReal s < g x} ∪ {x | ENNReal.ofReal s < h x} := by
    intro x hx
    by_contra hn
    have hg : g x ≤ ENNReal.ofReal s := le_of_not_gt (fun hg => hn (Or.inl hg))
    have hh : h x ≤ ENNReal.ofReal s := le_of_not_gt (fun hh => hn (Or.inr hh))
    change ENNReal.ofReal t < g x + h x at hx
    exact (not_lt_of_ge (by rw [ht', two_mul]; exact add_le_add hg hh)) hx
  have hterm (u : X → ℝ≥0∞) :
      ENNReal.ofReal s * μ {x | ENNReal.ofReal s < u x} ≤ extendedWeakSize μ 1 u := by
    exact le_iSup₂_of_le s hs (by simp)
  change ENNReal.ofReal t * μ {x | ENNReal.ofReal t < g x + h x} ^ (1 / (1 : ℝ)) ≤ _
  rw [div_one, ENNReal.rpow_one]
  nth_rw 1 [ht']
  rw [mul_assoc]
  apply mul_le_mul' le_rfl
  calc
    _ ≤ ENNReal.ofReal s * (μ {x | ENNReal.ofReal s < g x} + μ {x | ENNReal.ofReal s < h x}) :=
      mul_le_mul' le_rfl ((measure_mono hsub).trans (measure_union_le _ _))
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hterm g) (hterm h)

private theorem weakSize_operator_le {d : ℕ} {T : Operator d} {C : ℝ≥0}
    (hC : P102.U2.CZWeak.CoreBound T C) (f : Euclidean d → ℂ)
    (hf₁ : MemLp f 1 volume) (hf₂ : MemLp f 2 volume) :
    weakSize volume 1 (T (hf₂.toLp f) : Euclidean d → ℂ) ≤
      (C : ℝ≥0∞) * eLpNorm f 1 volume := by
  rw [← extendedWeakSize_enorm]
  apply (extendedWeakSize_one_le_iff _ _ _).2
  intro t ht
  simp only [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
  have h := hC f hf₁ hf₂ t ht
  rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_coe_nnreal] at h
  simpa only [div_eq_mul_inv, mul_right_comm] using h

private theorem extendedWeakSize_centeredBallMaximal_le {d : ℕ} (hd : 0 < d)
    (f : Euclidean d → ℂ) (hf : MemLp f 1 volume) :
    extendedWeakSize volume 1 (AN06.Maximal.centeredBallMaximal f) ≤
      (5 : ℝ≥0∞) ^ d * eLpNorm f 1 volume := by
  apply (extendedWeakSize_one_le_iff _ _ _).2
  intro t ht
  have hi := memLp_one_iff_integrable.mp hf
  simpa only [ofReal_integral_norm_eq_lintegral_enorm hi,
    eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable] using
    AN06.Maximal.centeredBallMaximal_weak_one d hd f hi t ht

private theorem extendedWeakSize_square {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (g : X → ℝ≥0∞) :
    extendedWeakSize μ 1 (fun x => g x ^ 2) = (extendedWeakSize μ 2 g) ^ 2 := by
  have hδ : 0 < (1 / 2 : ℝ) := by norm_num
  have hsquare (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one]
  apply (ENNReal.orderIsoRpow _ hδ).injective
  change (extendedWeakSize μ 1 (fun x => g x ^ 2)) ^ (1 / 2 : ℝ) =
    ((extendedWeakSize μ 2 g) ^ 2) ^ (1 / 2 : ℝ)
  rw [hsquare, ← extendedWeakSize_rpow μ _ hδ]
  simp only [hsquare, one_div_one_div]

private theorem maximalTruncation_test_weakSize_le {d : ℕ} (hd : 0 < d)
    {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0} (hK : StandardKernel T K α A) :
    ∃ C : ℝ≥0, ∀ (f : Euclidean d → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      extendedWeakSize volume 1 (maximalTruncation K f) ≤ (C : ℝ≥0∞) * eLpNorm f 1 volume := by
  obtain ⟨W, hW⟩ := standard_weak_extension
  have hCore := (hW d hd T K α A hK.alpha_pos hK.alpha_le_one hK.measurable
    hK.offSupport hK.size hK.secondRegularity).1
  let C₀ := W d α A ‖T‖₊
  -- A single Cotlar exponent suffices for the endpoint bound.
  have hδ : 0 < (1 / 2 : ℝ) := by norm_num
  have hq : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  obtain ⟨D, hDpos, hD⟩ := cotlar_inequality d hd T K α A hK _ hδ (by norm_num)
  obtain ⟨L, hL⟩ := AN06.Maximal.cubeMaximal_weak_lorentz d hd 2 (by norm_num)
  obtain ⟨_, B, _, _, hBpos, hBfin, hcomp⟩ := AN06.Maximal.centeredBall_cube_maximal_comparison hd
  refine ⟨D * 2 * (L ^ 2 * C₀ + B.toNNReal * 5 ^ d), ?_⟩
  intro f hf hcf
  let hf₁ : MemLp f 1 volume := hf.continuous.memLp_of_hasCompactSupport hcf
  let hf₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hcf
  let Tf := T (hf₂.toLp f)
  let g (x : Euclidean d) : ℂ := (↑(‖Tf x‖ ^ (1 / 2 : ℝ)) : ℂ)
  have hTf : weakSize volume 1 Tf ≤ (C₀ : ℝ≥0∞) * eLpNorm f 1 volume :=
    weakSize_operator_le hCore f hf₁ hf₂
  have hg : weakSize volume 2 g = (weakSize volume 1 Tf) ^ (1 / 2 : ℝ) := by
    have heq := weakSize_norm_rpow (X := Euclidean d) volume Tf _ hδ (by norm_num)
    simpa only [hq] using heq
  have hgmeas : AEStronglyMeasurable g volume := by
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable Tf).norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hgfin : weakSize volume 2 g < ⊤ := by
    rw [hg]
    exact (ENNReal.rpow_lt_top_of_nonneg hδ.le
      (hTf.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₁.eLpNorm_lt_top)).ne)
  have hpower : extendedWeakSize volume 1 (fun x => cubeMaximal g x ^ 2) ≤
      (L : ℝ≥0∞) ^ 2 * (C₀ : ℝ≥0∞) * eLpNorm f 1 volume := by
    have hLorentz := (hL g hgmeas hgfin).1
    change extendedWeakSize volume 2 (cubeMaximal g) ≤
      (L : ℝ≥0∞) * weakSize volume 2 g at hLorentz
    rw [extendedWeakSize_square]
    calc
      _ ≤ ((L : ℝ≥0∞) * weakSize volume 2 g) ^ (2 : ℕ) := pow_le_pow_left' hLorentz 2
      _ = (L : ℝ≥0∞) ^ 2 * weakSize volume 1 Tf := by
        rw [mul_pow, hg, ← ENNReal.rpow_two (weakSize volume 1 Tf ^ (1 / 2 : ℝ)),
          ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl hTf
  have hMf : extendedWeakSize volume 1 (cubeMaximal f) ≤
      B * (5 : ℝ≥0∞) ^ d * eLpNorm f 1 volume := by
    rw [mul_assoc]
    exact (AN06.Maximal.extendedWeakSize_le_mul_of_le_mul volume zero_lt_one
      hBpos hBfin (fun x => (hcomp f x).2)).trans
        (mul_le_mul' le_rfl (extendedWeakSize_centeredBallMaximal_le hd f hf₁))
  have hpoint (x : Euclidean d) :
      maximalTruncation K f x ≤ (D : ℝ≥0∞) * (cubeMaximal g x ^ 2 + cubeMaximal f x) := by
    have hx := hD f hf hcf x
    change maximalTruncation K f x ≤
      (D : ℝ≥0∞) * (cubeMaximal g x ^ (1 / (1 / 2 : ℝ)) + cubeMaximal f x) at hx
    rwa [hq, ENNReal.rpow_two] at hx
  calc
    _ ≤ (D : ℝ≥0∞) * extendedWeakSize volume 1
        (fun x => cubeMaximal g x ^ 2 + cubeMaximal f x) :=
      AN06.Maximal.extendedWeakSize_le_mul_of_le_mul volume zero_lt_one
        (ENNReal.coe_pos.mpr hDpos) ENNReal.coe_lt_top hpoint
    _ ≤ (D : ℝ≥0∞) * (2 * (extendedWeakSize volume 1 (fun x => cubeMaximal g x ^ 2) +
        extendedWeakSize volume 1 (cubeMaximal f))) :=
      mul_le_mul' le_rfl (extendedWeakSize_one_add_le _ _ _)
    _ ≤ (D : ℝ≥0∞) * (2 * ((L : ℝ≥0∞) ^ 2 * (C₀ : ℝ≥0∞) * eLpNorm f 1 volume +
        B * (5 : ℝ≥0∞) ^ d * eLpNorm f 1 volume)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add hpower hMf))
    _ = _ := by
      simp only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_ofNat,
        ENNReal.coe_toNNReal hBfin.ne, add_mul, mul_assoc]

/-- Strict superlevel measures satisfy Fatou's inequality under pointwise lower limits. -/
private theorem measure_lt_le_liminf {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {u : ℕ → X → ℝ≥0∞} {f : X → ℝ≥0∞} (hu : ∀ n, Measurable (u n))
    (hf : Measurable f) (hlim : ∀ x, f x ≤ liminf (fun n => u n x) atTop) (a : ℝ≥0∞) :
    μ {x | a < f x} ≤ liminf (fun n => μ {x | a < u n x}) atTop := by
  let s := {x | a < f x}
  let sₙ (n : ℕ) := {x | a < u n x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hf
  have hsₙ (n : ℕ) : MeasurableSet (sₙ n) := measurableSet_lt measurable_const (hu n)
  have hpoint (x : X) :
      s.indicator (1 : X → ℝ≥0∞) x ≤ liminf (fun n => (sₙ n).indicator 1 x) atTop := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, Pi.one_apply]
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_lt_of_lt_liminf ((show a < f x from hx).trans_le (hlim x))]
        with n hn
      rw [indicator_of_mem (show x ∈ sₙ n from hn), Pi.one_apply]
    · rw [indicator_of_notMem hx]
      exact bot_le
  change μ s ≤ liminf (fun n => μ (sₙ n)) atTop
  simp only [← lintegral_indicator_one hs, ← lintegral_indicator_one (hsₙ _)]
  exact (lintegral_mono hpoint).trans
    (lintegral_liminf_le (fun n => measurable_const.indicator (hsₙ n)))

theorem maximalTruncation_weak_one :
    Specs.AN06.SingularIntegrals.maximalTruncationWeakOneType := by
  intro d hd T K α A hK
  obtain ⟨C, hC⟩ := maximalTruncation_test_weakSize_le hd hK
  refine ⟨C, fun f hf => ?_⟩
  have hm := maximalTruncation_measurable hd hK.measurable hK.size le_rfl ENNReal.one_lt_top hf
  refine ⟨hm, fun ε hε => ?_, fun t ht => ?_⟩
  · exact radialTruncation_integrable hd hK.measurable hK.size le_rfl ENNReal.one_lt_top hf hε
  · let : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    have hdense := Lp.dense_hasCompactSupport_contDiff (E := Euclidean d) (F := ℂ)
      (μ := volume) (p := 1) ENNReal.one_ne_top
    obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp (hdense (hf.toLp f))
    choose u hu_eq hu_comp hu_diff using hv
    have hu (n : ℕ) : MemLp (u n) 1 volume :=
      (hu_diff n).continuous.memLp_of_hasCompactSupport (hu_comp n)
    have hu_toLp (n : ℕ) : (hu n).toLp (u n) = v n :=
      Lp.ext ((hu n).coeFn_toLp.trans (hu_eq n).symm)
    have hulim : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hf.toLp f)) := by
      simpa only [hu_toLp] using hvlim
    have hliminf := maximalTruncation_le_liminf hd hK.measurable hK.size le_rfl
      ENNReal.one_lt_top u hu hf hulim
    have hum (n : ℕ) := maximalTruncation_measurable hd hK.measurable hK.size le_rfl
      ENNReal.one_lt_top (hu n)
    have hlevel (n : ℕ) : volume {x | ENNReal.ofReal t < maximalTruncation K (u n) x} ≤
        (C : ℝ≥0∞) * eLpNorm (u n) 1 volume / ENNReal.ofReal t :=
      (extendedWeakSize_one_le_iff _ _ _).1 (hC (u n) (hu_diff n) (hu_comp n)) t ht
    have hnorm : Tendsto (fun n => eLpNorm (u n) 1 volume) atTop (𝓝 (eLpNorm f 1 volume)) := by
      have hval (g : Euclidean d → ℂ) (hg : MemLp g 1 volume) :
          ‖hg.toLp g‖ₑ = eLpNorm g 1 volume :=
        (Lp.enorm_def _).trans (eLpNorm_congr_ae hg.coeFn_toLp)
      simpa only [hval] using hulim.enorm
    have hbound : Tendsto (fun n => (C : ℝ≥0∞) * eLpNorm (u n) 1 volume / ENNReal.ofReal t)
        atTop (𝓝 ((C : ℝ≥0∞) * eLpNorm f 1 volume / ENNReal.ofReal t)) :=
      ENNReal.Tendsto.div_const
      (ENNReal.Tendsto.const_mul hnorm (Or.inr ENNReal.coe_ne_top))
      (Or.inr (ENNReal.ofReal_pos.mpr ht).ne')
    exact (measure_lt_le_liminf volume hum hm hliminf (ENNReal.ofReal t)).trans
      ((liminf_le_liminf (Eventually.of_forall hlevel)).trans_eq hbound.liminf_eq)

end

end AN06.SingularIntegrals
