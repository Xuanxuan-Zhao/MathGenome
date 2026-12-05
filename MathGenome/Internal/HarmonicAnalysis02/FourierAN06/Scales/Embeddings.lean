import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.Embeddings
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicNorms
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-! Mixed-norm bounds for the inhomogeneous and homogeneous dyadic scales. -/

open MeasureTheory
open scoped ENNReal

namespace FourierAN06.Scales

open Specs.AN06.Fourier

/-- Integral Minkowski for nonnegative functions on a product of σ-finite spaces. -/
private theorem lintegral_minkowski {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {r : ℝ} (hr : 1 ≤ r) {w : X × Y → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ x, (∫⁻ y, w (x, y) ∂ν) ^ r ∂μ) ^ (1 / r) ≤
      ∫⁻ y, (∫⁻ x, w (x, y) ^ r ∂μ) ^ (1 / r) ∂ν := by
  classical
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let u (x : X) := ∫⁻ y, w (x, y) ∂ν
  let C := ∫⁻ y, (∫⁻ x, w (x, y) ^ r ∂μ) ^ (1 / r) ∂ν
  have hu : Measurable u := hw.lintegral_prod_right'
  have root_pos : 0 < 1 / r := one_div_pos.mpr hr₀
  let θ : ℝ := 1 - 1 / r
  have hθ : 0 ≤ θ := sub_nonneg.mpr (div_le_one_of_le₀ hr hr₀.le)
  have hsum : 1 / r + θ = 1 := by dsimp [θ]; ring
  have hrθ : r * θ = r - 1 := by dsimp [θ]; rw [mul_sub, mul_one, mul_one_div_cancel hr₀.ne']
  -- A lower approximation with finite power integral can be used as the Hölder test.
  have bound (t : X → ℝ≥0∞) (ht : Measurable t) (htu : t ≤ u)
      (ht_top : (∫⁻ x, t x ^ r ∂μ) ≠ ∞) :
      (∫⁻ x, t x ^ r ∂μ) ^ (1 / r) ≤ C := by
    let B := ∫⁻ x, t x ^ r ∂μ
    change B ^ (1 / r) ≤ C
    by_cases hB : B = 0
    · rw [hB, ENNReal.zero_rpow_of_pos root_pos]
      exact bot_le
    have hB_top : B ≠ ∞ := ht_top
    have hpow : B ^ θ ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hB, hB_top]
    apply (ENNReal.mul_le_mul_iff_left hpow (ENNReal.rpow_ne_top_of_nonneg hθ ht_top)).mp
    rw [← ENNReal.rpow_add_of_nonneg _ _ root_pos.le hθ, hsum, ENNReal.rpow_one]
    calc
      B ≤ ∫⁻ x, u x * t x ^ (r - 1) ∂μ := by
        apply lintegral_mono
        intro x
        calc
          t x ^ r = t x * t x ^ (r - 1) := by
            nth_rw 2 [← ENNReal.rpow_one (t x)]
            rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hr),
              add_sub_cancel]
          _ ≤ _ := mul_le_mul' (htu x) le_rfl
      _ = ∫⁻ x, ∫⁻ y, w (x, y) * t x ^ (r - 1) ∂ν ∂μ := by
        congr 1
        funext x
        exact (lintegral_mul_const _ (hw.comp measurable_prodMk_left)).symm
      _ = ∫⁻ y, ∫⁻ x, w (x, y) * t x ^ (r - 1) ∂μ ∂ν :=
        lintegral_lintegral_swap (hw.mul ((ht.comp measurable_fst).pow_const _)).aemeasurable
      _ ≤ ∫⁻ y, (∫⁻ x, w (x, y) ^ r ∂μ) ^ (1 / r) * B ^ θ ∂ν := by
        apply lintegral_mono
        intro y
        have hsec : Measurable (fun x => w (x, y)) := hw.comp measurable_prodMk_right
        simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hr₀.ne', hrθ, ENNReal.rpow_one, B]
          using ENNReal.lintegral_mul_norm_pow_le (μ := μ) (hsec.pow_const r).aemeasurable
            (ht.pow_const r).aemeasurable root_pos.le hθ hsum
      _ = C * B ^ θ := lintegral_mul_const _
        ((hw.pow_const r).lintegral_prod_left'.pow_const _)
  -- Exhaust the space by finite-measure sets and truncate the values on each set.
  let t (n : ℕ) := (spanningSets μ n).indicator (fun x => min (u x) n)
  have ht (n : ℕ) : Measurable (t n) :=
    (hu.min measurable_const).indicator (measurableSet_spanningSets μ n)
  have htmono : Monotone t := by
    intro i j hij x
    by_cases hx : x ∈ spanningSets μ i
    · simp only [t, Set.indicator_of_mem hx, Set.indicator_of_mem (monotone_spanningSets μ hij hx)]
      exact min_le_min_left _ (Nat.cast_le.mpr hij)
    · simp [t, hx]
  have hsup (x : X) : (⨆ n, t n x) = u x := by
    apply le_antisymm
    · exact iSup_le fun n => Set.indicator_le_self' (fun _ _ => bot_le) x |>.trans (min_le_left _ _)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ n, spanningSets μ n by
        rw [iUnion_spanningSets]; trivial)
      calc
        u x = ⨆ n : ℕ, min (u x) (n : ℝ≥0∞) := by
          rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
        _ ≤ _ := iSup_le fun n => le_iSup_of_le (max i n) (by
          rw [show t (max i n) x = min (u x) (max i n : ℕ) by
            exact Set.indicator_of_mem (monotone_spanningSets μ (le_max_left _ _) hi) _]
          exact min_le_min_left _ (Nat.cast_le.mpr (le_max_right _ _)))
  have hfinite (n : ℕ) : (∫⁻ x, t n x ^ r ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := (n : ℝ≥0∞) ^ r * μ (spanningSets μ n))
      (ENNReal.mul_ne_top (by finiteness) (measure_spanningSets_lt_top μ n).ne)
    rw [← lintegral_indicator_const (measurableSet_spanningSets μ n)]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ spanningSets μ n
    · simp only [t, Set.indicator_of_mem hx]
      exact ENNReal.rpow_le_rpow (min_le_right _ _) hr₀.le
    · simp [t, hx, ENNReal.zero_rpow_of_pos hr₀]
  change (∫⁻ x, u x ^ r ∂μ) ^ (1 / r) ≤ C
  have hpow_sup (x : X) : u x ^ r = ⨆ n, t n x ^ r := by
    rw [← hsup x]
    exact (ENNReal.orderIsoRpow r hr₀).map_iSup _
  simp_rw [hpow_sup]
  rw [lintegral_iSup (fun n => (ht n).pow_const r)
    (fun i j hij x => ENNReal.rpow_le_rpow (htmono hij x) hr₀.le)]
  exact ((ENNReal.orderIsoRpow (1 / r) root_pos).map_iSup _).trans_le
    (iSup_le fun n => bound (t n) (ht n) (fun x => by rw [← hsup x]; exact le_iSup (t · x) n)
      (hfinite n))

private theorem measurable_section_eLpNorm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] {w : X × Y → ℝ≥0∞} (hw : Measurable w)
    {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha_top : a ≠ ∞) :
    Measurable (fun x => eLpNorm (fun y => w (x, y)) a ν) := by
  have hsec (x : X) : AEStronglyMeasurable (fun y => w (x, y)) ν :=
    (hw.comp measurable_prodMk_left).aestronglyMeasurable
  simp_rw [fun x => eLpNorm_eq_lintegral_rpow_enorm_toReal ha₀ ha_top (hsec x), enorm_eq_self]
  exact (hw.pow_const a.toReal).lintegral_prod_right'.pow_const _

/-- Interchange the two finite-exponent norms by Minkowski's integral inequality. -/
private theorem mixedNorm_swap_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {w : X × Y → ℝ≥0∞} (hw : Measurable w) {a b : ℝ≥0∞}
    (ha : 0 < a) (hab : a ≤ b) (hb_top : b ≠ ∞) :
    eLpNorm (fun x => eLpNorm (fun y => w (x, y)) a ν) b μ ≤
      eLpNorm (fun y => eLpNorm (fun x => w (x, y)) b μ) a ν := by
  have ha_top : a ≠ ∞ := ne_top_of_le_ne_top hb_top hab
  have hb : 0 < b := ha.trans_le hab
  have haR := ENNReal.toReal_pos ha.ne' ha_top
  have hbR := ENNReal.toReal_pos hb.ne' hb_top
  have hratio : 1 ≤ b.toReal / a.toReal :=
    (le_div_iff₀ haR).2 (by simpa using ENNReal.toReal_mono hb_top hab)
  have hleft : (1 / a.toReal) * b.toReal = b.toReal / a.toReal := by ring
  have hright : (1 / b.toReal) * a.toReal = 1 / (b.toReal / a.toReal) := by
    field_simp
  have hroot : (1 / (b.toReal / a.toReal)) * (1 / a.toReal) = 1 / b.toReal := by
    rw [← hright, mul_assoc, mul_one_div_cancel haR.ne', mul_one]
  have hswap : Measurable (fun y => eLpNorm (fun x => w (x, y)) b μ) :=
    measurable_section_eLpNorm μ (hw.comp measurable_swap) hb.ne' hb_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hb.ne' hb_top
      (measurable_section_eLpNorm ν hw ha.ne' ha_top).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal ha.ne' ha_top hswap.aestronglyMeasurable]
  have hν (x : X) : AEStronglyMeasurable (fun y => w (x, y)) ν :=
    (hw.comp measurable_prodMk_left).aestronglyMeasurable
  have hμ (y : Y) : AEStronglyMeasurable (fun x => w (x, y)) μ :=
    (hw.comp measurable_prodMk_right).aestronglyMeasurable
  simp_rw [enorm_eq_self, fun x => eLpNorm_eq_lintegral_rpow_enorm_toReal ha.ne' ha_top (hν x),
    fun y => eLpNorm_eq_lintegral_rpow_enorm_toReal hb.ne' hb_top (hμ y), enorm_eq_self,
    ← ENNReal.rpow_mul]
  rw [hleft, hright, ← hroot]
  have hexp : a.toReal * (b.toReal / a.toReal) = b.toReal := by field_simp
  simpa only [← ENNReal.rpow_mul, hexp] using ENNReal.rpow_le_rpow
    (lintegral_minkowski μ ν hratio (hw.pow_const a.toReal))
    (show 0 ≤ 1 / a.toReal from by positivity)

variable {X : Type*} {ι : Type} [MeasurableSpace X] [MeasurableSpace ι]
variable [Countable ι] [MeasurableSingletonClass ι]

private theorem measurable_count_eLpNorm (w : X × ι → ℝ≥0∞) (hw : Measurable w)
    {a : ℝ≥0∞} (ha : 0 < a) :
    Measurable (fun x => eLpNorm (fun j => w (x, j)) a Measure.count) := by
  obtain rfl | ha_top := eq_or_ne a ∞
  · simp_rw [fun x => sequenceNorm_top (fun j => w (x, j))]
    exact Measurable.iSup fun j => hw.comp measurable_prodMk_right
  · exact measurable_section_eLpNorm Measure.count hw ha.ne' ha_top

/-- The extended sequence norm decreases with its exponent, including the supremum. -/
private theorem count_eLpNorm_antitone (v : ι → ℝ≥0∞) {a b : ℝ≥0∞}
    (ha : 0 < a) (ha_top : a ≠ ∞) (hab : a ≤ b) :
    eLpNorm v b Measure.count ≤ eLpNorm v a Measure.count := by
  have coord (j : ι) : v j ≤ eLpNorm v a Measure.count :=
    enorm_le_eLpNorm_count v j ha.ne'
  obtain rfl | hb_top := eq_or_ne b ∞
  · rw [sequenceNorm_top]
    exact iSup_le coord
  have hb : 0 < b := ha.trans_le hab
  have haR := ENNReal.toReal_pos ha.ne' ha_top
  have hbR := ENNReal.toReal_pos hb.ne' hb_top
  have hd : 0 ≤ b.toReal - a.toReal := sub_nonneg.mpr (ENNReal.toReal_mono hb_top hab)
  have hv : Measurable v := Measurable.of_discrete
  let N := eLpNorm v a Measure.count
  have hN : (∫⁻ j, v j ^ a.toReal ∂Measure.count) = N ^ a.toReal := by
    simp [N, eLpNorm_eq_lintegral_rpow_enorm_toReal ha.ne' ha_top hv.aestronglyMeasurable,
      one_div, ENNReal.rpow_inv_rpow haR.ne']
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hb.ne' hb_top hv.aestronglyMeasurable,
    one_div, ENNReal.rpow_inv_le_iff hbR]
  change (∫⁻ j, v j ^ b.toReal ∂Measure.count) ≤ N ^ b.toReal
  calc
    _ = ∫⁻ j, v j ^ (b.toReal - a.toReal) * v j ^ a.toReal ∂Measure.count := by
      simp_rw [← ENNReal.rpow_add_of_nonneg _ _ hd haR.le, sub_add_cancel]
    _ ≤ ∫⁻ j, N ^ (b.toReal - a.toReal) * v j ^ a.toReal ∂Measure.count :=
      lintegral_mono fun j => mul_le_mul' (ENNReal.rpow_le_rpow (coord j) hd) le_rfl
    _ = _ := by
      rw [lintegral_const_mul _ (hv.pow_const _), hN,
        ← ENNReal.rpow_add_of_nonneg _ _ hd haR.le, sub_add_cancel]

private theorem mixedNorm_embeddings (μ : Measure X) [SigmaFinite μ]
    (w : X × ι → ℝ≥0∞) (hw : Measurable w) {p q : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) (hq : 0 < q) :
    eLpNorm (fun x => eLpNorm (fun j => w (x, j)) q Measure.count) p μ ≤
        eLpNorm (fun j => eLpNorm (fun x => w (x, j)) p μ) (min p q) Measure.count ∧
    eLpNorm (fun j => eLpNorm (fun x => w (x, j)) p μ) (max p q) Measure.count ≤
        eLpNorm (fun x => eLpNorm (fun j => w (x, j)) q Measure.count) p μ := by
  let seq (r : ℝ≥0∞) (x : X) := eLpNorm (fun j => w (x, j)) r Measure.count
  let space (j : ι) := eLpNorm (fun x => w (x, j)) p μ
  change eLpNorm (seq q) p μ ≤ eLpNorm space (min p q) Measure.count ∧
    eLpNorm space (max p q) Measure.count ≤ eLpNorm (seq q) p μ
  have diag : eLpNorm (seq p) p μ = eLpNorm space p Measure.count :=
    le_antisymm (mixedNorm_swap_le μ Measure.count hw hp le_rfl hp_top)
      (mixedNorm_swap_le Measure.count μ (hw.comp measurable_swap) hp le_rfl hp_top)
  have seq_antitone {a b : ℝ≥0∞} (ha : 0 < a) (ha_top : a ≠ ∞) (hab : a ≤ b) :
      eLpNorm (seq b) p μ ≤ eLpNorm (seq a) p μ :=
    eLpNorm_mono_enorm (measurable_count_eLpNorm w hw (ha.trans_le hab)).aestronglyMeasurable
      (fun x => count_eLpNorm_antitone (fun j => w (x, j)) ha ha_top hab)
  rcases le_total q p with hqp | hpq
  · rw [min_eq_right hqp, max_eq_left hqp]
    exact ⟨mixedNorm_swap_le μ Measure.count hw hq hqp hp_top,
      diag.ge.trans (seq_antitone hq (ne_top_of_le_ne_top hp_top hqp) hqp)⟩
  · rw [min_eq_left hpq, max_eq_right hpq]
    refine ⟨(seq_antitone hp hp_top hpq).trans diag.le, ?_⟩
    obtain rfl | hq_top := eq_or_ne q ∞
    · rw [sequenceNorm_top]
      apply iSup_le
      intro j
      exact eLpNorm_mono_enorm (hw.comp measurable_prodMk_right).aestronglyMeasurable
        (fun x => by
          change w (x, j) ≤ eLpNorm (fun i => w (x, i)) ∞ Measure.count
          exact enorm_le_eLpNorm_count (fun i => w (x, i)) j ENNReal.top_ne_zero)
    · exact mixedNorm_swap_le Measure.count μ (hw.comp measurable_swap) hp hpq hq_top

private theorem dyadic_mixedNorm_embeddings {d : ℕ}
    (level : ι → ℤ) (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p < ∞) (hq : 1 ≤ q)
    (u : ι → Euclidean d → ℂ) (hu : ∀ j, Measurable (u j)) :
    triebelLizorkinExpression level s p q u ≤ besovExpression level s p (min p q) u ∧
    besovExpression level s p (max p q) u ≤ triebelLizorkinExpression level s p q u := by
  let w : Euclidean d × ι → ℝ≥0∞ := fun z => dyadicWeight s (level z.2) * ‖u z.2 z.1‖ₑ
  have hw : Measurable w := by
    apply measurable_from_prod_countable_left
    intro j
    exact (hu j).enorm.const_mul (dyadicWeight s (level j))
  have hweighted (j : ι) : eLpNorm (fun x => w (x, j)) p volume =
      dyadicWeight s (level j) * eLpNorm (u j) p volume := by
    dsimp only [w]
    rw [eLpNorm_const_mul_ennreal (hu j).enorm.aestronglyMeasurable,
      eLpNorm_enorm _ (hu j).aestronglyMeasurable]
  unfold triebelLizorkinExpression besovExpression
  unfold Specs.FourierAN06.Scales.triebelLizorkinExpression Specs.FourierAN06.Scales.besovExpression
  simp_rw [← hweighted]
  exact mixedNorm_embeddings volume w hw (zero_lt_one.trans_le hp) hp_top.ne
    (zero_lt_one.trans_le hq)

theorem inhomogeneousEmbeddingBounds : Specs.FourierAN06.Scales.inhomogeneousEmbeddingBoundsType := by
  intro d _ r s p q hp hp_top hq T
  exact dyadic_mixedNorm_embeddings _ s hp hp_top hq _
    (fun j => (blockFun_temperate (r.symbol j) T).1.continuous.measurable)

theorem homogeneousEmbeddingBounds : Specs.FourierAN06.Scales.homogeneousEmbeddingBoundsType := by
  intro d _ r s p q hp hp_top hq T
  exact dyadic_mixedNorm_embeddings _ s hp hp_top hq _
    (fun j => (annularBlockFun_temperate r.annular j T).1.continuous.measurable)

theorem inhomogeneousEmbeddings : Specs.FourierAN06.Scales.inhomogeneousEmbeddingsType := by
  intro d hd r s p q hp hp_top hq
  exact ⟨fun {_} h => (inhomogeneousEmbeddingBounds hd r s p q hp.out hp_top.out hq.out _).1.trans_lt h,
    fun {_} h => (inhomogeneousEmbeddingBounds hd r s p q hp.out hp_top.out hq.out _).2.trans_lt h⟩

theorem homogeneousEmbeddings : Specs.FourierAN06.Scales.homogeneousEmbeddingsType := by
  intro d hd r s p q hp hp_top hq
  exact ⟨fun {_} h => (homogeneousEmbeddingBounds hd r s p q hp.out hp_top.out hq.out _).1.trans_lt h,
    fun {_} h => (homogeneousEmbeddingBounds hd r s p q hp.out hp_top.out hq.out _).2.trans_lt h⟩

end FourierAN06.Scales
