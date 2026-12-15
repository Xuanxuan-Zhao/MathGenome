import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCouplings
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MMatchCells
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

open MeasureTheory Set Function
open scoped ENNReal BigOperators

universe u v

namespace Geo05

private noncomputable def massPart {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (m : ℝ≥0∞) : Measure X :=
  if μ univ = 0 then 0 else (m / μ univ) • μ

private theorem massPart_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {m : ℝ≥0∞} (hm : m ≤ μ univ) : massPart μ m ≤ μ := by
  by_cases hz : μ univ = 0
  · simpa [massPart, hz] using μ.zero_le
  · have hc : m / μ univ ≤ 1 := (ENNReal.div_le_iff hz (measure_ne_top _ _)).2 (by simpa)
    intro s
    rw [massPart, ite_eq_right hz, Measure.smul_apply, smul_eq_mul]
    calc
      _ ≤ 1 * μ s := by gcongr
      _ = _ := one_mul _

private theorem massPart_univ {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {m : ℝ≥0∞} (hm : m ≤ μ univ) : massPart μ m univ = m := by
  by_cases hz : μ univ = 0
  · have hm0 : m = 0 := le_antisymm (hz ▸ hm) bot_le
    simp [massPart, hz, hm0]
  · rw [massPart, ite_eq_right hz, Measure.smul_apply, smul_eq_mul,
      ENNReal.div_mul_cancel hz (measure_ne_top _ _)]

/-- Couple finite measures of the same mass by normalizing the second factor when its mass
is positive. The zero-mass branch uses the zero measure. -/
private theorem exists_finite_coupling {X : Type*} [MeasurableSpace X]
    (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hm : a univ = b univ) :
    ∃ q : Measure (X × X), q.fst = a ∧ q.snd = b := by
  by_cases hz : b univ = 0
  · have hb : b = 0 := Measure.measure_univ_eq_zero.mp hz
    have ha : a = 0 := Measure.measure_univ_eq_zero.mp (hm.trans hz)
    exact ⟨0, by simp [ha], by simp [hb]⟩
  · have : NeZero b := ⟨fun h => hz (by simp [h])⟩
    let b' : Measure X := (b univ)⁻¹ • b
    have : IsProbabilityMeasure b' := by dsimp [b']; infer_instance
    refine ⟨a.prod b', Measure.fst_prod, ?_⟩
    ext1 s hs
    rw [Measure.snd_apply hs, ← Set.univ_prod, Measure.prod_prod, hm]
    change b univ * ((b univ)⁻¹ • b) s = b s
    rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm (b univ) (b univ)⁻¹,
      ENNReal.inv_mul_cancel hz (measure_ne_top _ _), one_mul]

private theorem finite_of_finite_fst {X : Type*} [MeasurableSpace X]
    (q : Measure (X × X)) (a : Measure X) [IsFiniteMeasure a] (h : q.fst = a) :
    IsFiniteMeasure q :=
  ⟨by rw [← Measure.fst_univ, h]; exact measure_lt_top _ _⟩

private theorem cost_integrable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (q : Measure (X × X)) [IsFiniteMeasure q] :
    Integrable (fun z : X × X => dist z.1 z.2 ^ (2 : ℕ)) q :=
  (continuous_fst.dist continuous_snd |>.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem cost_le_of_ae_dist_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (q : Measure (X × X)) [IsFiniteMeasure q] {d : ℝ}
    (h : ∀ᵐ z ∂q, dist z.1 z.2 ≤ d) :
    (∫ z : X × X, dist z.1 z.2 ^ (2 : ℕ) ∂q) ≤ q.real univ * d ^ 2 := by
  calc
    _ ≤ ∫ _ : X × X, d ^ (2 : ℕ) ∂q := by
      refine integral_mono_ae (cost_integrable q) (integrable_const _) ?_
      filter_upwards [h] with z hz
      exact pow_le_pow_left₀ dist_nonneg hz 2
    _ = _ := by rw [integral_const, smul_eq_mul]

/-- A finite Borel partition with cells of diameter at most `ε` gives a coupling whose
quadratic cost is bounded by `ε²` plus the diameter squared times the unmatched mass. -/
theorem exists_coupling_cost_le_of_partition
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ι : Type v} [Fintype ι] (μ ν : ProbabilityMeasure X) (A : ι → Set X) (ε : ℝ)
    (_hε : 0 ≤ ε) (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A))
    (hcover : (⋃ i, A i) = univ)
    (hdiam : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ ε) :
    ∃ π ∈ couplings μ ν,
      transportCost π ≤ ε ^ 2 + (Metric.diam (univ : Set X)) ^ 2 *
        ((∑ i, |μ.toMeasure.real (A i) - ν.toMeasure.real (A i)|) / 2) := by
  classical
  let m (i : ι) := min (μ.toMeasure (A i)) (ν.toMeasure (A i))
  let a (i : ι) := massPart (μ.toMeasure.restrict (A i)) (m i)
  let b (i : ι) := massPart (ν.toMeasure.restrict (A i)) (m i)
  have hma (i : ι) : m i ≤ (μ.toMeasure.restrict (A i)) univ := by
    rw [Measure.restrict_apply_univ]
    exact min_le_left _ _
  have hmb (i : ι) : m i ≤ (ν.toMeasure.restrict (A i)) univ := by
    rw [Measure.restrict_apply_univ]
    exact min_le_right _ _
  have hale (i : ι) : a i ≤ μ.toMeasure.restrict (A i) := massPart_le _ (hma i)
  have hble (i : ι) : b i ≤ ν.toMeasure.restrict (A i) := massPart_le _ (hmb i)
  have ha (i : ι) : a i univ = m i := massPart_univ _ (hma i)
  have hb (i : ι) : b i univ = m i := massPart_univ _ (hmb i)
  have (i : ι) : IsFiniteMeasure (a i) := isFiniteMeasure_of_le _ (hale i)
  have (i : ι) : IsFiniteMeasure (b i) := isFiniteMeasure_of_le _ (hble i)
  choose q hqf hqs using fun i => exists_finite_coupling (a i) (b i) ((ha i).trans (hb i).symm)
  have (i : ι) : IsFiniteMeasure (q i) := finite_of_finite_fst _ _ (hqf i)

  let aSum := Measure.sum a
  let bSum := Measure.sum b
  have hsum_le (ρ : Measure X) (c : ι → Measure X)
      (hc : ∀ i, c i ≤ ρ.restrict (A i)) : Measure.sum c ≤ ρ := by
    rw [← Measure.restrict_univ (μ := ρ), ← hcover, Measure.restrict_iUnion hdisj hA]
    refine Measure.le_iff.mpr fun s hs => ?_
    simp only [Measure.sum_apply _ hs]
    exact ENNReal.tsum_le_tsum fun i => hc i s
  have has : aSum ≤ μ.toMeasure := hsum_le _ _ hale
  have hbs : bSum ≤ ν.toMeasure := hsum_le _ _ hble
  have : IsFiniteMeasure aSum := isFiniteMeasure_of_le _ has
  have : IsFiniteMeasure bSum := isFiniteMeasure_of_le _ hbs
  have hmass : aSum univ = bSum univ := by
    simp [aSum, bSum, ha, hb]

  let aRest := μ.toMeasure - aSum
  let bRest := ν.toMeasure - bSum
  have hrmass : aRest univ = bRest univ := by
    dsimp only [aRest, bRest]
    rw [Measure.sub_apply MeasurableSet.univ has,
      Measure.sub_apply MeasurableSet.univ hbs, measure_univ (μ := μ.toMeasure),
      measure_univ (μ := ν.toMeasure), hmass]
  obtain ⟨r, hrf, hrs⟩ := exists_finite_coupling aRest bRest hrmass
  have : IsFiniteMeasure r := finite_of_finite_fst _ _ hrf
  let Q := Measure.sum q
  let P := r + Q
  have hf : P.fst = μ.toMeasure := by
    simpa only [P, Q, Measure.fst_add, Measure.fst_sum, hqf, hrf] using
      (Measure.sub_add_cancel_of_le has)
  have hs : P.snd = ν.toMeasure := by
    simpa only [P, Q, Measure.snd_add, Measure.snd_sum, hqs, hrs] using
      (Measure.sub_add_cancel_of_le hbs)
  have : IsProbabilityMeasure P := ⟨by rw [← Measure.fst_univ, hf, measure_univ]⟩
  let π : ProbabilityMeasure (X × X) := ⟨P, inferInstance⟩
  refine ⟨π, ⟨ProbabilityMeasure.toMeasure_injective hf,
    ProbabilityMeasure.toMeasure_injective hs⟩, ?_⟩

  have hq_univ (i : ι) : q i univ = m i := by rw [← Measure.fst_univ, hqf, ha]
  have hq_cost (i : ι) :
      (∫ z : X × X, dist z.1 z.2 ^ (2 : ℕ) ∂q i) ≤ (m i).toReal * ε ^ 2 := by
    rw [← hq_univ i, ← measureReal_def]
    apply cost_le_of_ae_dist_le
    have h1 : ∀ᵐ z ∂q i, z.1 ∈ A i :=
      (ae_map_iff measurable_fst.aemeasurable (hA i)).mp
        (show ∀ᵐ x ∂(q i).fst, x ∈ A i by
          rw [hqf]
          exact ae_mono (hale i) (ae_restrict_mem (hA i)))
    have h2 : ∀ᵐ z ∂q i, z.2 ∈ A i :=
      (ae_map_iff measurable_snd.aemeasurable (hA i)).mp
        (show ∀ᵐ x ∂(q i).snd, x ∈ A i by
          rw [hqs]
          exact ae_mono (hble i) (ae_restrict_mem (hA i)))
    filter_upwards [h1, h2] with z hz1 hz2
    exact hdiam i z.1 hz1 z.2 hz2
  let D := Metric.diam (univ : Set X)
  have hr_cost : (∫ z : X × X, dist z.1 z.2 ^ (2 : ℕ) ∂r) ≤ r.real univ * D ^ 2 :=
    cost_le_of_ae_dist_le r <| Filter.Eventually.of_forall fun _ =>
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

  have hsum_mass : aSum.real univ = ∑ i, (m i).toReal := by
    simp only [aSum, measureReal_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    rw [ENNReal.toReal_sum (fun i _ => measure_ne_top (a i) univ)]
    simp only [ha]
  have hsum_mass_le : (∑ i, (m i).toReal) ≤ 1 := by
    rw [← hsum_mass, ← probReal_univ (μ := μ.toMeasure)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (has univ)
  have hprob (ρ : ProbabilityMeasure X) : ∑ i, ρ.toMeasure.real (A i) = 1 := by
    rw [← measureReal_iUnion_fintype hdisj hA, hcover, probReal_univ]
  have hmin (i : ι) : (m i).toReal =
      (μ.toMeasure.real (A i) + ν.toMeasure.real (A i) -
        |μ.toMeasure.real (A i) - ν.toMeasure.real (A i)|) / 2 := by
    dsimp only [m]
    rw [ENNReal.toReal_min (measure_ne_top _ _) (measure_ne_top _ _)]
    change min (μ.toMeasure.real (A i)) (ν.toMeasure.real (A i)) = _
    rcases le_total (μ.toMeasure.real (A i)) (ν.toMeasure.real (A i)) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hr_real : r.real univ = (∑ i, |μ.toMeasure.real (A i) - ν.toMeasure.real (A i)|) / 2 := by
    have hr_eq : r.real univ = 1 - aSum.real univ := by
      rw [measureReal_def, ← Measure.fst_univ, hrf]
      dsimp only [aRest]
      rw [Measure.sub_apply MeasurableSet.univ has,
        ENNReal.toReal_sub_of_le (has univ) (measure_ne_top _ _)]
      simp [measureReal_def]
    rw [hr_eq, hsum_mass]
    simp_rw [hmin]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hprob μ, hprob ν]
    ring

  change (∫ z : X × X, dist z.1 z.2 ^ (2 : ℕ) ∂P) ≤ _
  dsimp only [P]
  rw [integral_add_measure (cost_integrable r) (cost_integrable Q)]
  dsimp only [Q]
  rw [Measure.sum_fintype, integral_finsetSum_measure (fun i _ => cost_integrable (q i))]
  calc
    _ ≤ r.real univ * D ^ 2 + ∑ i, (m i).toReal * ε ^ 2 :=
      add_le_add hr_cost (Finset.sum_le_sum fun i _ => hq_cost i)
    _ ≤ r.real univ * D ^ 2 + ε ^ 2 := by
      rw [← Finset.sum_mul]
      have h := mul_le_mul_of_nonneg_right hsum_mass_le (sq_nonneg ε)
      simpa only [one_mul] using add_le_add (le_refl (r.real univ * D ^ 2)) h
    _ = _ := by rw [hr_real]; ring

end Geo05
