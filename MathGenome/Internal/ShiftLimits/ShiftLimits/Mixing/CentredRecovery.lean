import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredRecovery
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CentredProjection
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
import Mathlib.MeasureTheory.Integral.Prod
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal

namespace ShiftLimits.Mixing.CentredRecovery

open OrdinaryV89 AffineRecords AffinePredictionSpec CodingModelSpec
open AffineFieldsSpec (reference dilationInvariant shiftAt)
open VaryingRecordsSpec (Model)
open CentredRecoverySpec

open private shiftAt_add shiftAt_zero shiftAt_val prefix_shift prefix_ac
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private phase_mass cutoff_mass
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

noncomputable section

variable {k : ℕ} {hk : 2 ≤ k} (A : Model k hk)

private def spreadAt (q : Nat.Primes) (i : ℕ) (y : PositiveRecord k) : PositiveRecord k :=
  shiftAt A (-(i : ℤ)) (A.prefixModel.D (primeScale q) y)

private theorem scaled_cutoff (P : ℕ+) (q : Nat.Primes) :
    scaleCutoff (primeScale q) (dividedCutoff P q) = cutoff P := by
  apply Subtype.ext
  change (q.val : ℝ) * ((P.val : ℝ) / (2 * (q.val : ℝ))) = (P.val : ℝ) / 2
  have hn : (q.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne_zero
  field_simp

private theorem cutoff_le (P : ℕ+) (q : Nat.Primes) (hq : q ∈ largePrimes P) :
    centreCutoff.val ≤ (dividedCutoff P q).val := by
  have hq' := (Finset.mem_Ioc.mp (Finset.mem_subtype.mp hq)).2
  have hqr : (q.val : ℝ) ≤ 2 * (P.val : ℝ) := by exact_mod_cast hq'
  change (1 / 4 : ℝ) ≤ (P.val : ℝ) / (2 * (q.val : ℝ))
  rw [le_div_iff₀ (by positivity [q.property.pos] : 0 < 2 * (q.val : ℝ))]
  linarith

private theorem cutoff_ratio (P : ℕ+) (q : Nat.Primes) :
    centreCutoff.val / (dividedCutoff P q).val = (q.val : ℝ) / (2 * (P.val : ℝ)) := by
  change (1 / 4 : ℝ) / ((P.val : ℝ) / (2 * (q.val : ℝ))) = _
  have hP : (P.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.property.ne'
  field_simp
  ring

private theorem shift_time (i : ℤ) (y : PositiveRecord k) :
    A.prefixModel.u (shiftAt A i y) = A.prefixModel.u y := by
  rw [A.time_eq, shiftAt_val, A.time_eq]
  rfl

private theorem time_preimage (q : Nat.Primes) (i : ℕ) :
    spreadAt A q i ⁻¹' timeEvent A q =
      A.prefixModel.toPrefixData.cutoffEvent centreCutoff := by
  ext y
  change A.prefixModel.u (shiftAt A (-(i : ℤ)) (A.prefixModel.D (primeScale q) y))
    ≤ (q.val : ℝ) / 4 ↔ A.prefixModel.u y ≤ 1 / 4
  rw [shift_time, A.prefixModel.dilate_u, div_eq_mul_one_div]
  exact mul_le_mul_iff_right₀ (Nat.cast_pos.mpr q.property.pos)

private theorem spread_measurable (q : Nat.Primes) (i : ℕ) :
    Measurable (spreadAt A q i) :=
  (AffineReference.shift_nonsingular A _).measurable.comp (A.prefixModel.measurable_D _)

private theorem divide_measurable (q : Nat.Primes) (i : ℕ) :
    Measurable (divideAt A q i) := by
  classical
  unfold divideAt
  have hm : Measurable (CodingRawSpec.inverse A.prefixModel.toPrefixData (primeScale q)
      (A.prefixModel.dilationInverse (primeScale q))) := by
    unfold CodingRawSpec.inverse
    exact (A.prefixModel.dilationInverse _).measurable_R.dite measurable_subtype_coe
      (CodingModel.measurable_phase A.prefixModel.toPrefixData _)
  exact hm.comp (AffineReference.shift_nonsingular A (i : ℤ)).measurable

private theorem row_measurable (q : Nat.Primes) (i : ℕ) :
    MeasurableSet (rowEvent A q i) :=
  (AffineReference.shift_nonsingular A _).measurable
    (CodingModel.measurable_phase A.prefixModel.toPrefixData _)

private theorem row_mass (T : Cutoff) (q : Nat.Primes) (i : ℕ) :
    A.prefixModel.M T (rowEvent A q i) = (q.val : ℝ≥0∞)⁻¹ := by
  let s := prefix_shift A T (i : ℤ)
  unfold rowEvent
  rw [← Measure.map_apply s.measurable (CodingModel.measurable_phase _ _), s.map_eq, phase_mass]
  rfl

private theorem spread_law (P : ℕ+) (q : Nat.Primes) (i : ℕ) :
    Measure.map (spreadAt A q i) (A.prefixModel.M (dividedCutoff P q)) =
      cond (A.prefixModel.M (cutoff P)) (rowEvent A q i) := by
  let s := prefix_shift A (cutoff P) (-(i : ℤ))
  let E := A.prefixModel.toPrefixData.phase (primeScale q)
  have hE : MeasurableSet E := CodingModel.measurable_phase _ _
  change Measure.map (shiftAt A (-(i : ℤ)) ∘ A.prefixModel.D (primeScale q)) _ = _
  rw [← Measure.map_map s.measurable (A.prefixModel.measurable_D _),
    A.prefixModel.dilation_law, scaled_cutoff]
  change Measure.map (shiftAt A (-(i : ℤ))) (cond (A.prefixModel.M (cutoff P)) E) = _
  have hp : shiftAt A (-(i : ℤ)) ⁻¹' rowEvent A q i = E := by
    ext y
    change shiftAt A (i : ℤ) (shiftAt A (-(i : ℤ)) y) ∈ E ↔ y ∈ E
    rw [shiftAt_add, add_neg_cancel, shiftAt_zero]
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, row_mass, phase_mass, inv_inv, inv_inv]
  change Measure.map (shiftAt A (-(i : ℤ)))
    ((q.val : ℝ≥0∞) • (A.prefixModel.M (cutoff P)).restrict E) = _
  rw [Measure.map_smul, ← hp, ← Measure.restrict_map s.measurable (row_measurable A q i),
    s.map_eq]
  exact s.measurable.aemeasurable

private theorem divide_spread (t : Cutoff) (q : Nat.Primes) (i : ℕ) :
    divideAt A q i ∘ spreadAt A q i =ᵐ[A.prefixModel.M t] id := by
  filter_upwards [(CodingModel.prefix_absolutelyContinuous A.prefixModel.toPrefixData t).ae_le
    (A.prefixModel.dilationInverse (primeScale q)).left_inverse]
    with x hx
  obtain ⟨hmem, heq⟩ := hx
  simp only [Function.comp_apply, id_eq, divideAt, spreadAt, shiftAt_add,
    add_neg_cancel, shiftAt_zero]
  simpa only [CodingRawSpec.inverse, dite_eq_left hmem] using heq

private theorem map_divide_spread (t : Cutoff) (q : Nat.Primes) (i : ℕ) :
    Measure.map (divideAt A q i)
      (Measure.map (spreadAt A q i) (A.prefixModel.M t)) = A.prefixModel.M t := by
  rw [Measure.map_map (divide_measurable A q i) (spread_measurable A q i),
    Measure.map_congr (divide_spread A t q i), Measure.map_id]

private theorem time_mass (P : ℕ+) (q : Nat.Primes) (i : ℕ) (hq : q ∈ largePrimes P) :
    cond (A.prefixModel.M (cutoff P)) (rowEvent A q i) (timeEvent A q) =
      ENNReal.ofReal ((q.val : ℝ) / (2 * (P.val : ℝ))) := by
  rw [← spread_law A P q i, Measure.map_apply (spread_measurable A q i)
    (show MeasurableSet (timeEvent A q) from A.prefixModel.measurable_u measurableSet_Iic), time_preimage, cutoff_mass _ (cutoff_le P q hq),
    cutoff_ratio]

private theorem spread_time_law (P : ℕ+) (q : Nat.Primes) (i : ℕ) (hq : q ∈ largePrimes P) :
    Measure.map (spreadAt A q i) (A.prefixModel.M centreCutoff) =
      cond (cond (A.prefixModel.M (cutoff P)) (rowEvent A q i)) (timeEvent A q) := by
  rw [ProbabilityTheory.cond, time_mass A P q i hq, ← spread_law A P q i,
    Measure.restrict_map (spread_measurable A q i) (show MeasurableSet (timeEvent A q) from A.prefixModel.measurable_u measurableSet_Iic),
    time_preimage]
  have h := CodingRaw.prefixDensity A.prefixModel.toPrefixData _ _ (cutoff_le P q hq)
  change A.prefixModel.M centreCutoff = _ at h
  rw [h, Measure.map_smul]
  · rw [← cutoff_ratio, ← ENNReal.ofReal_inv_of_pos (div_pos centreCutoff.property
      (dividedCutoff P q).property), inv_div]
  · exact (spread_measurable A q i).aemeasurable

theorem conditional_laws : conditionalLawsStatement := by
  intro k hk A P q hq i
  dsimp only
  refine ⟨row_mass A _ q i, ?_, time_mass A P q i hq, ?_⟩
  · rw [← spread_law A P q i, map_divide_spread]
  · rw [← spread_time_law A P q i hq, map_divide_spread]

private def letter (μ : ℂ) (j : Fin k) (y : PositiveRecord k) : ℂ :=
  conj (y.val.2.2.1 j : ℂ) * CentredSpec.projectedReading A μ j y

private def productAt (μ : ℂ) (b : Fin k → ℤ) (y : PositiveRecord k) : ℂ :=
  ∏ j, letter A μ j (shiftAt A (b j) y)

private theorem site_indicator (μ : ℂ) (h : Fin k → ℤ) (hh : Function.Injective h)
    (h₀ : ∀ j : Fin k, j.val = 0 → h j = 0) (q : Nat.Primes) (i : ℕ) :
    siteProduct A μ h hh h₀ q i =
      (timeEvent A q).indicator (productAt A μ (fun j => (i : ℤ) + (q.val : ℤ) * h j)) := by
  classical
  funext y
  have hv (j : Fin k) : (VaryingRecordsSpec.oneFactors k hk).seq j q.val = 1 := by
    change (phase (VaryingRecordsSpec.oneFactors k hk) j (primeScale q) : ℂ) = 1
    rw [VaryingRecords.oneFactors_phase, Circle.coe_one]
  by_cases hy : y ∈ timeEvent A q
  · rw [indicator_of_mem hy]
    have ht : A.prefixModel.u y ≤ (q.val : ℝ) / 4 := hy
    simp only [siteProduct, AffineRecoverSpec.recoveryWeight, ht, ite_true,
      CentredSpec.correlationData, hv, map_one, mul_one, one_mul, productAt, letter,
      (CentredProjection.phases_fixed A (primeScale q) _ y).2, Finset.prod_mul_distrib]
  · rw [indicator_of_notMem hy]
    have ht : ¬ A.prefixModel.u y ≤ (q.val : ℝ) / 4 := hy
    simp [siteProduct, AffineRecoverSpec.recoveryWeight, ht]

private theorem site_measurable (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (h : Fin k → ℤ) (hh : Function.Injective h)
    (h₀ : ∀ j : Fin k, j.val = 0 → h j = 0) (q : Nat.Primes) (i : ℕ) :
    AEStronglyMeasurable (siteProduct A μ h hh h₀ q i) (reference A) := by
  have hm (j : Fin k) : AEMeasurable (letter A μ j) (reference A) := by
    have hn : NullMeasurable (letter A μ j) (reference A) :=
      ((CentredProjection.reading_properties A μ hμ true true).1 j).mono
        (AffineFields.dilationInvariantUnder_le_completedSpace A univ) le_rfl
    exact hn.aemeasurable
  rw [site_indicator]
  apply AEStronglyMeasurable.indicator _ (show MeasurableSet (timeEvent A q) from
    A.prefixModel.measurable_u measurableSet_Iic)
  exact (Finset.aemeasurable_fun_prod Finset.univ fun j _ => (hm j).comp_quasiMeasurePreserving
    (AffineReference.shift_nonsingular A _).quasiMeasurePreserving).aestronglyMeasurable

private theorem site_bound (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (h : Fin k → ℤ) (hh : Function.Injective h)
    (h₀ : ∀ j : Fin k, j.val = 0 → h j = 0) (q : Nat.Primes) (i : ℕ) :
    ∀ᵐ y ∂reference A, ‖siteProduct A μ h hh h₀ q i y‖ ≤ 1 := by
  rw [site_indicator]
  filter_upwards [(CentredProjection.reading_properties A μ hμ true true).2] with y hy
  by_cases ht : y ∈ timeEvent A q
  · rw [indicator_of_mem ht, productAt, Complex.norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ =>
      (hy j (primeScale q) _).1
  · simp [indicator_of_notMem ht]

private theorem site_after_spread (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (h : Fin k → ℤ) (hh : Function.Injective h)
    (h₀ : ∀ j : Fin k, j.val = 0 → h j = 0) (t : Cutoff) (q : Nat.Primes) (i : ℕ) :
    siteProduct A μ h hh h₀ q i ∘ spreadAt A q i =ᵐ[A.prefixModel.M t]
      (A.prefixModel.toPrefixData.cutoffEvent centreCutoff).indicator (productAt A μ h) := by
  filter_upwards [(prefix_ac A t).ae_le (CentredProjection.reading_properties A μ hμ true true).2]
    with x hx
  have hc (j : Fin k) :
      shiftAt A ((i : ℤ) + (q.val : ℤ) * h j) (spreadAt A q i x) =
        shiftAt A ((q.val : ℤ) * h j) (A.prefixModel.D (primeScale q) x) := by
    rw [spreadAt, shiftAt_add]
    congr 1
    ring
  simp only [Function.comp_apply, site_indicator]
  by_cases ht : x ∈ A.prefixModel.toPrefixData.cutoffEvent centreCutoff
  · have hs : spreadAt A q i x ∈ timeEvent A q := by
      change x ∈ spreadAt A q i ⁻¹' timeEvent A q
      rwa [time_preimage]
    rw [indicator_of_mem hs, indicator_of_mem ht]
    unfold productAt
    exact Finset.prod_congr rfl fun j _ => by
      rw [hc]
      exact (hx j (primeScale q) (h j)).2.2
  · have hs : spreadAt A q i x ∉ timeEvent A q := by
      change x ∉ spreadAt A q i ⁻¹' timeEvent A q
      rwa [time_preimage]
    rw [indicator_of_notMem hs, indicator_of_notMem ht]

private theorem projected_product_integral (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (h : Fin k → ℤ) (hh : Function.Injective h) :
    (∫ y, productAt A μ h y ∂A.prefixModel.M centreCutoff) = CentredSpec.correlation A μ h := by
  have hp := CentredProjection.projected_correlation A μ hμ h hh
  unfold PrefixData.expectation at hp
  simpa only [centreCutoff, productAt, letter, (CentredProjection.phases_fixed A 1 _ _).2] using hp

private theorem restricted_prefix (P : ℕ+) (q : Nat.Primes) (hq : q ∈ largePrimes P) :
    (A.prefixModel.M (dividedCutoff P q)).restrict
        (A.prefixModel.toPrefixData.cutoffEvent centreCutoff) =
      ENNReal.ofReal ((q.val : ℝ) / (2 * (P.val : ℝ))) • A.prefixModel.M centreCutoff := by
  let t := dividedCutoff P q
  let c := centreCutoff.val / t.val
  have hc : 0 < c := div_pos centreCutoff.property t.property
  rw [← cutoff_ratio]
  change _ = ENNReal.ofReal c • _
  conv_rhs =>
    rw [CodingRaw.prefixDensity A.prefixModel.toPrefixData centreCutoff t (cutoff_le P q hq)]
  rw [smul_smul, ← ENNReal.ofReal_mul hc.le]
  have hinv : t.val / centreCutoff.val = c⁻¹ := (inv_div _ _).symm
  rw [hinv, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_smul]

private theorem cond_ac (P : ℕ+) (q : Nat.Primes) (i : ℕ) :
    cond (A.prefixModel.M (cutoff P)) (rowEvent A q i) ≪ reference A :=
  (Measure.AbsolutelyContinuous.rfl.smul_left _).trans
    (Measure.absolutelyContinuous_restrict.trans (prefix_ac A (cutoff P)))

theorem recover_site : recoverSiteStatement := by
  intro k hk A μ hμ h hh h₀ P q hq i
  have hm := (site_measurable A μ hμ h hh h₀ q i).mono_ac (cond_ac A P q i)
  rw [← spread_law A P q i] at hm ⊢
  rw [integral_map (spread_measurable A q i).aemeasurable hm]
  change (∫ y, (siteProduct A μ h hh h₀ q i ∘ spreadAt A q i) y
    ∂A.prefixModel.M (dividedCutoff P q)) = _
  have hC : MeasurableSet (A.prefixModel.toPrefixData.cutoffEvent centreCutoff) :=
    A.prefixModel.measurable_u measurableSet_Iic
  rw [integral_congr_ae (site_after_spread A μ hμ h hh h₀ (dividedCutoff P q) q i),
    integral_indicator hC,
    restricted_prefix A P q hq, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity [q.property.pos, P.property]),
    Complex.real_smul, projected_product_integral A μ hμ h hh]
  push_cast
  rfl

private theorem mem_rowEvent (q : Nat.Primes) (i : ℕ) (y : PositiveRecord k) :
    letI : NeZero q.val := ⟨q.property.ne_zero⟩
    y ∈ rowEvent A q i ↔ ProfiniteInt.Divides q.val (A.prefixModel.z y + (i : ProfiniteInt)) := by
  let : NeZero q.val := ⟨q.property.ne_zero⟩
  change ProfiniteInt.Divides q.val (A.prefixModel.z (shiftAt A (i : ℤ) y)) ↔ _
  rw [A.residue_eq, shiftAt_val, A.residue_eq]
  simp [shiftBy]

theorem recover_correlation : recoverCorrelationStatement := by
  intro k hk Aux _ A μ hμ h hh h₀ P J ν _ q hq
  classical
  let : NeZero q.val := ⟨q.property.ne_zero⟩
  let : NeZero (P * J).val := ⟨(P * J).property.ne'⟩
  let T := cutoff P
  let := A.prefixModel.probability T
  let L := (P * J).val
  let f (i : Fin L) := (rowEvent A q i.val).indicator (siteProduct A μ h hh h₀ q i.val)
  have hi (i : Fin L) : Integrable (f i) (A.prefixModel.M T) := by
    apply Integrable.of_bound (((site_measurable A μ hμ h hh h₀ q i.val).mono_ac
      (prefix_ac A T)).indicator (row_measurable A q i.val)) 1
    filter_upwards [(prefix_ac A T).ae_le (site_bound A μ hμ h hh h₀ q i.val)] with y hy
    by_cases hm : y ∈ rowEvent A q i.val
    · simpa only [f, indicator_of_mem hm] using hy
    · simp [indicator_of_notMem hm]
  let R := ((q.val : ℂ) / (2 * (P.val : ℂ))) * CentredSpec.correlation A μ h
  have hs (i : Fin L) : (q.val : ℂ) * (∫ y, f i y ∂A.prefixModel.M T) = R := by
    have he := recover_site A μ hμ h hh h₀ P q hq i.val
    rw [ProbabilityTheory.cond, row_mass, inv_inv, integral_smul_measure,
      ENNReal.toReal_natCast, Complex.real_smul, ← integral_indicator (row_measurable A q i.val)] at he
    simpa only [Nat.cast_ofNat, Complex.ofReal_natCast] using he
  have he (x : Sample k Aux) :
      rowMean ℂ P J q (A.prefixModel.z x.1)
        (fun i => siteProduct A μ h hh h₀ q i.val x.1) =
          ((q.val : ℂ) / (L : ℂ)) * ∑ i : Fin L, f i x.1 := by
    unfold rowMean CodingRowsSpec.rowAverage CodingRowsSpec.rowIndices
    congr 1
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hm : x.1 ∈ rowEvent A q i.val
      · rw [ite_eq_left ((mem_rowEvent A q i.val x.1).mp hm),
          show f i x.1 = _ from indicator_of_mem hm _]
      · rw [ite_eq_right (mt (mem_rowEvent A q i.val x.1).mpr hm),
          show f i x.1 = _ from indicator_of_notMem hm _]
  simp_rw [he]
  rw [integral_const_mul]
  change _ * (∫ x, (∑ i : Fin L, f i x.1) ∂(A.prefixModel.M T).prod ν) = R
  rw [integral_fun_fst (μ := A.prefixModel.M T) (ν := ν) (fun y => ∑ i : Fin L, f i y),
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    integral_finsetSum _ (fun i _ => hi i)]
  rw [div_eq_inv_mul, mul_assoc, Finset.mul_sum]
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (P * J).property.ne'), one_mul]

end

end ShiftLimits.Mixing.CentredRecovery
