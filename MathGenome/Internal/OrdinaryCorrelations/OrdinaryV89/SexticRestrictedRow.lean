import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRestrictedRow
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticLocal
namespace OrdinaryV89.SexticRestrictedRow

open LocalUniformity.Eisenstein CompletedSpec
open scoped BigOperators
open Classical

noncomputable section

open private divisors mem_divisors divisors_card excluded_row_eq replacementRow
  replacementRow_bound norm_sum_sq row_finite prodIdeal prodIdeal_norm
  goodSquarefree_of_le goodSquarefree_prod q_one_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows

private def normalizedTerm {moduli S} (data : ResidueData moduli S)
    (ξ : ResidueCharacter data) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (V : Test I) (Y : PositiveScale) (n : SquarefreeGoodIdeal S) : ℂ :=
  CoeffSpec.aValue n.val.val * SexticRows.Spec.psiValue data ξ k f n.val *
    V.val ((idealNorm n.val.val : ℝ) / Y.val) / (Real.sqrt (idealNorm n.val.val : ℝ) : ℂ)

private def weightedTest {I : CompactRatios} (V : Test I) (L t : ℝ) : ℂ :=
  V.val t / (Real.sqrt (L * t) : ℂ)

/-- Convert the companion's finite column sum to the normalized row, including
the change in the square-root denominator when the column length is rescaled. -/
private theorem rowSum_normalized {moduli S} (data : ResidueData moduli S)
    (ξ : ResidueCharacter data) (k : NonzeroElement) (f : GoodIdeal S)
    {I : CompactRatios} (V : Test I) (Y : PositiveScale)
    (q : ℝ) (hq : 0 < q) (includeColumn : NonzeroIdeal → Prop) :
    RowsSpec.rowSum S ξ (weightedTest V (q * Y.val)) I.upper Y.val includeColumn f.val k.val =
      (Real.sqrt q : ℂ)⁻¹ *
        ∑' n : SquarefreeGoodIdeal S,
          if includeColumn n.val.val then normalizedTerm data ξ k f V Y n else 0 := by
  let s : Set (SquarefreeGoodIdeal S) :=
    {n | (idealNorm n.val.val : ℝ) ≤ I.upper * Y.val ∧ includeColumn n.val.val}
  let e : RowsSpec.columnIndices S (I.upper * Y.val) includeColumn ≃ s :=
    { toFun := fun n => ⟨⟨⟨n.val, n.property.1.1⟩, n.property.1.2⟩, n.property.2⟩
      invFun := fun n => ⟨n.val.val.val, ⟨n.val.val.property, n.val.property⟩, n.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite (RowsSpec.columnIndices S (I.upper * Y.val) includeColumn) :=
    ((ZCount.ideals_up_to_finite (I.upper * Y.val)).subset
      (fun _ hn => hn.2.1)).to_subtype
  let _ : Fintype (RowsSpec.columnIndices S (I.upper * Y.val) includeColumn) :=
    Fintype.ofFinite _
  let g := normalizedTerm data ξ k f V Y
  have hterm (n : RowsSpec.columnIndices S (I.upper * Y.val) includeColumn) :
      CoeffSpec.aValue n.val * RowsSpec.fixedValue ξ n.val *
        sexticSymbol n.val (k.val * normalizedGenerator f.val ^ 4) *
        weightedTest V (q * Y.val) ((idealNorm n.val : ℝ) / Y.val) =
        (Real.sqrt q : ℂ)⁻¹ * g (e n).val := by
    have hscale : q * Y.val * ((idealNorm n.val : ℝ) / Y.val) =
        q * (idealNorm n.val : ℝ) := by
      field_simp [ne_of_gt Y.property]
    dsimp [g, normalizedTerm, e, weightedTest, RowsSpec.fixedValue, SexticRows.Spec.psiValue]
    rw [hscale, Real.sqrt_mul hq.le, Complex.ofReal_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  unfold RowsSpec.rowSum
  simp_rw [hterm]
  rw [finsum_eq_sum_of_fintype, ← tsum_fintype (L := SummationFilter.unconditional _) (fun n => (Real.sqrt q : ℂ)⁻¹ * g (e n).val),
    tsum_mul_left, e.tsum_eq (fun n : s => g n.val), tsum_subtype]
  congr 1
  apply tsum_congr
  intro n
  rw [Set.indicator_apply]
  by_cases hi : includeColumn n.val.val
  · by_cases hn : (idealNorm n.val.val : ℝ) ≤ I.upper * Y.val
    · simp [s, hi, hn, g]
    · have hz : V.val ((idealNorm n.val.val : ℝ) / Y.val) = 0 := by
        by_contra hne
        exact hn ((div_le_iff₀ Y.property).mp (V.property.2 hne).2)
      simp [s, hi, hn, g, normalizedTerm, hz]
  · simp [s, hi]

private theorem rowIndex_finite (H : ℝ) : Finite (SexticRows.Spec.rowIndexValue H) :=
  have := (row_finite H).to_subtype
  Finite.of_injective
    (fun k : SexticRows.Spec.rowIndexValue H =>
      (⟨k.val.val, k.property⟩ : RowsSpec.rowIndices H))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a : RowsSpec.rowIndices H => a.val) h)))

/-- B.4 applied after extracting each divisor of the excluded ideal. The
companion's divisor identity uses the fourth-power symbol in the multiplication
law for `a` to extend the quotient column sum across primes of that divisor,
where the enlarged terms vanish. -/
theorem restricted_estimate_conditional
    (dual : SexticLocal.Spec.dualEstimate) : Spec.restrictedEstimate := by
  intro moduli S data ξ I rBand fBand hUpper ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨C₀, hC₀, hdual⟩ := dual data ξ I fBand hUpper (ε / 2) hhalf
  obtain ⟨Cτ, hCτ, hτ⟩ := ZCount.divisor_power_bound 2 (ε / 2) (by norm_num) hhalf
  let A := rBand.upper * max 1 hUpper
  have hA : 0 < A :=
    mul_pos (rBand.lower_pos.trans_le rBand.lower_le_upper) (zero_lt_one.trans_le (le_max_left ..))
  refine ⟨Cτ * A ^ (ε / 2) * C₀, by positivity, ?_⟩
  intro D R F H r f V X hRange hUpperPos hH hCut hV hX
  obtain ⟨hD, hR, hF, hrf, hrBand, hfBand⟩ := hRange
  have hDpos : 0 < D := by linarith
  have hRpos : 0 < R := by linarith
  let r₀ := r.val.val
  let f₀ := f.val.val
  let ds := divisors r₀
  have hgoodr : RowsSpec.GoodSquarefree S r₀ := ⟨r.val.property, r.property⟩
  have hgoodf : RowsSpec.GoodSquarefree S f₀ := ⟨f.val.property, f.property⟩
  have := (ZFixed.representatives moduli S data.modulus data.three_dvd
    data.valid data.admissible).1
  let W := weightedTest V X.val
  let term (k : NonzeroElement) (j : NonzeroIdeal) :=
    replacementRow S ξ W I.upper X.val f₀ k.val j
  have hrow (k : NonzeroElement) :
      SexticEnergy.Spec.restrictedRowValue data ξ k r f V X = ∑ j ∈ ds, term k j := by
    have hn := rowSum_normalized data ξ k f.val V X 1 zero_lt_one
      (fun n => CoeffSpec.Coprime n r₀)
    simp only [one_mul, Real.sqrt_one, Complex.ofReal_one, inv_one] at hn
    change RowsSpec.rowSum S ξ W I.upper X.val (fun n => CoeffSpec.Coprime n r₀) f₀ k.val =
      SexticEnergy.Spec.restrictedRowValue data ξ k r f V X at hn
    rw [← hn]
    exact excluded_row_eq ZFixed.representatives data.valid data.admissible
      ξ W I.upper X.val f₀ k.val hgoodr
  let B := C₀ * D ^ (ε / 2) * SexticLocal.Spec.estimateScale D R
  have hB : 0 ≤ B := by
    unfold B SexticLocal.Spec.estimateScale SexticRows.Spec.sigmaValue
    positivity
  let rows := SexticRows.Spec.rowIndexValue H
  have := rowIndex_finite H
  let _ : Fintype rows := Fintype.ofFinite rows
  have hterm (j : NonzeroIdeal) (hj : j ∈ ds) :
      (∑ k : rows, ‖term k.val j‖ ^ 2) ≤ B := by
    have hle : r₀.val ≤ j.val := mem_divisors.mp hj
    have hjGood := goodSquarefree_of_le hgoodr hle
    have hjf : CoeffSpec.Coprime j f₀ :=
      top_unique (hrf ▸ sup_le_sup_right hle f₀.val)
    have hfj : CoeffSpec.Coprime f₀ j := (sup_comm _ _).trans hjf
    have hprod := goodSquarefree_prod data.valid hgoodf hjGood hfj
    let f' : SquarefreeGoodIdeal S := ⟨⟨prodIdeal f₀ j, hprod.1⟩, hprod.2⟩
    let qj : ℝ := idealNorm j
    have hqj : 1 ≤ qj := q_one_le j
    have hqpos : 0 < qj := zero_lt_one.trans_le hqj
    let Y : PositiveScale := ⟨X.val / qj, div_pos X.property hqpos⟩
    have hY : Y.val = SexticRows.Spec.xValue D R (F * qj) := by
      change X.val / qj = _
      rw [hX]
      simp [SexticRows.Spec.xValue, div_div]
    have hF' : 1 ≤ F * qj := one_le_mul_of_one_le_of_one_le hF hqj
    have hn : (idealNorm f'.val.val : ℝ) = (idealNorm f₀ : ℝ) * qj := prodIdeal_norm _ _
    have hRange' : SexticRows.Spec.rangeValue fBand hUpper f' D R (F * qj) H := by
      refine ⟨hD, hR, hF', ?_, ?_, hUpperPos, hH, hCut⟩
      · rw [hn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((le_div_iff₀ hfBand.1).mp hfBand.2.1) hqpos.le
      · rw [hn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((div_le_iff₀ hfBand.1).mp hfBand.2.2) hqpos.le
    have hbound := hdual D R (F * qj) H f' V Y hRange' hV hY
    rw [tsum_fintype] at hbound
    refine (Finset.sum_le_sum (fun k _ => ?_)).trans hbound
    have hk := replacementRow_bound data.valid ξ W I.upper X.val f₀ j hjGood k.val.val hjf
    have hweight : qj * Y.val = X.val := by
      change qj * (X.val / qj) = X.val
      field_simp [ne_of_gt hqpos]
    have hnew := rowSum_normalized data ξ k.val f'.val V Y qj hqpos (fun _ => True)
    rw [hweight] at hnew
    simp only [ite_true] at hnew
    change RowsSpec.rowSum S ξ W I.upper (X.val / qj) (fun _ => True)
      (prodIdeal f₀ j) k.val.val =
        (Real.sqrt qj : ℂ)⁻¹ * SexticRows.Spec.pValue data ξ k.val f'.val V Y at hnew
    rw [hnew] at hk
    refine hk.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hqj))
  have hrowBound :
      (∑ k : rows, ‖SexticEnergy.Spec.restrictedRowValue data ξ k.val r f V X‖ ^ 2) ≤
        (ds.card : ℝ) ^ 2 * B := by
    simp_rw [hrow]
    calc
      _ ≤ ∑ k : rows, (ds.card : ℝ) * ∑ j ∈ ds, ‖term k.val j‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => norm_sum_sq ds (term k.val)
      _ = (ds.card : ℝ) * ∑ j ∈ ds, ∑ k : rows, ‖term k.val j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (ds.card : ℝ) * ∑ _j ∈ ds, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Nat.cast_nonneg _)
      _ = (ds.card : ℝ) ^ 2 * B := by simp [pow_two, mul_assoc]
  have hRbound : R ≤ max 1 hUpper * D := by
    have hR₂ : R ≤ R ^ 2 := by nlinarith
    have hh : R ^ 2 ≤ hUpper * D := by
      have hh' : 1 ≤ hUpper * (D / R ^ 2) := hH.trans hCut
      rw [← mul_div_assoc] at hh'
      simpa only [one_mul] using (le_div_iff₀ (sq_pos_of_pos hRpos)).mp hh'
    exact hR₂.trans (hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hDpos.le))
  have hrNorm : (idealNorm r₀ : ℝ) ≤ A * D :=
    ((div_le_iff₀ hrBand.1).mp hrBand.2.2).trans (by
      dsimp [A]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hRbound (rBand.lower_pos.le.trans rBand.lower_le_upper))
  have hds : (ds.card : ℝ) ^ 2 ≤ Cτ * (A * D) ^ (ε / 2) := by
    rw [divisors_card, ← Real.rpow_two]
    exact (hτ r₀).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrNorm hhalf.le) hCτ.le)
  rw [tsum_fintype]
  refine hrowBound.trans ((mul_le_mul_of_nonneg_right hds hB).trans_eq ?_)
  rw [Real.mul_rpow hA.le hDpos.le]
  unfold B
  have hp : D ^ (ε / 2) * D ^ (ε / 2) = D ^ ε := by
    rw [← Real.rpow_add hDpos, add_halves]
  calc
    _ = (Cτ * A ^ (ε / 2) * C₀) * (D ^ (ε / 2) * D ^ (ε / 2)) *
        SexticLocal.Spec.estimateScale D R := by ring
    _ = _ := by rw [hp]

end

end OrdinaryV89.SexticRestrictedRow

theorem _root_.«OrdinaryV89».«SexticRestrictedRow».«restricted_estimate» : _root_.«OrdinaryV89».«SexticRestrictedRow».«Spec».«restrictedEstimate» :=
  @_root_.«OrdinaryV89».«SexticRestrictedRow».«restricted_estimate_conditional» (@_root_.«OrdinaryV89».«SexticLocal».«dual_estimate»)
