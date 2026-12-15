import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticUpperEnergy
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRestrictedRow
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticRegroup
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticKernelSeparation
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticRestrictedRow
namespace OrdinaryV89.SexticUpperEnergy

open LocalUniformity.Eisenstein CompletedSpec FixedSpec FirstPoissonDivisorsSpec SeparationSpec
open scoped ContDiff
open Classical Set
open SexticRows.Spec (rowIndexValue xValue sigmaValue)
open SexticRegroup.Spec (product point rowColumn weighted coupledKernel)
open SexticKernelSeparation.Spec (columnWindow kernelValue)

noncomputable section

private abbrev qnorm (n : NonzeroIdeal) : ℝ := idealNorm n

private theorem qnorm_ge_one (n : NonzeroIdeal) : 1 ≤ qnorm n := by
  exact_mod_cast (ZCount.ideal_norm_pos n : 0 < idealNorm n)

private theorem qnorm_pos (n : NonzeroIdeal) : 0 < qnorm n :=
  zero_lt_one.trans_le (qnorm_ge_one n)

private instance finiteRows (H : ℝ) : Finite (rowIndexValue H) :=
  SexticRows.rowIndexFinite H

private def unitBand : CompactRatios := ⟨1, 1, zero_lt_one, le_rfl⟩

private def testBand : CompactRatios := ⟨1 / 4, 4, by norm_num, by norm_num⟩

private def columns {S : Set (Ideal Integer)} (X : PositiveScale) :
    Finset (SquarefreeGoodIdeal S) :=
  ((ZCount.ideals_up_to_finite (4 * X.val)).preimage
    (f := fun n : SquarefreeGoodIdeal S => n.val.val)
    (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))).toFinset

private def rowCoefficient {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (r f : SquarefreeGoodIdeal S) (k : NonzeroElement) (n : SquarefreeGoodIdeal S) : ℂ :=
  rowColumn ξ r.val.val f.val.val k.val n.val.val / (Real.sqrt (qnorm n.val.val) : ℂ)

private theorem test_support {S : Set (Ideal Integer)} (X : PositiveScale)
    {test : ℝ → ℂ} (ht : Function.support test ⊆ Icc testBand.lower testBand.upper)
    {n : SquarefreeGoodIdeal S} (hn : n ∉ columns X) :
    test (qnorm n.val.val / X.val) = 0 := by
  by_contra htest
  apply hn
  simpa [columns, idealsUpTo, qnorm, testBand] using (div_le_iff₀ X.property).mp (ht htest).2

private theorem columnSum_eq {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (r f : SquarefreeGoodIdeal S) (k : NonzeroElement) (X : PositiveScale)
    (V : Test testBand) :
    columnSum (columns X) (fun (_ : Unit) => rowCoefficient data ξ r f k)
      (fun n => qnorm n.val.val / X.val) V.val () =
      SexticEnergy.Spec.restrictedRowValue data ξ k r f V X := by
  unfold columnSum SexticEnergy.Spec.restrictedRowValue
  rw [tsum_eq_sum (s := columns X)]
  · apply Finset.sum_congr rfl
    intro n _
    change rowCoefficient data ξ r f k n * V.val _ = _
    rw [rowCoefficient, SexticRegroup.rowColumn_eq_psi]
    split <;> simp [div_mul_eq_mul_div]
  · intro n hn
    simp [test_support X V.property.2 hn]

private theorem conj_test_bound {test : ℝ → ℂ} (hs : ContDiff ℝ ∞ test)
    (hb : HasCjBound 40 univ test 1) :
    HasCjBound 40 univ (fun x => star (test x)) 1 := by
  intro x hx
  refine ⟨Complex.conjLIE.contDiff.contDiffAt.comp x (hs.of_le (by simp)).contDiffAt, ?_⟩
  intro j hj
  exact (Complex.conjLIE.norm_iteratedFDeriv_comp_left test x j).le.trans ((hb x hx).2 j hj)

private theorem smooth_rows {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (r f : SquarefreeGoodIdeal S) (H : ℝ) (X : PositiveScale) (L : ℝ)
    (hL : 0 ≤ L)
    (hrow : ∀ V : Test testBand, SexticRows.Spec.testBoundValue V →
      (∑' k : rowIndexValue H, ‖SexticEnergy.Spec.restrictedRowValue data ξ k.val r f V X‖ ^ 2)
        ≤ L ^ 2) :
    let := Fintype.ofFinite (rowIndexValue H)
    let y := fun n : SquarefreeGoodIdeal S => qnorm n.val.val / X.val
    let a := fun k : rowIndexValue H => rowCoefficient data ξ r f k.val
    SmoothRows (columnWindow unitBand) 40 Finset.univ (columns X) a y L ∧
      SmoothRows (columnWindow unitBand) 40 Finset.univ (columns X)
        (fun k n => star (a k n)) y L := by
  let := Fintype.ofFinite (rowIndexValue H)
  let y := fun n : SquarefreeGoodIdeal S => qnorm n.val.val / X.val
  let a := fun k : rowIndexValue H => rowCoefficient data ξ r f k.val
  have htest {test : ℝ → ℂ} (ht : tsupport test ⊆ (columnWindow unitBand).outer) :
      Function.support test ⊆ Icc testBand.lower testBand.upper := by
    intro x hx
    apply Ioo_subset_Icc_self
    simpa [columnWindow, unitBand, testBand] using ht (subset_closure hx)
  have hcommon (V : Test testBand) (hV : SexticRows.Spec.testBoundValue V) :
      (∑ k : rowIndexValue H, ‖columnSum (columns X) a y V.val k‖ ^ 2) ≤ L ^ 2 := by
    simpa only [tsum_fintype, show ∀ k : rowIndexValue H,
      columnSum (columns X) a y V.val k =
        SexticEnergy.Spec.restrictedRowValue data ξ k.val r f V X from
      fun k => columnSum_eq data ξ r f k.val X V] using hrow V hV
  constructor
  · refine ⟨hL, fun test hs ht hb => ?_⟩
    change Real.sqrt _ ≤ L
    exact (Real.sqrt_le_sqrt (hcommon ⟨test, hs, htest ht⟩ hb)).trans_eq (Real.sqrt_sq hL)
  · refine ⟨hL, fun test hs ht hb => ?_⟩
    let V : Test testBand := ⟨fun x => star (test x),
      Complex.conjLIE.contDiff.comp hs, fun x hx => htest ht (fun hz => hx (by simp [hz]))⟩
    have he (k : rowIndexValue H) :
        columnSum (columns X) (fun k n => star (a k n)) y test k =
          star (columnSum (columns X) a y V.val k) := by
      simp only [columnSum, V, star_sum, star_mul', star_star]
    change Real.sqrt _ ≤ L
    change Real.sqrt (∑ k : rowIndexValue H, ‖columnSum (columns X)
      (fun k n => star (a k n)) y test k‖ ^ 2) ≤ L
    simp only [he, norm_star]
    exact (Real.sqrt_le_sqrt (hcommon V (conj_test_bound hs hb))).trans_eq (Real.sqrt_sq hL)

-- Taking both comparison scales to be exact norms lets us sum the
-- reciprocal weights over all pairs without a dyadic partition.
private def exactScale (D : PositiveScale) (r f : NonzeroIdeal) : PositiveScale :=
  ⟨xValue D.val (qnorm r) (qnorm f), div_pos (div_pos D.property (qnorm_pos r)) (qnorm_pos f)⟩

open private norm_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private theorem cutoff_one {H : ℝ} (k : rowIndexValue H) : 1 ≤ H := by
  have hq : 0 < k.val.val.norm := by
    exact_mod_cast (show (0 : ℝ) < (k.val.val.norm : ℝ) by
      rw [← norm_eq]
      exact k.property.1)
  have h : (1 : ℝ) ≤ (k.val.val.norm : ℝ) := by exact_mod_cast (show 1 ≤ k.val.val.norm by omega)
  rw [← norm_eq] at h
  exact h.trans k.property.2

private def separatedRow {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (v : ℝ) (W : SexticEnergy.Spec.weightValue) (radial : SchwartzMap ℂ ℂ)
    (D : PositiveScale) (r f : SquarefreeGoodIdeal S) (k : NonzeroElement) : ℂ :=
  let X := exactScale D r.val.val f.val.val
  let y := fun n : SquarefreeGoodIdeal S => qnorm n.val.val / X.val
  ∑ n ∈ columns X, ∑ m ∈ columns X,
    rowCoefficient data ξ r f k n * star (rowCoefficient data ξ r f k m) *
      kernelValue radial v W.val 1 (PairSpec.integralNorm k.val * qnorm r.val.val ^ 2 / D.val)
        (join (y n) (y m))

private theorem separated_rows_bound
    (restricted : SexticRestrictedRow.Spec.restrictedEstimate)
    {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (v : ℝ) (Φ : ℝ → ℝ) (radial : SchwartzMap ℂ ℂ) (CΦ : ℝ)
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ) (B : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : PositiveScale) (W : SexticEnergy.Spec.weightValue),
        2 ≤ D.val → SexticEnergy.Spec.weightBoundsValue B W →
        ∀ (r f : SquarefreeGoodIdeal S), CoeffSpec.Coprime r.val.val f.val.val →
        (∑' k : rowIndexValue (4 * CΦ * (D.val / qnorm r.val.val ^ 2)),
          ‖separatedRow data ξ v W radial D r f k.val‖) ≤
          C * D.val ^ δ * SexticLocal.Spec.estimateScale D.val (qnorm r.val.val) := by
  obtain ⟨K, hK, hsep⟩ :=
    SexticKernelSeparation.kernel_separation unitBand (4 * CΦ) v B Φ radial CΦ hΦ
  obtain ⟨J, hJ, hrow⟩ := restricted data ξ testBand unitBand unitBand (4 * CΦ) δ hδ
  refine ⟨K * J, mul_pos hK hJ, ?_⟩
  intro D W hD hW r f hrf
  let R := qnorm r.val.val
  let F := qnorm f.val.val
  let H := 4 * CΦ * (D.val / R ^ 2)
  let X := exactScale D r.val.val f.val.val
  let M := J * D.val ^ δ * SexticLocal.Spec.estimateScale D.val R
  have hM : 0 ≤ M := by
    unfold M SexticLocal.Spec.estimateScale sigmaValue
    positivity
  by_cases hH : 1 ≤ H
  · have hband (n : NonzeroIdeal) : InCompactBand unitBand (qnorm n) (qnorm n) := by
      exact ⟨qnorm_pos n, by simp [unitBand, (qnorm_pos n).ne']⟩
    have hrange : SexticEnergy.Spec.rangeValue unitBand unitBand r f D.val R F :=
      ⟨hD, qnorm_ge_one _, qnorm_ge_one _, hrf, hband _, hband _⟩
    have hbound (V : Test testBand) (hV : SexticRows.Spec.testBoundValue V) :
        (∑' k : rowIndexValue H, ‖SexticEnergy.Spec.restrictedRowValue data ξ k.val r f V X‖ ^ 2)
          ≤ (Real.sqrt M) ^ 2 := by
      rw [Real.sq_sqrt hM]
      exact hrow D.val R F H r f V X hrange (by linarith [hΦ.1]) hH le_rfl hV rfl
    let := Fintype.ofFinite (rowIndexValue H)
    obtain ⟨hleft, hright⟩ := smooth_rows data ξ r f H X _ (Real.sqrt_nonneg M) hbound
    have hc (k : rowIndexValue H) (_ : k ∈ Finset.univ) :
        PairSpec.integralNorm k.val.val * R ^ 2 / D.val ∈ Icc 0 (4 * CΦ) := by
      refine ⟨div_nonneg (mul_nonneg k.property.1.le (sq_nonneg R)) D.property.le, ?_⟩
      rw [div_le_iff₀ D.property]
      calc
        _ ≤ H * R ^ 2 := mul_le_mul_of_nonneg_right k.property.2 (sq_nonneg R)
        _ = _ := by dsimp [H]; field_simp [show R ≠ 0 from (qnorm_pos r.val.val).ne']
    have hs := hsep W hW 1 (by simp [unitBand]) Finset.univ (columns X) (columns X)
      _ _ _ _ _ _ _ hc hleft hright
    change (∑' k : rowIndexValue H, _) ≤ _
    rw [tsum_fintype]
    refine hs.trans_eq ?_
    rw [mul_assoc K, ← pow_two, Real.sq_sqrt hM]
    dsimp [M]
    ring
  · letI : IsEmpty (rowIndexValue H) := ⟨fun k => hH (cutoff_one k)⟩
    change (∑' k : rowIndexValue H, _) ≤ _
    rw [tsum_empty]
    unfold SexticLocal.Spec.estimateScale sigmaValue
    positivity

private theorem point_eq_exactScale (D : PositiveScale) (r f n : NonzeroIdeal) :
    point D.val r f n = qnorm n / (exactScale D r f).val := by
  rw [SexticRegroup.point_eq_div]
  congr 1
  simp [exactScale, xValue, sigmaValue, qnorm, div_div]

private theorem twist_pair (v : ℝ) (n m : NonzeroIdeal) (X : PositiveScale) :
    LocalUniformity.archimedeanTwist v (idealNorm n) *
        star (LocalUniformity.archimedeanTwist v (idealNorm m)) =
      Complex.exp (↑(v * Real.log ((qnorm n / X.val) / (qnorm m / X.val))) * Complex.I) := by
  have he : (qnorm n / X.val) / (qnorm m / X.val) = qnorm n / qnorm m := by
    field_simp [X.property.ne', (qnorm_pos m).ne']
  rw [he, Real.log_div (qnorm_pos n).ne' (qnorm_pos m).ne']
  simp only [LocalUniformity.archimedeanTwist, ← starRingEnd_apply, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, Complex.ofReal_mul,
    Complex.ofReal_sub]
  congr 1
  change (v : ℂ) * Complex.I * (Real.log (qnorm n) : ℂ) +
    (v : ℂ) * (-Complex.I) * (Real.log (qnorm m) : ℂ) = _
  ring

private theorem separated_summand {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (v : ℝ) (W : SexticEnergy.Spec.weightValue) (radial : SchwartzMap ℂ ℂ)
    (D : PositiveScale) (r f : SquarefreeGoodIdeal S) (k : NonzeroElement)
    (n m : SquarefreeGoodIdeal S) :
    let X := exactScale D r.val.val f.val.val
    let y₁ := qnorm n.val.val / X.val
    let y₂ := qnorm m.val.val / X.val
    (rowColumn ξ r.val.val f.val.val k.val n.val.val * weighted v W y₁ n.val.val) *
      star (rowColumn ξ r.val.val f.val.val k.val m.val.val * weighted v W y₂ m.val.val) *
      coupledKernel radial D.val r.val.val k.val y₁ y₂ =
    ((qnorm r.val.val * X.val : ℝ) : ℂ) *
      (rowCoefficient data ξ r f k n * star (rowCoefficient data ξ r f k m) *
        kernelValue radial v W.val 1 (PairSpec.integralNorm k.val * qnorm r.val.val ^ 2 / D.val)
          (join y₁ y₂)) := by
  dsimp only
  let X := exactScale D r.val.val f.val.val
  let y₁ := qnorm n.val.val / X.val
  let y₂ := qnorm m.val.val / X.val
  have h₁ : 0 < y₁ := div_pos (qnorm_pos _) X.property
  have h₂ : 0 < y₂ := div_pos (qnorm_pos _) X.property
  have hp : 0 < y₁ * y₂ := mul_pos h₁ h₂
  have hs : X.val * Real.sqrt (y₁ * y₂) =
      Real.sqrt (qnorm n.val.val) * Real.sqrt (qnorm m.val.val) := by
    rw [← Real.sqrt_mul (qnorm_pos n.val.val).le, ← Real.sqrt_sq X.property.le,
      ← Real.sqrt_mul (sq_nonneg X.val)]
    congr 1
    dsimp only [y₁, y₂]
    field_simp [X.property.ne']
  have hrad : PairSpec.integralNorm k.val * qnorm r.val.val ^ 2 / (D.val * y₁ * y₂) =
      PairSpec.integralNorm k.val * qnorm r.val.val ^ 2 / D.val / (y₁ * y₂) := by
    rw [div_div, mul_assoc]
  change (rowColumn ξ _ _ _ _ * weighted v W y₁ _) *
      star (rowColumn ξ _ _ _ _ * weighted v W y₂ _) *
      coupledKernel radial D.val r.val.val k.val y₁ y₂ =
      ((qnorm r.val.val * X.val : ℝ) : ℂ) *
        (rowCoefficient data ξ r f k n * star (rowCoefficient data ξ r f k m) *
          kernelValue radial v W.val 1 _ (join y₁ y₂))
  have hstar : star (Real.sqrt (qnorm m.val.val) : ℂ) = (Real.sqrt (qnorm m.val.val) : ℂ) :=
    Complex.conj_ofReal _
  simp only [weighted, coupledKernel, rowCoefficient, kernelValue, join, WithLp.toLp_fst,
    WithLp.toLp_snd, one_mul, div_self hp.ne', Real.sqrt_one, Complex.ofReal_one,
    star_mul', star_div₀, hstar, hrad]
  rw [show Complex.exp (↑(v * Real.log (y₁ / y₂)) * Complex.I) =
      LocalUniformity.archimedeanTwist v (idealNorm n.val.val) *
        star (LocalUniformity.archimedeanTwist v (idealNorm m.val.val)) from
    (twist_pair v _ _ X).symm]
  simp only [Complex.ofReal_mul, Complex.ofReal_div]
  have hsc := congrArg Complex.ofReal hs
  push_cast at hsc
  have hsn : (Real.sqrt (qnorm n.val.val) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (qnorm_pos n.val.val)).ne'
  have hsm : (Real.sqrt (qnorm m.val.val) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (qnorm_pos m.val.val)).ne'
  have hsy : (Real.sqrt (y₁ * y₂) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  field_simp [hsn, hsm, hsy]
  linear_combination (norm := ring)
    -(rowColumn ξ r.val.val f.val.val k.val n.val.val *
      star (rowColumn ξ r.val.val f.val.val k.val m.val.val) *
      LocalUniformity.archimedeanTwist v (idealNorm n.val.val) *
      star (LocalUniformity.archimedeanTwist v (idealNorm m.val.val)) *
      W.val y₁ * star (W.val y₂) * (qnorm r.val.val : ℂ) *
      RadialSpec.profile (fourier radial)
        (PairSpec.integralNorm k.val * qnorm r.val.val ^ 2 / D.val / (y₁ * y₂))) * hsc

open private norm_product product_val point_product from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticRegroup

private def asColumn {S : Set (Ideal Integer)} {n : NonzeroIdeal}
    (hn : RowsSpec.GoodSquarefree S n) : SquarefreeGoodIdeal S :=
  ⟨⟨n, hn.1⟩, hn.2⟩

private theorem window_at_scale {S : Set (Ideal Integer)} (D : PositiveScale)
    (r e w : NonzeroIdeal) (n : windowColumns S (1/2) 2 D.val (product r e) w) :
    qnorm n.val / (exactScale D r (product e w)).val ∈ Icc (1/2 : ℝ) 2 := by
  rw [← point_eq_exactScale, ← point_product]
  simpa only [norm_product, qnorm, mul_assoc, mul_left_comm, mul_comm] using n.property.2

private theorem sum_window_at_scale {S : Set (Ideal Integer)} (D : PositiveScale)
    (r e w : NonzeroIdeal) (K : SquarefreeGoodIdeal S → ℂ)
    (hzero : ∀ n, qnorm n.val.val / (exactScale D r (product e w)).val ∉ Icc (1/2 : ℝ) 2 →
      K n = 0) :
    (∑ᶠ n : windowColumns S (1/2) 2 D.val (product r e) w, K (asColumn n.property.1)) =
      ∑ n ∈ columns (exactScale D r (product e w)), K n := by
  let X := exactScale D r (product e w)
  let P (n : SquarefreeGoodIdeal S) := qnorm n.val.val / X.val ∈ Icc (1/2 : ℝ) 2
  let Y := windowColumns S (1/2) 2 D.val (product r e) w
  let : Finite Y := (FirstPoissonDivisors.windowColumns_finite _ _ _ _ _ _ D.property).to_subtype
  let := Fintype.ofFinite Y
  have hp (n : SquarefreeGoodIdeal S) (hn : P n) : n ∈ columns X := by
    have h := (div_le_iff₀ X.property).mp hn.2
    simpa [columns, idealsUpTo, qnorm] using h.trans (by linarith [X.property])
  have hwin (n : SquarefreeGoodIdeal S) (hn : P n) : n.val.val ∈ Y := by
    refine ⟨⟨n.val.property, n.property⟩, ?_⟩
    have h : point D.val r (product e w) n.val.val ∈ Icc (1/2 : ℝ) 2 := by
      rw [point_eq_exactScale]; exact hn
    rw [← point_product] at h
    simpa only [norm_product, mul_assoc, mul_comm, mul_left_comm] using h
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter_of_ne (p := P)]
  · apply Finset.sum_bij (fun n _ => asColumn n.property.1)
    · intro n _
      exact Finset.mem_filter.mpr ⟨hp _ (window_at_scale D r e w n), window_at_scale D r e w n⟩
    · intro a _ b _ hab
      exact Subtype.ext (congrArg (fun n : SquarefreeGoodIdeal S => n.val.val) hab)
    · intro n hn
      refine ⟨⟨n.val.val, hwin n (Finset.mem_filter.mp hn).2⟩, Finset.mem_univ _, ?_⟩
      exact Subtype.ext (Subtype.ext rfl)
    · intros; rfl
  · intro n _ hn
    by_contra h
    exact hn (hzero n h)

private def unseparatedRow {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (v : ℝ) (W : SexticEnergy.Spec.weightValue) (radial : SchwartzMap ℂ ℂ)
    (D : PositiveScale) (r e w : NonzeroIdeal) (k : Integer) : ℂ :=
  ∑ᶠ n : windowColumns S (1/2) 2 D.val (product r e) w,
    ∑ᶠ m : windowColumns S (1/2) 2 D.val (product r e) w,
      let x := point D.val r (product e w) n.val
      let y := point D.val r (product e w) m.val
      (rowColumn ξ r (product e w) k n.val * weighted v W x n.val) *
        star (rowColumn ξ r (product e w) k m.val * weighted v W y m.val) *
        coupledKernel radial D.val r k x y

private theorem unseparated_eq {moduli S} (data : ResidueData moduli S)
    (ξ : ResidueCharacter data) (v : ℝ) (W : SexticEnergy.Spec.weightValue)
    (radial : SchwartzMap ℂ ℂ) (D : PositiveScale) (r f : SquarefreeGoodIdeal S)
    (e w : NonzeroIdeal) (hf : f.val.val = product e w) (k : NonzeroElement) :
    unseparatedRow data ξ v W radial D r.val.val e w k.val =
      ((qnorm r.val.val * (exactScale D r.val.val f.val.val).val : ℝ) : ℂ) *
        separatedRow data ξ v W radial D r f k := by
  let X := exactScale D r.val.val f.val.val
  let y (n : SquarefreeGoodIdeal S) := qnorm n.val.val / X.val
  let K (n m : SquarefreeGoodIdeal S) :=
    rowCoefficient data ξ r f k n * star (rowCoefficient data ξ r f k m) *
      kernelValue radial v W.val 1 (PairSpec.integralNorm k.val * qnorm r.val.val ^ 2 / D.val)
        (join (y n) (y m))
  have hWzero {t : ℝ} (ht : t ∉ Icc (1/2 : ℝ) 2) : W.val t = 0 :=
    by_contra fun h => ht (W.property.2 h)
  have hleft n m (hn : y n ∉ Icc (1/2 : ℝ) 2) : K n m = 0 := by
    simp [K, kernelValue, join, hWzero hn]
  have hright n m (hm : y m ∉ Icc (1/2 : ℝ) 2) : K n m = 0 := by
    simp [K, kernelValue, join, hWzero hm]
  let Y := windowColumns S (1/2) 2 D.val (product r.val.val e) w
  let : Finite Y := (FirstPoissonDivisors.windowColumns_finite _ _ _ _ _ _ D.property).to_subtype
  unfold unseparatedRow
  calc
    _ = ((qnorm r.val.val * X.val : ℝ) : ℂ) *
        ∑ᶠ n : Y, ∑ᶠ m : Y, K (asColumn n.property.1) (asColumn m.property.1) := by
      simp only [mul_finsum]
      apply finsum_congr; intro n
      apply finsum_congr; intro m
      simp only [point_eq_exactScale, ← hf]
      exact separated_summand data ξ v W radial D r f k
        (asColumn n.property.1) (asColumn m.property.1)
    _ = _ := by
      congr 1
      have hX : exactScale D r.val.val (product e w) = X := by rw [← hf]
      have hinner (n : SquarefreeGoodIdeal S) :
          (∑ᶠ m : Y, K n (asColumn m.property.1)) = ∑ m ∈ columns X, K n m := by
        have hh := sum_window_at_scale D r.val.val e w (K n)
          (fun m hm => hright n m (by simpa only [y, hX] using hm))
        simpa only [hX] using hh
      simp only [hinner]
      have hh := sum_window_at_scale D r.val.val e w (fun n => ∑ m ∈ columns X, K n m)
        (fun n hn => Finset.sum_eq_zero fun m _ => hleft n m (by simpa only [y, hX] using hn))
      rw [hX] at hh
      unfold Y separatedRow
      exact hh

open FirstPoissonGroupedSpec (inclusionDivisors pairedIndices)
open SexticExchange.Spec (Pairs exclusions moduli block dualFrequency)
open SexticRegroup.Spec (exchangeTerm rowSum rowScalar)
open private commonHeads commonHeads_finite sum_paired sum_swap sum_norm_le sum_mono
  sum_sigma sum_prod sum_filter inclusionDivisors_finite pairedEquiv
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoissonGrouped
private theorem finitePairs (S : Set (Ideal Integer)) (T : ℝ) :
    Finite (pairedIndices S T) := by
  let : Finite (commonHeads S T) := (commonHeads_finite S T).to_subtype
  let (g : commonHeads S T) : Finite (residualColumns S T g.val) :=
    (FirstPoissonDivisors.residualColumns_finite S T g.val).to_subtype
  exact Finite.of_injective _ (pairedEquiv S T).injective
open private exists_prod_of_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows

-- Compact Fourier support gives a common finite frequency set for the
-- original column pairs before their sums are interchanged.
private def frequencySet {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (D : PositiveScale) {Φ : ℝ → ℝ} {radial : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ) : Finset Integer :=
  let : Finite (Pairs ψ D) := finitePairs (exclusions ψ) (2 * D.val)
  let := Fintype.ofFinite (Pairs ψ D)
  (Finset.univ.biUnion fun p : Pairs ψ D =>
    (inclusionDivisors_finite p.val.1).toFinset.biUnion fun e =>
      (SexticExchange.dual_frequency_support hΦ D p.val.2.1 p.val.2.2 e).toFinset).erase 0

private theorem mem_frequencySet {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (D : PositiveScale) {Φ : ℝ → ℝ} {radial : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ)
    (p : Pairs ψ D) {e : NonzeroIdeal} (he : p.val.1.val ≤ e.val) {h : Integer}
    (hh : h ≠ 0) (hs : dualFrequency radial D p.val.2.1 p.val.2.2 e h ≠ 0) :
    h ∈ frequencySet ψ D hΦ := by
  simp only [frequencySet, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ,
    Set.Finite.mem_toFinset, true_and]
  exact ⟨hh, p, e, he, hs⟩

private theorem frequency_ne_zero {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    {D : PositiveScale} {Φ : ℝ → ℝ} {radial : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    {hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ}
    (h : frequencySet ψ D hΦ) : h.val ≠ 0 :=
  Finset.ne_of_mem_erase (by simpa only [frequencySet] using h.property)

private theorem block_nonzero_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (D : PositiveScale) (v : ℝ) (W : SexticEnergy.Spec.weightValue)
    {Φ : ℝ → ℝ} {radial : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ) (M : NonzeroIdeal)
    (hm : M.val ≤ principal 3) (p : Pairs ψ D) :
    block ψ v W D (M := M) (hm := hm) radial (fun F => ∑' h, if h = 0 then 0 else F h) p =
      ∑ᶠ e : inclusionDivisors p.val.1,
        ∑ᶠ h : frequencySet ψ D hΦ,
          exchangeTerm ψ v W D M hm radial p.val.1 e.val p.val.2.1 p.val.2.2 h.val := by
  rcases p with ⟨⟨g,b,c⟩, hp⟩
  let F (e : NonzeroIdeal) (h : Integer) := dualFrequency radial D b c e h
  let s := frequencySet ψ D hΦ
  have hsum (e : inclusionDivisors g) :
      (∑' h, if h = 0 then 0 else F e.val h) = ∑ h ∈ s, F e.val h := by
    rw [tsum_eq_sum (s := s)]
    · exact Finset.sum_congr rfl (fun h hh => ite_eq_right
        (frequency_ne_zero (⟨h, hh⟩ : frequencySet ψ D hΦ)))
    · intro h hh
      by_cases hz : h = 0
      · simp [hz]
      · refine ite_eq_right hz ▸ ?_
        by_contra hf
        exact hh (mem_frequencySet ψ D hΦ ⟨(g,b,c), hp⟩ e.property hz hf)
  let L (e : NonzeroIdeal) :=
    ((idealMobius e : ℂ) / (idealNorm e : ℂ)) *
      PairSpec.pairing b c (-1) (normalizedGenerator e) *
      (∑' h, if h = 0 then 0 else F e h)
  have hL : (∑ᶠ e : NonzeroIdeal, if g.val ≤ e.val then L e else 0) =
      ∑ᶠ e : inclusionDivisors g, L e.val := by
    rw [finsum_subtype_eq_finsum_cond, finsum_mem_def]
    rfl
  unfold block
  dsimp only
  rw [hL]
  let : Finite (inclusionDivisors g) := (inclusionDivisors_finite g).to_subtype
  simp only [mul_finsum]
  apply finsum_congr
  intro e
  rw [finsum_eq_sum_of_fintype]
  change _ * L e.val = _
  rw [show (∑ h : s, exchangeTerm ψ v W D M hm radial g e.val b c h.val) =
      ∑ h ∈ s, exchangeTerm ψ v W D M hm radial g e.val b c h from
        Finset.sum_coe_sort _ _]
  simp only [L, hsum e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  unfold exchangeTerm F
  ring

private def quotientHead (g : NonzeroIdeal) (e : inclusionDivisors g) : NonzeroIdeal :=
  (exists_prod_of_le e.property).choose

private theorem head_eq (g : NonzeroIdeal) (e : inclusionDivisors g) :
    g = product (quotientHead g e) e.val := by
  apply Subtype.ext
  rw [product_val, mul_comm]
  exact (congrArg Subtype.val (exists_prod_of_le e.property).choose_spec).symm

private theorem product_right_cancel (e : NonzeroIdeal) {a b : NonzeroIdeal}
    (h : product a e = product b e) : a = b := by
  apply Subtype.ext
  exact mul_right_cancel₀ e.property (by simpa only [product_val] using congrArg Subtype.val h)

private theorem product_left_cancel (e : NonzeroIdeal) {a b : NonzeroIdeal}
    (h : product e a = product e b) : a = b := by
  apply Subtype.ext
  exact mul_left_cancel₀ e.property (by simpa only [product_val] using congrArg Subtype.val h)

private theorem nonzero_regrouped {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (D : PositiveScale) (v : ℝ) (W : SexticEnergy.Spec.weightValue)
    {Φ : ℝ → ℝ} {radial : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ)
    (data : ResidueData (moduli ψ) (exclusions ψ))
    (c : ResidueCharacter data → ℂ)
    (hc : ∀ (D : PositiveScale) (W : SexticEnergy.Spec.weightValue) (s : SchwartzMap ℂ ℂ)
      (v : ℝ) (r e : NonzeroIdeal) (h : Integer),
      let g := product r e
      RowsSpec.GoodSquarefree (exclusions ψ) g → h ≠ 0 →
      (∑ᶠ b : residualColumns (exclusions ψ) (2 * D.val) g,
        ∑ᶠ d : residualColumns (exclusions ψ) (2 * D.val) g,
          if CoeffSpec.Coprime b.val d.val then
            exchangeTerm ψ v W D data.modulus data.three_dvd s g e b.val d.val h else 0) =
        ∑ᶠ ξ, c ξ * rowSum (exclusions ψ) ξ D W s v r e h) :
    (∑ᶠ p : Pairs ψ D, block ψ v W D (M := data.modulus) (hm := data.three_dvd) radial
      (fun F => ∑' h, if h = 0 then 0 else F h) p) =
      ∑ᶠ g : commonHeads (exclusions ψ) (2 * D.val),
        ∑ᶠ e : inclusionDivisors g.val, ∑ᶠ h : frequencySet ψ D hΦ,
          ∑ᶠ ξ, c ξ * rowSum (exclusions ψ) ξ D W radial v (quotientHead g.val e) e.val h.val := by
  let S := exclusions ψ
  let s := frequencySet ψ D hΦ
  let K (g : NonzeroIdeal) (e : inclusionDivisors g) (h : s) (b d : NonzeroIdeal) :=
    if CoeffSpec.Coprime b d then
      exchangeTerm ψ v W D data.modulus data.three_dvd radial g e.val b d h.val else 0
  simp_rw [block_nonzero_eq ψ D v W hΦ data.modulus data.three_dvd]
  rw [sum_paired FirstPoissonDivisors.residualColumns_finite S (2 * D.val)
    (fun g b d => ∑ᶠ e : inclusionDivisors g, ∑ᶠ h : s,
      exchangeTerm ψ v W D data.modulus data.three_dvd radial g e.val b d h.val)]
  apply finsum_congr
  intro g
  let G := residualColumns S (2 * D.val) g.val
  let E := inclusionDivisors g.val
  let : Finite G := (FirstPoissonDivisors.residualColumns_finite S _ _).to_subtype
  let : Finite E := (inclusionDivisors_finite g.val).to_subtype
  calc
    _ = ∑ᶠ b : G, ∑ᶠ d : G, ∑ᶠ e : E, ∑ᶠ h : s, K g.val e h b.val d.val := by
      apply finsum_congr; intro b
      apply finsum_congr; intro d
      change (if CoeffSpec.Coprime b.val d.val then
        ∑ᶠ e : E, ∑ᶠ h : s, exchangeTerm ψ v W D data.modulus data.three_dvd
          radial g.val e.val b.val d.val h.val else 0) = _
      by_cases hc' : CoeffSpec.Coprime b.val d.val
      · rw [ite_eq_left hc']
        apply finsum_congr; intro e
        apply finsum_congr; intro h
        exact (ite_eq_left hc').symm
      · rw [ite_eq_right hc']
        symm
        apply finsum_eq_zero_of_forall_eq_zero; intro e
        apply finsum_eq_zero_of_forall_eq_zero; intro h
        exact ite_eq_right hc' 
    _ = ∑ᶠ e : E, ∑ᶠ h : s, ∑ᶠ b : G, ∑ᶠ d : G, K g.val e h b.val d.val := by
      calc
        _ = ∑ᶠ b : G, ∑ᶠ e : E, ∑ᶠ d : G, ∑ᶠ h : s, K g.val e h b.val d.val :=
          finsum_congr fun b => sum_swap _
        _ = ∑ᶠ e : E, ∑ᶠ b : G, ∑ᶠ d : G, ∑ᶠ h : s, K g.val e h b.val d.val :=
          sum_swap _
        _ = ∑ᶠ e : E, ∑ᶠ b : G, ∑ᶠ h : s, ∑ᶠ d : G, K g.val e h b.val d.val :=
          finsum_congr fun e => finsum_congr fun b => sum_swap _
        _ = _ := finsum_congr fun e => sum_swap _
    _ = _ := by
      apply finsum_congr; intro e
      apply finsum_congr; intro h
      have hg : RowsSpec.GoodSquarefree S (product (quotientHead g.val e) e.val) :=
        (head_eq g.val e) ▸ g.property.1
      have hex := hc D W radial v _ _ _ hg (frequency_ne_zero h)
      rw [← head_eq g.val e] at hex
      exact hex

open private generator_ne_zero from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticRegroup
open private integralNorm_pos inclusionDivisors_card
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoisson

private theorem unseparated_cutoff {moduli S} (data : ResidueData moduli S)
    (ξ : ResidueCharacter data) (v : ℝ) (W : SexticEnergy.Spec.weightValue)
    {Φ : ℝ → ℝ} {radial : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ) (D : PositiveScale)
    (r e w : NonzeroIdeal) (k : Integer)
    (hn : unseparatedRow data ξ v W radial D r e w k ≠ 0) :
    PairSpec.integralNorm k ≤ 4 * CΦ * (D.val / qnorm r ^ 2) := by
  by_contra hb
  apply hn
  unfold unseparatedRow
  apply finsum_eq_zero_of_forall_eq_zero
  intro n
  apply finsum_eq_zero_of_forall_eq_zero
  intro m
  have hn' := window_at_scale D r e w n
  have hm' := window_at_scale D r e w m
  rw [← point_eq_exactScale] at hn' hm'
  have hz : RadialSpec.profile (fourier radial)
      (PairSpec.integralNorm k * qnorm r ^ 2 /
        (D.val * point D.val r (product e w) n.val * point D.val r (product e w) m.val)) = 0 := by
    by_contra hz
    refine hb (SexticRegroup.rowCutoff D r (product e w) n.val m.val k hΦ
      hn' hm' hz unitBand (qnorm r) (4 * CΦ) (qnorm_pos r) ?_ ?_)
    · simp [unitBand]
    · simp [SexticEnergy.Spec.cutoffConstantValue, unitBand]
  simp [coupledKernel, hz]

private abbrev boundedColumns (S : Set (Ideal Integer)) (Y : ℝ) :=
  {r : SquarefreeGoodIdeal S // qnorm r.val.val ≤ Y}

private instance finiteBoundedColumns (S : Set (Ideal Integer)) (Y : ℝ) :
    Finite (boundedColumns S Y) :=
  haveI := (ZCount.ideals_up_to_finite Y).to_subtype
  Finite.of_injective (fun r : boundedColumns S Y =>
    (⟨r.val.val.val, r.property⟩ : idealsUpTo Y))
    (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun a : idealsUpTo Y => a.val) h))))

private abbrev sourceIndex (S : Set (Ideal Integer)) (D : PositiveScale) (s : Finset Integer) :=
  Σ g : commonHeads S (2 * D.val),
    inclusionDivisors g.val × (s × compatibleFactors S (2 * D.val) g.val)

private instance finiteSource (S : Set (Ideal Integer)) (D : PositiveScale) (s : Finset Integer) :
    Finite (sourceIndex S D s) := by
  let : Finite (commonHeads S (2 * D.val)) := (commonHeads_finite _ _).to_subtype
  let (g : commonHeads S (2 * D.val)) : Finite (inclusionDivisors g.val) :=
    (inclusionDivisors_finite _).to_subtype
  let (g : commonHeads S (2 * D.val)) : Finite (compatibleFactors S (2 * D.val) g.val) :=
    (FirstPoissonDivisors.compatibleFactors_finite _ _ _).to_subtype
  unfold sourceIndex
  infer_instance

private abbrev targetIndex (S : Set (Ideal Integer)) (D : PositiveScale) (CΦ : ℝ) :=
  Σ r : boundedColumns S (4 * D.val), Σ f : boundedColumns S (4 * D.val),
    rowIndexValue (4 * CΦ * (D.val / qnorm r.val.val.val ^ 2)) × inclusionDivisors f.val.val.val

private instance finiteTarget (S : Set (Ideal Integer)) (D : PositiveScale) (CΦ : ℝ) :
    Finite (targetIndex S D CΦ) := by
  let (f : boundedColumns S (4 * D.val)) : Finite (inclusionDivisors f.val.val.val) :=
    (inclusionDivisors_finite _).to_subtype
  unfold targetIndex
  infer_instance

private def sourceRow {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (v : ℝ) (W : SexticEnergy.Spec.weightValue) (radial : SchwartzMap ℂ ℂ)
    (D : PositiveScale) {s : Finset Integer} (i : sourceIndex S D s) : ℂ :=
  unseparatedRow data ξ v W radial D (quotientHead i.1.val i.2.1) i.2.1.val i.2.2.2.val
    (normalizedGenerator i.2.1.val * i.2.2.1.val)

private theorem rowSum_eq_source {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (v : ℝ) (W : SexticEnergy.Spec.weightValue) (radial : SchwartzMap ℂ ℂ)
    (D : PositiveScale) {s : Finset Integer}
    (g : commonHeads S (2 * D.val)) (e : inclusionDivisors g.val) (h : s) :
    rowSum S ξ D W radial v (quotientHead g.val e) e.val h.val =
      ∑ᶠ w : compatibleFactors S (2 * D.val) g.val,
        rowScalar ξ e.val w.val h.val * sourceRow data ξ v W radial D ⟨g, e, h, w⟩ := by
  unfold rowSum sourceRow unseparatedRow
  dsimp only
  rw [← head_eq g.val e]

-- Retain the divisor e along with the transformed row. The tuple
-- (r, f, k, e) determines all the original indices.
private def rowMap {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (v : ℝ) (W : SexticEnergy.Spec.weightValue)
    {Φ : ℝ → ℝ} {radial : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ) (D : PositiveScale)
    {s : Finset Integer} (hs : 0 ∉ s) :
    {i : sourceIndex S D s // sourceRow data ξ v W radial D i ≠ 0} → targetIndex S D CΦ := by
  intro i
  let g := i.val.1
  let e := i.val.2.1
  let h := i.val.2.2.1
  let w := i.val.2.2.2
  let r := quotientHead g.val e
  let f := product e.val w.val
  let k := normalizedGenerator e.val * h.val
  have hh : h.val ≠ 0 := fun hz => hs (hz ▸ h.property)
  have hfacts : RowsSpec.GoodSquarefree S r ∧ RowsSpec.GoodSquarefree S f ∧
      CoeffSpec.Coprime r f ∧ k ≠ 0 := by
    obtain ⟨r', hr', hrg, hfg, hrf, hk⟩ := SexticRegroup.rowChange data.valid g.val e.val w.val
      h.val g.property.1 w.property.1 w.property.2.1 e.property hh
    have hrr : r' = r := product_right_cancel _ (hr'.symm.trans (head_eq g.val e))
    exact ⟨hrr ▸ hrg, hfg, hrr ▸ hrf, hk⟩
  have hrg := hfacts.1
  have hfg := hfacts.2.1
  have hk := hfacts.2.2.2
  have hgq : qnorm g.val = qnorm r * qnorm e.val := by
    conv_lhs => rw [head_eq g.val e]
    exact norm_product _ _
  have hq : qnorm r * qnorm e.val * qnorm w.val ≤ 4 * D.val := by
    rw [← hgq]
    convert w.property.2.2 using 1; ring
  have hqf : qnorm f = qnorm e.val * qnorm w.val := norm_product _ _
  have hrf : qnorm r * qnorm f ≤ 4 * D.val := by rw [hqf, ← mul_assoc]; exact hq
  have hrbound := (le_mul_of_one_le_right (qnorm_pos r).le (qnorm_ge_one f)).trans hrf
  have hfbound := (le_mul_of_one_le_left (qnorm_pos f).le (qnorm_ge_one r)).trans hrf
  refine ⟨⟨asColumn hrg, hrbound⟩, ⟨asColumn hfg, hfbound⟩,
    ⟨⟨k, hk⟩, integralNorm_pos hk, unseparated_cutoff data ξ v W hΦ D r e.val w.val k i.property⟩,
    ⟨e.val, ?_⟩⟩
  change f.val ≤ e.val.val
  rw [product_val]
  exact Ideal.mul_le_left

private theorem rowMap_injective {moduli S} (data : ResidueData moduli S)
    (ξ : ResidueCharacter data) (v : ℝ) (W : SexticEnergy.Spec.weightValue)
    {Φ : ℝ → ℝ} {radial : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ) (D : PositiveScale)
    {s : Finset Integer} (hs : 0 ∉ s) :
    Function.Injective (rowMap data ξ v W hΦ D hs) := by
  intro i j h
  have he : i.val.2.1.val = j.val.2.1.val :=
    congrArg (fun t : targetIndex S D CΦ => t.2.2.2.val) h
  have hr : quotientHead i.val.1.val i.val.2.1 = quotientHead j.val.1.val j.val.2.1 :=
    congrArg (fun t : targetIndex S D CΦ => t.1.val.val.val) h
  have hf : product i.val.2.1.val i.val.2.2.2.val = product j.val.2.1.val j.val.2.2.2.val :=
    congrArg (fun t : targetIndex S D CΦ => t.2.1.val.val.val) h
  have hk : normalizedGenerator i.val.2.1.val * i.val.2.2.1.val =
      normalizedGenerator j.val.2.1.val * j.val.2.2.1.val :=
    congrArg (fun t : targetIndex S D CΦ => t.2.2.1.val.val) h
  have hg : i.val.1.val = j.val.1.val := (head_eq _ _).trans
    ((congrArg₂ product hr he).trans (head_eq _ _).symm)
  have hw : i.val.2.2.2.val = j.val.2.2.2.val :=
    product_left_cancel _ (he ▸ hf)
  have hh : i.val.2.2.1.val = j.val.2.2.1.val :=
    mul_left_cancel₀ (generator_ne_zero j.val.2.1.val) (he ▸ hk)
  apply Subtype.ext
  rcases i with ⟨⟨g₁, e₁, h₁, w₁⟩, _⟩
  rcases j with ⟨⟨g₂, e₂, h₂, w₂⟩, _⟩
  dsimp only at hg he hw hh
  obtain rfl : g₁ = g₂ := Subtype.ext hg
  obtain rfl : e₁ = e₂ := Subtype.ext he
  obtain rfl : w₁ = w₂ := Subtype.ext hw
  obtain rfl : h₁ = h₂ := Subtype.ext hh
  rfl

private theorem finite_sum_le_of_injective {A B : Type} [Finite A] [Finite B]
    (f : A → B) (hf : Function.Injective f) (a : A → ℝ) (b : B → ℝ)
    (h : ∀ i, a i ≤ b (f i)) (hb : ∀ j, 0 ≤ b j) :
    (∑ᶠ i, a i) ≤ ∑ᶠ j, b j := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum_of_injOn f hf.injOn (Finset.subset_univ _) (fun i _ => h i)
    (fun j _ _ => hb j)

private def targetWeight {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (v : ℝ) (W : SexticEnergy.Spec.weightValue) (radial : SchwartzMap ℂ ℂ)
    (D : PositiveScale) {CΦ : ℝ} (t : targetIndex S D CΦ) : ℝ :=
  let r := t.1.val
  let f := t.2.1.val
  if CoeffSpec.Coprime r.val.val f.val.val then
    qnorm r.val.val * (exactScale D r.val.val f.val.val).val *
      ‖separatedRow data ξ v W radial D r f t.2.2.1.val‖
  else 0

private theorem targetWeight_nonneg {moduli S} (data : ResidueData moduli S)
    (ξ : ResidueCharacter data) (v : ℝ) (W : SexticEnergy.Spec.weightValue)
    (radial : SchwartzMap ℂ ℂ) (D : PositiveScale) {CΦ : ℝ} (t : targetIndex S D CΦ) :
    0 ≤ targetWeight data ξ v W radial D t := by
  dsimp only [targetWeight]
  split
  · exact mul_nonneg (mul_nonneg (qnorm_pos _).le (exactScale _ _ _).property.le) (norm_nonneg _)
  · exact le_rfl

private theorem sourceWeight_eq {moduli S} (data : ResidueData moduli S)
    (ξ : ResidueCharacter data) (v : ℝ) (W : SexticEnergy.Spec.weightValue)
    {Φ : ℝ → ℝ} {radial : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ) (D : PositiveScale)
    {s : Finset Integer} (hs : 0 ∉ s)
    (i : {i : sourceIndex S D s // sourceRow data ξ v W radial D i ≠ 0}) :
    ‖sourceRow data ξ v W radial D i.val‖ =
      targetWeight data ξ v W radial D (rowMap data ξ v W hΦ D hs i) := by
  let t := rowMap data ξ v W hΦ D hs i
  have he : t.2.1.val.val.val = product i.val.2.1.val i.val.2.2.2.val := rfl
  have hcop : CoeffSpec.Coprime t.1.val.val.val t.2.1.val.val.val := by
    change CoeffSpec.Coprime (quotientHead i.val.1.val i.val.2.1) (product i.val.2.1.val i.val.2.2.2.val)
    obtain ⟨r', hr', _, _, hrf, _⟩ := SexticRegroup.rowChange data.valid i.val.1.val i.val.2.1.val
      i.val.2.2.2.val i.val.2.2.1.val i.val.1.property.1 i.val.2.2.2.property.1
      i.val.2.2.2.property.2.1 i.val.2.1.property (fun hz => hs (hz ▸ i.val.2.2.1.property))
    exact product_right_cancel _ (hr'.symm.trans (head_eq _ _)) ▸ hrf
  change _ = targetWeight data ξ v W radial D t
  rw [show sourceRow data ξ v W radial D i.val =
      unseparatedRow data ξ v W radial D t.1.val.val.val i.val.2.1.val i.val.2.2.2.val
        t.2.2.1.val.val by rfl,
    unseparated_eq data ξ v W radial D t.1.val t.2.1.val _ _ he t.2.2.1.val]
  simp only [targetWeight, ite_eq_left hcop, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (qnorm_pos t.1.val.val.val).le, abs_of_nonneg (exactScale _ _ _).property.le]

private theorem sum_source_le {moduli S} (data : ResidueData moduli S)
    (ξ : ResidueCharacter data) (v : ℝ) (W : SexticEnergy.Spec.weightValue)
    {Φ : ℝ → ℝ} {radial : SchwartzMap ℂ ℂ} {CΦ : ℝ}
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ) (D : PositiveScale)
    {s : Finset Integer} (hs : 0 ∉ s) :
    (∑ᶠ i : sourceIndex S D s, ‖sourceRow data ξ v W radial D i‖) ≤
      ∑ᶠ t : targetIndex S D CΦ, targetWeight data ξ v W radial D t := by
  rw [← show (∑ᶠ i : {i : sourceIndex S D s // sourceRow data ξ v W radial D i ≠ 0},
      ‖sourceRow data ξ v W radial D i.val‖) =
        ∑ᶠ i : sourceIndex S D s, ‖sourceRow data ξ v W radial D i‖ from
    by
      rw [sum_filter (fun i : sourceIndex S D s => sourceRow data ξ v W radial D i ≠ 0)
        (fun i => ‖sourceRow data ξ v W radial D i‖)]
      apply finsum_congr; intro i
      by_cases h : sourceRow data ξ v W radial D i = 0 <;> simp [h]]
  exact finite_sum_le_of_injective _ (rowMap_injective data ξ v W hΦ D hs) _ _
    (fun i => (sourceWeight_eq data ξ v W hΦ D hs i).le)
    (targetWeight_nonneg data ξ v W radial D)

private theorem norm_rows_le_source {moduli S} (data : ResidueData moduli S)
    (ξ : ResidueCharacter data) (v : ℝ) (W : SexticEnergy.Spec.weightValue)
    (radial : SchwartzMap ℂ ℂ) (D : PositiveScale) (s : Finset Integer) :
    (∑ᶠ g : commonHeads S (2 * D.val), ∑ᶠ e : inclusionDivisors g.val, ∑ᶠ h : s,
      ‖rowSum S ξ D W radial v (quotientHead g.val e) e.val h.val‖) ≤
      ∑ᶠ i : sourceIndex S D s, ‖sourceRow data ξ v W radial D i‖ := by
  let : Finite (commonHeads S (2 * D.val)) := (commonHeads_finite _ _).to_subtype
  let (g : commonHeads S (2 * D.val)) : Finite (inclusionDivisors g.val) :=
    (inclusionDivisors_finite _).to_subtype
  let (g : commonHeads S (2 * D.val)) : Finite (compatibleFactors S (2 * D.val) g.val) :=
    (FirstPoissonDivisors.compatibleFactors_finite _ _ _).to_subtype
  have heq : (∑ᶠ i : sourceIndex S D s, ‖sourceRow data ξ v W radial D i‖) =
      ∑ᶠ g : commonHeads S (2 * D.val), ∑ᶠ e : inclusionDivisors g.val, ∑ᶠ h : s,
        ∑ᶠ w : compatibleFactors S (2 * D.val) g.val,
          ‖sourceRow data ξ v W radial D (⟨g,e,h,w⟩ : sourceIndex S D s)‖ := by
    rw [sum_sigma (fun g p => ‖sourceRow data ξ v W radial D (⟨g,p⟩ : sourceIndex S D s)‖)]
    apply finsum_congr; intro g
    rw [sum_prod (fun (e : inclusionDivisors g.val)
        (p : s × compatibleFactors S (2 * D.val) g.val) =>
      ‖sourceRow data ξ v W radial D (⟨g,e,p.1,p.2⟩ : sourceIndex S D s)‖)]
    apply finsum_congr; intro e
    exact sum_prod (fun (h : s) (w : compatibleFactors S (2 * D.val) g.val) =>
      ‖sourceRow data ξ v W radial D (⟨g,e,h,w⟩ : sourceIndex S D s)‖)
  rw [heq]
  apply sum_mono; intro g
  apply sum_mono; intro e
  apply sum_mono; intro h
  rw [rowSum_eq_source data ξ v W radial D g e h]
  refine (sum_norm_le _).trans (sum_mono fun w => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (SexticRegroup.rowScalarBound data.valid ξ _ _ _ w.property.1)

private abbrev gain : ℝ := 1 / 6 - 1 / 300

private def reciprocalNorm {S : Set (Ideal Integer)} {Y : ℝ} (r : boundedColumns S Y) : ℝ :=
  (qnorm r.val.val.val)⁻¹

private def divisorReciprocal {S : Set (Ideal Integer)} {Y : ℝ} (f : boundedColumns S Y) : ℝ :=
  (idealDivisorCount f.val.val.val : ℝ) / qnorm f.val.val.val

private theorem target_bound {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (v : ℝ) (W : SexticEnergy.Spec.weightValue) (radial : SchwartzMap ℂ ℂ)
    (D : PositiveScale) (CΦ J δ : ℝ) (hJ : 0 < J)
    (hrow : ∀ (r f : SquarefreeGoodIdeal S), CoeffSpec.Coprime r.val.val f.val.val →
      (∑' k : rowIndexValue (4 * CΦ * (D.val / qnorm r.val.val ^ 2)),
        ‖separatedRow data ξ v W radial D r f k.val‖) ≤
        J * D.val ^ δ * SexticLocal.Spec.estimateScale D.val (qnorm r.val.val)) :
    (∑ᶠ t : targetIndex S D CΦ, targetWeight data ξ v W radial D t) ≤
      J * D.val ^ δ * D.val ^ (2 + gain) *
        (∑ᶠ r : boundedColumns S (4 * D.val), reciprocalNorm r) *
        (∑ᶠ f : boundedColumns S (4 * D.val), divisorReciprocal f) := by
  let A := boundedColumns S (4 * D.val)
  let E (f : A) := inclusionDivisors f.val.val.val
  let U (r : A) := rowIndexValue (4 * CΦ * (D.val / qnorm r.val.val.val ^ 2))
  let (f : A) : Finite (E f) := (inclusionDivisors_finite _).to_subtype
  let (r : A) : Fintype (U r) := Fintype.ofFinite _
  let (f : A) : Fintype (E f) := Fintype.ofFinite _
  let P := J * D.val ^ δ * D.val ^ (2 + gain)
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hJ.le (Real.rpow_nonneg D.property.le _)) (Real.rpow_nonneg D.property.le _)
  have hpoint (r f : A) :
      (∑ᶠ k : U r, ∑ᶠ e : E f, targetWeight data ξ v W radial D
          (⟨r,f,k,e⟩ : targetIndex S D CΦ)) ≤ P * reciprocalNorm r * divisorReciprocal f := by
    by_cases hrf : CoeffSpec.Coprime r.val.val.val f.val.val.val
    · let R := qnorm r.val.val.val
      let F := qnorm f.val.val.val
      let a := R * (exactScale D r.val.val.val f.val.val.val).val
      let τ : ℝ := Nat.card (E f)
      have hτ : τ ≤ idealDivisorCount f.val.val.val := by
        dsimp [τ, E]
        exact_mod_cast inclusionDivisors_card f.val.val.val
      have heval :
          (∑ᶠ k : U r, ∑ᶠ e : E f, targetWeight data ξ v W radial D
            (⟨r,f,k,e⟩ : targetIndex S D CΦ)) =
          τ * a * (∑' k : U r, ‖separatedRow data ξ v W radial D r.val f.val k.val‖) := by
        simp only [targetWeight, ite_eq_left hrf, finsum_eq_sum_of_fintype, tsum_fintype,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, τ, Nat.card_eq_fintype_card,
          a, R, Finset.mul_sum, mul_assoc]
      rw [heval]
      refine (mul_le_mul_of_nonneg_left (hrow r.val f.val hrf) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (qnorm_pos _).le (exactScale _ _ _).property.le))).trans ?_
      have hi : 0 ≤ a * (J * D.val ^ δ * SexticLocal.Spec.estimateScale D.val R) := by
        refine mul_nonneg (mul_nonneg (qnorm_pos _).le (exactScale _ _ _).property.le)
          (mul_nonneg (mul_nonneg hJ.le (Real.rpow_nonneg D.property.le _)) ?_)
        exact mul_nonneg (div_nonneg D.property.le (qnorm_pos _).le) (Real.rpow_nonneg D.property.le _)
      calc
        _ = τ * (a * (J * D.val ^ δ * SexticLocal.Spec.estimateScale D.val R)) := by ring
        _ ≤ (idealDivisorCount f.val.val.val : ℝ) *
            (a * (J * D.val ^ δ * SexticLocal.Spec.estimateScale D.val R)) :=
          mul_le_mul_of_nonneg_right hτ hi
        _ = _ := by
          dsimp [P, a, reciprocalNorm, divisorReciprocal, exactScale, xValue, sigmaValue,
            SexticLocal.Spec.estimateScale, R, F]
          rw [Real.rpow_add D.property, Real.rpow_two]
          field_simp [(qnorm_pos r.val.val.val).ne', (qnorm_pos f.val.val.val).ne']
          ring
    · simp only [targetWeight, ite_eq_right hrf, finsum_zero]
      exact mul_nonneg (mul_nonneg hP (inv_nonneg.mpr (qnorm_pos _).le))
        (div_nonneg (Nat.cast_nonneg _) (qnorm_pos _).le)
  calc
    _ = ∑ᶠ r : A, ∑ᶠ f : A, ∑ᶠ k : U r, ∑ᶠ e : E f,
          targetWeight data ξ v W radial D (⟨r,f,k,e⟩ : targetIndex S D CΦ) := by
      rw [sum_sigma (fun r p => targetWeight data ξ v W radial D (⟨r,p⟩ : targetIndex S D CΦ))]
      apply finsum_congr; intro r
      rw [sum_sigma (fun (f : A) (p : U r × E f) =>
        targetWeight data ξ v W radial D (⟨r,f,p⟩ : targetIndex S D CΦ))]
      apply finsum_congr; intro f
      exact sum_prod (fun (k : U r) (e : E f) =>
        targetWeight data ξ v W radial D (⟨r,f,k,e⟩ : targetIndex S D CΦ))
    _ ≤ ∑ᶠ r : A, ∑ᶠ f : A, P * reciprocalNorm r * divisorReciprocal f :=
      sum_mono fun r => sum_mono fun f => hpoint r f
    _ = _ := by
      let := Fintype.ofFinite A
      simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_mul, P]
      exact Finset.sum_comm

private theorem sum_reciprocal_bounds (S : Set (Ideal Integer)) :
    ∃ K J : ℝ, 0 < K ∧ 0 < J ∧ ∀ Y : ℝ, 1 ≤ Y →
      (∑ᶠ r : boundedColumns S Y, reciprocalNorm r) ≤ K * Real.log (2 + Y) ∧
      (∑ᶠ f : boundedColumns S Y, divisorReciprocal f) ≤ J * Real.log (2 + Y) ^ 2 := by
  obtain ⟨K, hK, hk⟩ := SexticIdealSizes.reciprocal_sum_bound
  obtain ⟨J, hJ, hj⟩ := SexticIdealSizes.divisor_reciprocal_sum_bound
  refine ⟨K, J, hK, hJ, ?_⟩
  intro Y hY
  let : Finite (idealsUpTo Y) := (ZCount.ideals_up_to_finite Y).to_subtype
  let f (r : boundedColumns S Y) : idealsUpTo Y := ⟨r.val.val.val, r.property⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun r : idealsUpTo Y => r.val) h)))
  exact ⟨(finite_sum_le_of_injective f hf _ _ (fun _ => le_rfl)
      (fun r => inv_nonneg.mpr (qnorm_pos r.val).le)).trans (hk Y hY),
    (finite_sum_le_of_injective f hf _ _ (fun _ => le_rfl)
      (fun r => div_nonneg (Nat.cast_nonneg _) (qnorm_pos r.val).le)).trans (hj Y hY)⟩

private theorem log_loss (D : PositiveScale) (hD : 2 ≤ D.val) {η : ℝ} (hη : 0 < η) :
    Real.log (2 + 4 * D.val) ≤ (5 : ℝ) ^ η / η * D.val ^ η := by
  calc
    _ ≤ (2 + 4 * D.val) ^ η / η := Real.log_le_rpow_div (by positivity) hη
    _ ≤ (5 * D.val) ^ η / η := by gcongr; linarith
    _ = _ := by rw [Real.mul_rpow (by norm_num) D.property.le]; ring

-- The reciprocal sums cost three powers of a logarithm. All four
-- moving-scale losses, including the row estimate, use ε / 4.
private theorem character_row_bound
    (restricted : SexticRestrictedRow.Spec.restrictedEstimate)
    {moduli S} (data : ResidueData moduli S) (ξ : ResidueCharacter data)
    (v : ℝ) (Φ : ℝ → ℝ) (radial : SchwartzMap ℂ ℂ) (CΦ : ℝ)
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ) (B : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : PositiveScale) (W : SexticEnergy.Spec.weightValue) (s : Finset Integer),
        2 ≤ D.val → SexticEnergy.Spec.weightBoundsValue B W → 0 ∉ s →
        (∑ᶠ g : commonHeads S (2 * D.val), ∑ᶠ e : inclusionDivisors g.val, ∑ᶠ h : s,
          ‖rowSum S ξ D W radial v (quotientHead g.val e) e.val h.val‖) ≤
          C * D.val ^ ε * D.val ^ (2 + gain) := by
  let η := ε / 4
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨J, hJ, hj⟩ := separated_rows_bound restricted data ξ v Φ radial CΦ hΦ B hη
  obtain ⟨K, L, hK, hL, hkl⟩ := sum_reciprocal_bounds S
  let T := (5 : ℝ) ^ η / η
  have hT : 0 < T := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hη
  refine ⟨J * K * L * T ^ 3, by positivity, ?_⟩
  intro D W s hD hW hs
  let Y := 4 * D.val
  let A := boundedColumns S Y
  have hY : 1 ≤ Y := by dsimp [Y]; linarith
  have hlog : 0 ≤ Real.log (2 + Y) := Real.log_nonneg (by linarith)
  have hDeta : 0 ≤ D.val ^ η := Real.rpow_nonneg D.property.le _
  have hDP : 0 ≤ D.val ^ (2 + gain) := Real.rpow_nonneg D.property.le _
  have hlogle := log_loss D hD hη
  have hK' := (hkl Y hY).1.trans (mul_le_mul_of_nonneg_left hlogle hK.le)
  have hL' := (hkl Y hY).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hlog hlogle 2) hL.le)
  have hsum : 0 ≤ ∑ᶠ r : A, reciprocalNorm r := by
    let := Fintype.ofFinite A
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg fun r _ => inv_nonneg.mpr (qnorm_pos _).le
  have hsumF : 0 ≤ ∑ᶠ f : A, divisorReciprocal f := by
    let := Fintype.ofFinite A
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg fun f _ => div_nonneg (Nat.cast_nonneg _) (qnorm_pos _).le
  refine (norm_rows_le_source data ξ v W radial D s).trans
    ((sum_source_le data ξ v W hΦ D hs).trans ((target_bound data ξ v W radial D CΦ J η hJ
      (hj D W hD hW)).trans ?_))
  calc
    _ ≤ J * D.val ^ η * D.val ^ (2 + gain) *
          (K * (T * D.val ^ η)) * (L * (T * D.val ^ η) ^ 2) := by
      gcongr
    _ = (J * K * L * T ^ 3) * (D.val ^ η) ^ 4 * D.val ^ (2 + gain) := by ring
    _ = _ := by
      have hp : (D.val ^ η) ^ (4 : ℕ) = D.val ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul D.property.le]
        congr 1
        dsimp [η]
        ring
      rw [hp]

/-- Conditional energy bound from the restricted local row estimate. -/
theorem upper_bound_conditional
    (restricted : SexticRestrictedRow.Spec.restrictedEstimate) : Spec.upperBound := by
  intro q _ ψ hψ v Φ radial CΦ hΦ B ε hε
  have hv : ValidExclusions (moduli ψ) (exclusions ψ) := SexticNormCharacter.valid_exclusions ψ
  obtain ⟨M, hM, hm⟩ := ZFixed.modulus (moduli ψ) (exclusions ψ) hv
  let data : ResidueData (moduli ψ) (exclusions ψ) := ⟨M, hm, hv, hM⟩
  have hrep := ZFixed.representatives (moduli ψ) (exclusions ψ) M hm hv hM
  let : Finite (PrimaryResidues M hm) := hrep.1
  let : Finite (ResidueCharacter data) :=
    (AddChar.linearIndependent (Additive (PrimaryResidues M hm)) ℂ).finite
  obtain ⟨c, hc, hregroup⟩ := SexticRegroup.exchangeRegroup ψ hψ M hm hM
  obtain ⟨J, hJ, hzero⟩ := SexticExchange.zero_frequency_bound ψ v Φ radial CΦ hΦ B
  choose K hK hrows using fun ξ : ResidueCharacter data =>
    character_row_bound restricted data ξ v Φ radial CΦ hΦ B hε
  let Ktotal := ∑ᶠ ξ, K ξ
  have hKt : 0 ≤ Ktotal := by
    let := Fintype.ofFinite (ResidueCharacter data)
    dsimp only [Ktotal]
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg fun ξ _ => (hK ξ).le
  refine ⟨J + Ktotal, by positivity, ?_⟩
  intro W D hW hD
  let s := frequencySet ψ D hΦ
  have hs : 0 ∉ s := by simp [s, frequencySet]
  let : Finite (Pairs ψ D) := finitePairs _ _
  let : Finite (commonHeads (exclusions ψ) (2 * D.val)) := (commonHeads_finite _ _).to_subtype
  let (g : commonHeads (exclusions ψ) (2 * D.val)) : Finite (inclusionDivisors g.val) :=
    (inclusionDivisors_finite _).to_subtype
  let F₀ := ∑ᶠ p : Pairs ψ D, block ψ v W D (M := M) (hm := hm) radial (fun F => F 0) p
  let F₁ := ∑ᶠ p : Pairs ψ D, block ψ v W D (M := M) (hm := hm) radial
    (fun F => ∑' h, if h = 0 then 0 else F h) p
  have hsplit : (SexticEnergy.Spec.energyValue ψ v W Φ D : ℂ) = F₀ + F₁ := by
    rw [SexticExchange.energy_expansion ψ hψ v W D Φ radial CΦ hD hΦ M hm hM]
    simp_rw [SexticExchange.block_split ψ v W D hΦ M hm]
    let := Fintype.ofFinite (Pairs ψ D)
    simp only [F₀, F₁, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  have hF₀ : ‖F₀‖ ≤ J * D.val ^ 2 := hzero W D hW hD M hm hM
  have hF₁ : ‖F₁‖ ≤ Ktotal * D.val ^ ε * D.val ^ (2 + gain) := by
    have heq := nonzero_regrouped ψ D v W hΦ data c hregroup
    change F₁ = _ at heq
    rw [heq]
    let G := commonHeads (exclusions ψ) (2 * D.val)
    let Q (g : G) (e : inclusionDivisors g.val) (h : s) (ξ : ResidueCharacter data) :=
      ‖rowSum (exclusions ψ) ξ D W radial v (quotientHead g.val e) e.val h.val‖
    calc
      _ ≤ ∑ᶠ g : G, ∑ᶠ e : inclusionDivisors g.val, ∑ᶠ h : s,
            ∑ᶠ ξ : ResidueCharacter data, Q g e h ξ := by
        refine (sum_norm_le _).trans (sum_mono fun g => ?_)
        refine (sum_norm_le _).trans (sum_mono fun e => ?_)
        refine (sum_norm_le _).trans (sum_mono fun h => ?_)
        refine (sum_norm_le _).trans (sum_mono fun ξ => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc ξ)
      _ = ∑ᶠ ξ : ResidueCharacter data, ∑ᶠ g : G, ∑ᶠ e : inclusionDivisors g.val,
            ∑ᶠ h : s, Q g e h ξ := by
        calc
          _ = ∑ᶠ g : G, ∑ᶠ e : inclusionDivisors g.val, ∑ᶠ ξ : ResidueCharacter data,
                ∑ᶠ h : s, Q g e h ξ :=
            finsum_congr fun g => finsum_congr fun e => sum_swap _
          _ = ∑ᶠ g : G, ∑ᶠ ξ : ResidueCharacter data, ∑ᶠ e : inclusionDivisors g.val,
                ∑ᶠ h : s, Q g e h ξ := finsum_congr fun g => sum_swap _
          _ = _ := sum_swap _
      _ ≤ ∑ᶠ ξ : ResidueCharacter data, K ξ * D.val ^ ε * D.val ^ (2 + gain) :=
        sum_mono fun ξ => hrows ξ D W s hD hW hs
      _ = _ := by
        let := Fintype.ofFinite (ResidueCharacter data)
        simp only [Ktotal, finsum_eq_sum_of_fintype, Finset.sum_mul]
  have henergy : SexticEnergy.Spec.energyValue ψ v W Φ D ≤ ‖F₀ + F₁‖ := by
    simpa only [← hsplit, Complex.ofReal_re] using Complex.re_le_norm (F₀ + F₁)
  have hεD : 1 ≤ D.val ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hD2 : 0 ≤ D.val ^ 2 := sq_nonneg _
  have hDp : 0 ≤ D.val ^ (2 + gain) := Real.rpow_nonneg D.property.le _
  rw [show (2 + 1 / 6 - 1 / 300 : ℝ) = 2 + gain by unfold gain; ring]
  calc
    _ ≤ ‖F₀‖ + ‖F₁‖ := henergy.trans (norm_add_le _ _)
    _ ≤ J * D.val ^ 2 + Ktotal * D.val ^ ε * D.val ^ (2 + gain) := add_le_add hF₀ hF₁
    _ ≤ J * D.val ^ ε * D.val ^ 2 + Ktotal * D.val ^ ε * D.val ^ (2 + gain) := by
      exact add_le_add (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hJ.le hεD) hD2) le_rfl
    _ ≤ _ := by
      simp only [add_mul, mul_add]
      nlinarith only [mul_nonneg (mul_nonneg hJ.le (zero_le_one.trans hεD)) hDp,
        mul_nonneg (mul_nonneg hKt (zero_le_one.trans hεD)) hD2]

end

end OrdinaryV89.SexticUpperEnergy

theorem _root_.«OrdinaryV89».«SexticUpperEnergy».«upper_bound» : _root_.«OrdinaryV89».«SexticUpperEnergy».«Spec».«upperBound» :=
  @_root_.«OrdinaryV89».«SexticUpperEnergy».«upper_bound_conditional» (@_root_.«OrdinaryV89».«SexticRestrictedRow».«restricted_estimate»)
