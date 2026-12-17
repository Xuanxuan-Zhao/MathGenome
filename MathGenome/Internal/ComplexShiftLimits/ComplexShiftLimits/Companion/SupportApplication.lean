import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.SupportApplication
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ColumnSupport
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ColumnDerivatives
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CommonColumns
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ReduceZ
import Batteries.Tactic.OpenPrivate

namespace ComplexShiftLimits.Companion.SupportApplication

open Set LocalUniformity.Eisenstein SeparationSpec SupportApplicationSpec
open ColumnSupportSpec (windowColumns)
open FirstPoissonGroupedSpec (columnPoint columnFactorValue dualImage rowParameter independentColumnSum)
open SecondPoissonSpec (q qElement multiplier kernel)
open Specs.ComplexShiftLimits.Companion.BoxCoefficients (Kernel partialIn derivativeBound mixed)
open scoped ContDiff
open private smoothRows_star from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoisson

noncomputable section

open Classical

/-- Encode a nonnegative row weight on both copies of a column sum. -/
private def weightedColumns {ι β : Type} (weight : ι → ℝ) (p : ι → β → ℂ)
    (h : ι) (n : β) : ℂ :=
  (Real.sqrt (weight h) : ℂ) * p h n

/-- Tag columns by their row so that different scales can use a single
finite sampling family. The tag changes neither the multiplier nor the test. -/
private def taggedColumns {ι : Type} (p : ι → NonzeroIdeal → ℂ)
    (i : ι) (x : Σ _ : ι, NonzeroIdeal) : ℂ :=
  if x.1 = i then p i x.2 else 0

private abbrev toPlane : (ℝ × ℝ) →L[ℝ] Joint ℝ ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap

/-- Adjoin copies of one coordinate direction to a multilinear derivative. -/
private theorem iterate_partial {n : ℕ} {K : Kernel}
    (hK : ContDiff ℝ (n : ℕ∞) K) (v : ℝ × ℝ) (hdir : ‖toPlane v‖ ≤ 1)
    (p q : ℕ) (hpq : p + q ≤ n) (w : Fin q → ℝ × ℝ)
    (hw : ∀ i, ‖toPlane (w i)‖ ≤ 1) :
    ∃ w' : Fin (p + q) → ℝ × ℝ, (∀ i, ‖toPlane (w' i)‖ ≤ 1) ∧
      (partialIn v)^[p] (fun z => iteratedFDeriv ℝ q K z w) =
        fun z => iteratedFDeriv ℝ (p + q) K z w' := by
  induction p with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨w, hw, rfl⟩
  | succ p ih =>
    obtain ⟨d, hd, he⟩ := ih (by omega)
    have hs : p + 1 + q = p + q + 1 := by omega
    rw [hs]
    refine ⟨Fin.cons v d, Fin.cases hdir hd, ?_⟩
    rw [Function.iterate_succ_apply', he]
    funext z
    have hdif : DifferentiableAt ℝ (iteratedFDeriv ℝ (p + q) K) z := by
      apply (hK.differentiable_iteratedFDeriv ?_).differentiableAt
      exact_mod_cast (show p + q < n by omega)
    simpa [partialIn] using
      (hdif.iteratedFDeriv_succ_apply_left' (m := Fin.cons v d)).symm

private theorem box_data {j : ℕ} {K : Joint ℝ ℝ → ℂ} {B c d a b : ℝ}
    (hk : HasCjBound (2 * j + 4) univ K B)
    (hs : tsupport K ⊆ ColumnSupportSpec.box c d) :
    ContDiff ℝ (↑(2 * j + 4 : ℕ)) (K ∘ toPlane) ∧
      Function.support (K ∘ toPlane) ⊆ Icc c d ×ˢ Icc c d ∧
      derivativeBound a b B j (K ∘ toPlane) := by
  have hK : ContDiff ℝ (↑(2 * j + 4 : ℕ)) K :=
    contDiff_iff_contDiffAt.mpr fun z => (hk z trivial).1
  have hc := hK.comp toPlane.contDiff
  refine ⟨hc, fun z hz => hs (subset_closure hz), ?_⟩
  intro p q hpq z _
  have h₁ : ‖toPlane (1, 0)‖ ≤ 1 := by
    change ‖WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))‖ ≤ 1
    simp
  have h₂ : ‖toPlane (0, 1)‖ ≤ 1 := by
    change ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))‖ ≤ 1
    simp
  obtain ⟨v, hv, he⟩ := iterate_partial hc (1, 0) h₁ p 0 (by omega) Fin.elim0
    (fun i => i.elim0)
  simp only [Nat.add_zero, iteratedFDeriv_zero_apply] at he
  obtain ⟨w, hw, he'⟩ := iterate_partial hc (0, 1) h₂ q p (by omega) v hv
  rw [mixed, he, he']
  change ‖iteratedFDeriv ℝ (q + p) (K ∘ toPlane) z w‖ ≤ B
  rw [toPlane.iteratedFDeriv_comp_right hK z (by exact_mod_cast (show q + p ≤ 2 * j + 4 by omega)),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let D := iteratedFDeriv ℝ (q + p) K (toPlane z)
  have hD := (hk (toPlane z) trivial).2 (q + p) (by omega)
  exact (D.le_opNorm_mul_prod_of_le (fun i => hw i)).trans (by simpa [D] using hD)

private theorem column_finsum {s : Set NonzeroIdeal} {cols : Finset NonzeroIdeal}
    (hcols : (↑cols : Set NonzeroIdeal) = s) (f : NonzeroIdeal → ℂ) :
    (∑ᶠ n : s, f n.val) = ∑ n ∈ cols, f n := by
  subst s
  rw [finsum_set_coe_eq_finsum_mem, finsum_mem_eq_finite_toFinset_sum _ cols.finite_toSet]
  simp

private theorem double_column_finsum {s : Set NonzeroIdeal} {cols : Finset NonzeroIdeal}
    (hcols : (↑cols : Set NonzeroIdeal) = s) (f : NonzeroIdeal → NonzeroIdeal → ℂ) :
    (∑ᶠ x : s, ∑ᶠ y : s, f x.val y.val) = ∑ x ∈ cols, ∑ y ∈ cols, f x y := by
  exact (column_finsum hcols (fun x => ∑ᶠ y : s, f x y.val)).trans
    (Finset.sum_congr rfl fun x _ => column_finsum hcols (f x))

private theorem weighted_norm {ι β : Type} (weight : ι → ℝ)
    (p : ι → β → ℂ) (i : ι) (hi : 0 ≤ weight i)
    (cols : Finset β) (K : β → β → ℂ) :
    ‖∑ x ∈ cols, ∑ y ∈ cols,
        weightedColumns weight p i x * star (weightedColumns weight p i y) * K x y‖ =
      weight i * ‖∑ x ∈ cols, ∑ y ∈ cols, p i x * star (p i y) * K x y‖ := by
  have he (x y : β) :
      weightedColumns weight p i x * star (weightedColumns weight p i y) * K x y =
        (weight i : ℂ) * (p i x * star (p i y) * K x y) := by
    simp only [weightedColumns, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [show (weight i : ℂ) = (Real.sqrt (weight i) : ℂ) * (Real.sqrt (weight i) : ℂ) by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hi]]
    ring
  simp only [he, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hi]

private theorem weighted_row_norm_sq {ι β : Type} (rows : Finset ι) (cols : Finset β)
    (weight : ι → ℝ) (p : ι → β → ℂ) (point : β → ℝ) (V : ℝ → ℂ)
    (hw : ∀ i ∈ rows, 0 ≤ weight i) :
    rowNorm rows (columnSum cols (weightedColumns weight p) point V) ^ 2 =
      ∑ i ∈ rows, weight i * ‖columnSum cols p point V i‖ ^ 2 := by
  rw [rowNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro i hi
  have hsum : columnSum cols (weightedColumns weight p) point V i =
      (Real.sqrt (weight i) : ℂ) * columnSum cols p point V i := by
    simp only [columnSum, weightedColumns, Finset.mul_sum, mul_assoc]
  rw [hsum, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hw i hi)]

private theorem separate_block (a b c d : ℝ) (hac : a < c) (hcd : c ≤ d)
    (hdb : d < b) (j : ℕ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ {ι β : Type} (rows : Finset ι) (cols : Finset β)
        (p : ι → β → ℂ) (point : β → ℝ)
        (K : ι → Joint ℝ ℝ → ℂ) (weight : ι → ℝ) (B T : ℝ),
        0 ≤ B → (∀ i ∈ rows, 0 ≤ weight i) →
        (∀ i ∈ rows, HasCjBound (2 * j + 4) univ (K i) B ∧
          tsupport (K i) ⊆ ColumnSupportSpec.box c d) →
        SmoothRows (Specs.ComplexShiftLimits.Companion.CommonColumns.window a b c d hac hdb)
          j rows cols (weightedColumns weight p) point T →
        (∑ i ∈ rows, weight i * ‖∑ x ∈ cols, ∑ y ∈ cols,
          p i x * star (p i y) * K i (join (point x) (point y))‖) ≤ K₀ * B * T ^ 2 := by
  obtain ⟨K₀, hK₀, hbil⟩ := CommonColumns.bilinear a b c d hac hcd hdb j
  refine ⟨K₀, hK₀, ?_⟩
  intro ι β rows cols p point K weight B T hB hw hK hrows
  have hb := hbil rows cols cols (weightedColumns weight p)
    (fun i n => star (weightedColumns weight p i n)) point point (fun i => K i ∘ toPlane)
    B T T hB (fun i hi => box_data (hK i hi).1 (hK i hi).2) hrows (smoothRows_star hrows)
  rw [pow_two, ← mul_assoc]
  refine le_trans (le_of_eq ?_) hb
  apply Finset.sum_congr rfl
  intro i hi
  exact (weighted_norm weight p i (hw i hi) cols
    (fun x y => K i (join (point x) (point y)))).symm

private theorem norm_nonneg_q (n : NonzeroIdeal) : 0 < (idealNorm n : ℝ) := by
  exact_mod_cast ZCount.ideal_norm_pos n

theorem finite_columns : finiteColumnsStatement := by
  intro S l u X hX
  exact (ZCount.ideals_up_to_finite (u * X)).subset fun n hn =>
    (div_le_iff₀ hX).mp hn.2.2

open Classical in
private theorem sum_tagged {ι : Type} (rows : Finset ι) (cols : ι → Finset NonzeroIdeal)
    {i : ι} (hi : i ∈ rows) (p : ι → NonzeroIdeal → ℂ)
    (f : (Σ _ : ι, NonzeroIdeal) → ℂ) :
    (∑ x ∈ rows.sigma cols, taggedColumns p i x * f x) =
      ∑ x ∈ cols i, p i x * f ⟨i,x⟩ := by
  rw [Finset.sum_sigma]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [taggedColumns]
  · intro h _ hne
    simp [taggedColumns, hne]

private theorem first_bound (I : CompactRatios) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3)
    (Φ : ℝ → ℝ) (g : SchwartzMap ℂ ℂ) (CΦ : ℝ)
    (hΦ : FirstPoissonSpec.BandlimitedMajorant Φ g CΦ) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ firstEstimate I S M hm g m K := by
  let j := 2 * m + 4
  have hj : 2 * j + 4 = 4 * m + 12 := by dsimp [j]; omega
  obtain ⟨Kd, hKd, hderiv, _⟩ := ColumnDerivatives.kernelBounds I Φ g CΦ hΦ (2 * j + 4)
  obtain ⟨Ks, hKs, hsep⟩ := separate_block (I.lower / 2) (2 * I.upper) I.lower I.upper
    (by linarith [I.lower_pos]) I.lower_le_upper
    (by linarith [I.lower_pos, I.lower_le_upper]) j
  refine ⟨Ks * Kd, mul_pos hKs hKd, ?_⟩
  intro ξ W B H L ι rows C t d f h weight T hH hL hW hsW hB hWb hw
  dsimp only
  intro cols hcols hT htests
  let point (x : Σ _ : ι, NonzeroIdeal) := columnPoint L (C x.1,t x.1) x.2
  let p i := columnFactorValue ξ (C i) (t i) (d i) (dualImage (f i,h i))
  let K i := ColumnKernelsSpec.firstKernelValue g W (rowParameter H L (C i) (d i) (h i))
  have hK (i : ι) : HasCjBound (2 * j + 4) univ (K i) (Kd * B ^ 2) := by
    have hA : 0 ≤ rowParameter H L (C i) (d i) (h i) := by
      unfold rowParameter PairSpec.integralNorm normSquared
      have hC := norm_nonneg_q (C i)
      have hd := norm_nonneg_q (d i)
      positivity
    exact hderiv _ hA W B hW hsW hB (hj.symm ▸ hWb)
  have hrows : SmoothRows (ColumnKernelsSpec.firstWindowValue I) j rows (rows.sigma cols)
      (weightedColumns weight (taggedColumns p)) point (Real.sqrt T) := by
    refine ⟨Real.sqrt_nonneg _, fun V hV hVs hVb => ?_⟩
    apply (Real.le_sqrt (Real.sqrt_nonneg _) hT).mpr
    change rowNorm rows (columnSum (rows.sigma cols) (weightedColumns weight (taggedColumns p)) point V) ^ 2 ≤ T
    rw [weighted_row_norm_sq rows _ weight (taggedColumns p) point V hw]
    refine le_trans (le_of_eq ?_) (htests V hV hVs hVb)
    apply Finset.sum_congr rfl
    intro i hi
    congr 3
    exact sum_tagged rows cols hi p (fun x => V (point x))
  have hb := hsep rows (rows.sigma cols) (taggedColumns p) point K weight (Kd * B ^ 2) (Real.sqrt T)
    (by positivity) hw (fun i _ => ⟨hK i, (ColumnSupport.first_support I g W _ hsW).1⟩) hrows
  rw [Real.sq_sqrt hT] at hb
  rw [mul_assoc Ks Kd (B ^ 2)]
  refine le_trans (le_of_eq ?_) hb
  apply Finset.sum_congr rfl
  intro i hi
  congr 2
  have he := ColumnSupport.first_sum I S ξ W g H L (C i) (t i) (d i) (f i) (h i) hsW hL
  dsimp only at he
  rw [he, double_column_finsum (hcols i hi) (fun x y => p i x * star (p i y) *
    K i (join (point ⟨i,x⟩) (point ⟨i,y⟩)))]
  symm
  calc
    _ = ∑ x ∈ rows.sigma cols, taggedColumns p i x *
        ∑ y ∈ rows.sigma cols, star (taggedColumns p i y) * K i (join (point x) (point y)) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [sum_tagged rows cols hi p]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_sigma, Finset.sum_eq_single_of_mem i hi]
      · simp [taggedColumns, Finset.mul_sum, mul_assoc]
      · intro y _ hy
        simp [taggedColumns, hy]

private theorem second_bound (I : CompactRatios) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3)
    (Φ : ℝ → ℝ) (g : SchwartzMap ℂ ℂ) (CΦ : ℝ)
    (hΦ : FirstPoissonSpec.BandlimitedMajorant Φ g CΦ) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ secondEstimate I S M hm g m K := by
  obtain ⟨Kd, hKd, _, hderiv⟩ := ColumnDerivatives.kernelBounds I Φ g CΦ hΦ (2 * m + 4)
  obtain ⟨Ks, hKs, hsep⟩ := separate_block (I.lower / 16) (4 * I.upper)
    (I.lower / 8) (2 * I.upper) (by linarith [I.lower_pos])
    (by linarith [I.lower_pos, I.lower_le_upper])
    (by linarith [I.lower_pos, I.lower_le_upper]) m
  refine ⟨Ks * Kd, mul_pos hKs hKd, ?_⟩
  intro ξ U B cI totalScale F H L X ι rows r f' k weight T
    hcI htotal hF hH hL hX hU hsU hB hUb hw
  dsimp only
  intro hscale cols hcols hT htests
  let X₀ i := L / (q (r i) * q (f' i))
  let point n := q n / X
  let p i := multiplier ξ (r i) (f' i) (k i)
  let A i := cI * totalScale * F * qElement (k i) * q (r i) ^ 2 / (H * L)
  let K i := ColumnKernelsSpec.secondKernelValue g U (A i) (X / X₀ i)
  have hK (i : ι) (hi : i ∈ rows) : HasCjBound (2 * m + 4) univ (K i) (Kd * B ^ 2) := by
    have hA : 0 ≤ A i := by
      simp only [A, qElement, PairSpec.integralNorm, normSquared]
      positivity
    exact hderiv _ hA _ (hscale i hi) U B hU hsU hB hUb
  have hrows : SmoothRows (ColumnKernelsSpec.secondWindowValue I) m rows cols
      (weightedColumns weight p) point (Real.sqrt T) := by
    refine ⟨Real.sqrt_nonneg _, fun V hV hVs hVb => ?_⟩
    apply (Real.le_sqrt (Real.sqrt_nonneg _) hT).mpr
    change rowNorm rows (columnSum cols (weightedColumns weight p) point V) ^ 2 ≤ T
    rw [weighted_row_norm_sq rows cols weight p point V hw]
    exact htests V hV hVs hVb
  have hb := hsep rows cols p point K weight (Kd * B ^ 2) (Real.sqrt T) (by positivity) hw
    (fun i hi => ⟨hK i hi, (ColumnSupport.second_support I g U (A i) (X / X₀ i) hsU
      (hscale i hi).1 (hscale i hi).2).1⟩) hrows
  rw [Real.sq_sqrt hT] at hb
  rw [mul_assoc Ks Kd (B ^ 2)]
  refine le_trans (le_of_eq ?_) hb
  apply Finset.sum_congr rfl
  intro i hi
  congr 2
  have he := ColumnSupport.second_sum I S ξ g U cI totalScale F H L X (r i) (f' i) (k i) hsU hL hX
  dsimp only at he
  rw [he (hscale i hi).1 (hscale i hi).2]
  exact double_column_finsum hcols (fun x y => p i x * star (p i y) *
    K i (join (point x) (point y)))

theorem estimates : estimatesStatement := by
  intro I moduli S M hm hS hM
  refine ⟨ColumnSupport.finite_characters moduli S M hm hS hM, ?_⟩
  intro Φ g CΦ hΦ m
  obtain ⟨K₁, h₁, hfirst⟩ := first_bound I S M hm Φ g CΦ hΦ m
  obtain ⟨K₂, h₂, hsecond⟩ := second_bound I S M hm Φ g CΦ hΦ m
  exact ⟨K₁, K₂, h₁, h₂, hfirst, hsecond⟩

theorem shorter_energy : shorterEnergyStatement := by
  intro I moduli S M hm hS hM m H L F totalScale hH hL hF hT ξ W H' X' F' hp hW hb
  exact le_csSup (ReduceZ.shorterEnergies_bddAbove (hm := hm) hS hM I m H L F totalScale
    hH hL hF hT) ⟨ξ, W, H', X', F', hp, hW, hb, rfl⟩

end
end ComplexShiftLimits.Companion.SupportApplication
