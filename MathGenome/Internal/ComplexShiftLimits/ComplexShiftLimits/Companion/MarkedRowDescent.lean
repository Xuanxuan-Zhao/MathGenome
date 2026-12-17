import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.MarkedRowDescent
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.MarkedCorner
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ProjectedWindows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRowDescent
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace ComplexShiftLimits.Companion.MarkedRowDescent

open OrdinaryV89
open OrdinaryV89.AffineRecords (Factors PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineFieldsSpec (shiftAt)
open OrdinaryV89.CodingModelSpec (Cutoff)
open OrdinaryV89.AffineRowDescentSpec (rowLength rowPhase dividedCutoff)
open TwoScaleDataSpec (AdmissibleB smallPrimes Sample law cutoff)
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position conjugateAt)
open ArrayProjectionSpec (shiftedProjectedReading shiftedReading projectedReading)

open private shiftAt_add prefix_ac prefix_shift
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private norm_conjugateAt
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
open private divides_iff_mod shift_dilate measurable_phase smallPrimeBounds prefix_domination
  integrable_gowers_power average_of_conditional_bounds power_mean
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRowDescent
open private shifted projected_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ProjectedWindows

noncomputable section

abbrev markedMean := @MarkedRowDescentSpec.markedMean

variable {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (j : Fin k)

private def rowNorm (P r : ℕ+) (a : ℕ) (y : PositiveRecord k) : ℝ :=
  let α := rowPhase r (A.prefixModel.z y) a
  blockGowers k (rowLength P r α) (fun i =>
    shiftedProjectedReading e A j ((a : ℤ) + α.val + (r.val : ℤ) * i) y)

private theorem projected_properties (t : Cutoff) :
    (∀ i, AEMeasurable (shiftedProjectedReading e A j i) (A.prefixModel.M t)) ∧
    ∀ᵐ y ∂A.prefixModel.M t, ∀ i, ‖shiftedProjectedReading e A j i y‖ ≤ 1 :=
  shifted A t (projected_measurable e A j)
    (ArrayResponse.projectedReading_properties e A j).2.1

private theorem row_integrable (hk : 2 ≤ k) (P r : ℕ+) (a : ℕ) :
    Integrable (rowNorm e A j P r a) (A.prefixModel.M (cutoff P)) := by
  classical
  let μ := A.prefixModel.M (cutoff P)
  let _ := A.prefixModel.probability (cutoff P)
  obtain ⟨hm, hb⟩ := projected_properties e A j (cutoff P)
  let phase (y : PositiveRecord k) := rowPhase r (A.prefixModel.z y) a
  let F (α : Fin r.val) (y : PositiveRecord k) :=
    blockGowers k (rowLength P r α) (fun i =>
      shiftedProjectedReading e A j ((a : ℤ) + α.val + (r.val : ℤ) * i) y)
  have hF (α : Fin r.val) : Integrable (F α) μ := by
    simpa only [pow_one] using integrable_gowers_power (n := rowLength P r α) (d := 1)
      (show 0 < k by omega) (fun i => hm ((a : ℤ) + α.val + (r.val : ℤ) * i))
      (hb.mono fun _ h i => h ((a : ℤ) + α.val + (r.val : ℤ) * i))
  have hr : rowNorm e A j P r a = fun y =>
      ∑ α : Fin r.val, (phase ⁻¹' {α}).indicator (F α) y := by
    funext y
    rw [Finset.sum_eq_single (phase y)]
    · simp [rowNorm, phase, F]
    · intro α _ h
      simp [Set.indicator, Ne.symm h]
    · simp
  rw [hr]
  exact integrable_finsetSum _ fun α _ =>
    (hF α).indicator (measurable_phase A r a (measurableSet_singleton α))

/-- The common shift and dilation carry the decoded projected row to the initial word. -/
private theorem conditional_row (P r : ℕ+) (a : ℕ) (α : Fin r.val) :
    ∀ᵐ x ∂A.prefixModel.M (dividedCutoff P r), ∀ i : ℤ,
      shiftedProjectedReading e A j ((a : ℤ) + α.val + (r.val : ℤ) * i)
        (shiftAt A (-((a : ℤ) + α.val)) (A.prefixModel.D r x)) =
      shiftedProjectedReading e A j i x := by
  have hD := (ArrayResponse.projectedReading_properties e A j).2.2 r
  refine ae_all_iff.mpr fun i => ?_
  have h := (AffineReference.shift_nonsingular A i).quasiMeasurePreserving.ae hD
  filter_upwards [(prefix_ac A (dividedCutoff P r)).ae_le h] with x hx
  change projectedReading e A j (shiftAt A _ (shiftAt A _ (A.prefixModel.D r x))) =
    projectedReading e A j (shiftAt A i x)
  rw [shiftAt_add, show (a : ℤ) + α.val + (r.val : ℤ) * i + -((a : ℤ) + α.val) =
    (r.val : ℤ) * i by ring, shift_dilate]
  exact hx

private theorem integral_conditional_row (hk : 2 ≤ k) (P r : ℕ+) (a : ℕ) (α : Fin r.val) :
    (∫ y, rowNorm e A j P r a y
      ∂cond (A.prefixModel.M (cutoff P)) {y | rowPhase r (A.prefixModel.z y) a = α}) =
    ∫ x, blockGowers k (rowLength P r α) (fun i => shiftedProjectedReading e A j i x)
      ∂A.prefixModel.M (dividedCutoff P r) := by
  let μ := A.prefixModel.M (cutoff P)
  let E := {y | rowPhase r (A.prefixModel.z y) a = α}
  let f := shiftAt A (-((a : ℤ) + α.val)) ∘ A.prefixModel.D r
  have hp : MeasurePreserving f (A.prefixModel.M (dividedCutoff P r)) (cond μ E) :=
    ⟨(prefix_shift A (cutoff P) _).measurable.comp (A.prefixModel.measurable_D r),
      AffineRowDescent.conditionalPhaseLaw A P r a α⟩
  have hac : cond μ E ≪ μ := (Measure.AbsolutelyContinuous.rfl.smul_left _).trans
    (Measure.restrict_le_self.absolutelyContinuous)
  have hi := (row_integrable e A j hk P r a).aestronglyMeasurable.mono_ac hac
  change (∫ y, rowNorm e A j P r a y ∂cond μ E) = _
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hi)]
  have hphase : ∀ᵐ x ∂A.prefixModel.M (dividedCutoff P r), f x ∈ E :=
    hp.quasiMeasurePreserving.ae (ae_cond_mem (measurable_phase A r a (measurableSet_singleton α)))
  apply integral_congr_ae
  filter_upwards [hphase, conditional_row e A j P r a α] with x hx hrow
  change rowPhase r (A.prefixModel.z (f x)) a = α at hx
  simp only [rowNorm, hx]
  exact congrArg (blockGowers k (rowLength P r α)) (funext hrow)

private theorem marked_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (j : Fin k)
        (P r : ℕ+) (_hr : r.val ≤ P.val) (a : ℕ) (y : PositiveRecord k) (G : IntegerSequence),
        (∀ i, 0 ≤ i → i < (P.val : ℤ) →
          ‖shiftedProjectedReading e A j ((a : ℤ) + i) y‖ ≤ 1) →
        (∀ i, 0 ≤ i → i < (P.val : ℤ) → ‖G i‖ ≤ 1) →
        ‖markedMean e A j P r a y G‖ ≤ C * rowNorm e A j P r a y := by
  obtain ⟨C, hC, bound⟩ := MarkedCorner.norm_markedCornerMean_le k hk
  refine ⟨C, hC, ?_⟩
  intro v e A j P r hr a y G hz hG
  classical
  let α := rowPhase r (A.prefixModel.z y) a
  let f : CubeVertex k → IntegerSequence := fun ω i =>
    if ω = ∅ then shiftedProjectedReading e A j ((a : ℤ) + i) y else conjugateAt ω (G i)
  have hf (ω : CubeVertex k) (i : ℤ) (hi : 0 ≤ i) (hip : i < (P.val : ℤ)) :
      ‖f ω i‖ ≤ 1 := by
    by_cases hω : ω = ∅
    · simpa [f, hω] using hz i hi hip
    · simpa only [f, ite_eq_right hω, norm_conjugateAt] using hG i hi hip
  convert bound P.val r.val r.property hr α f hf using 1
  · unfold markedMean MarkedRowDescentSpec.markedMean
    congr 2
    apply Finset.sum_congr rfl
    intro c _
    rw [divides_iff_mod]
    congr 2
    apply Finset.prod_congr rfl
    intro ω _
    by_cases hω : ω = ∅
    · subst ω
      simp [f, position]
    · simp [f, hω]
  · simp [rowNorm, rowLength, α, f, add_assoc, CubeWindowsSpec.blockGowersValue]

private theorem marked_measurable {Aux : Type} [MeasurableSpace Aux]
    (ν : Measure Aux) [IsProbabilityMeasure ν] (P r : ℕ+) (a : ℕ)
    {G : Sample k Aux → IntegerSequence}
    (hG : ∀ i, AEMeasurable (fun x => G x i) (law A P ν)) :
    AEMeasurable (fun x => markedMean e A j P r a x.1 (G x)) (law A P ν) := by
  classical
  let _ := A.prefixModel.probability (cutoff P)
  have hfst : MeasurePreserving Prod.fst (law A P ν) (A.prefixModel.M (cutoff P)) :=
    measurePreserving_fst
  unfold markedMean MarkedRowDescentSpec.markedMean
  apply AEMeasurable.div _ aemeasurable_const
  apply Finset.aemeasurable_fun_sum
  intro c _
  refine AEMeasurable.indicator ?_ ?_
  · apply AEMeasurable.const_mul
    apply Finset.aemeasurable_fun_prod
    intro ω _
    by_cases hω : ω = ∅
    · simpa only [hω, ite_true, Function.comp_def] using
        ((projected_properties e A j (cutoff P)).1 ((a : ℤ) + c.1)).comp_quasiMeasurePreserving
          hfst.quasiMeasurePreserving
    · simp only [hω, ite_false, conjugateAt]
      split
      · exact hG _
      · exact Complex.continuous_conj.measurable.comp_aemeasurable (hG _)
  · let _ : NeZero r.val := ⟨r.property.ne'⟩
    exact ((ProfiniteInt.continuous_residue r.val).measurable.comp
      (((A.prefixModel.measurable_z.comp measurable_fst).add_const _).add_const _))
      (measurableSet_singleton _)

/-- Uniform estimate for the expected absolute cube mean on the marked block. -/
theorem expectedMarkedBound : MarkedRowDescentSpec.expectedMarkedBoundStatement := by
  intro k hk
  obtain ⟨C, hC, hmarked⟩ := marked_bound k hk
  obtain ⟨D, hD, hshort⟩ := ProjectedWindows.short_windows k hk
  refine ⟨C * D ^ ((2 ^ k : ℝ)⁻¹), 4, mul_pos hC (Real.rpow_pos_of_pos hD _), by norm_num, ?_⟩
  intro v e A Aux _ ν _ B P J r b hB hr m hm hmB G hGm hGb
  let j : Fin k := ⟨0, by omega⟩
  let r' : ℕ+ := ⟨r.val, r.property.pos⟩
  let a := b.val * P.val
  let T : Cutoff := ⟨B, Nat.cast_pos.mpr (by have := hB.1; omega)⟩
  let t := dividedCutoff P r'
  let μ := A.prefixModel.M (cutoff P)
  let X (y : PositiveRecord k) := blockGowers k m (fun i => shiftedReading e A j i y)
  let L := 4 * (∫ y, X y ∂A.prefixModel.M T) + 4 * (m : ℝ) / B
  have hk₀ : 0 < k := by omega
  let _ := A.prefixModel.probability T
  let _ := A.prefixModel.probability t
  let _ := A.prefixModel.probability (cutoff P)
  obtain ⟨hXm, hXb⟩ := shifted A T (ArrayResponse.centralReading_invariant e A j).1
    (ArrayResponse.centralReading_invariant e A j).2.1
  have hXi : Integrable X (A.prefixModel.M T) := by
    simpa [X, shiftedReading, Function.comp_apply, pow_one] using
      integrable_gowers_power (n := m) (d := 1) hk₀ hXm hXb
  have hX₀ : 0 ≤ᵐ[A.prefixModel.M T] X := by
    filter_upwards [hXb] with y hy
    exact (CubeFacts.intervalBounds (blockInterval m) _ hk (fun i _ => hy i)).1
  have hXdom : (∫ y, X y ∂A.prefixModel.M t) ≤ 4 * (∫ y, X y ∂A.prefixModel.M T) := by
    have h := integral_mono_measure (prefix_domination A P B r hB hr)
      (Measure.ae_smul_measure hX₀ _) (hXi.smul_measure (by norm_num : (4 : ℝ≥0∞) ≠ ∞))
    simpa [integral_smul_measure, smul_eq_mul] using h
  have hL : 0 ≤ L :=
    add_nonneg (mul_nonneg (by norm_num) (integral_nonneg_of_ae hX₀)) (by positivity)
  have hfiber (α : Fin r'.val) :
      (∫ y, rowNorm e A j P r' a y
        ∂cond μ ((fun y => rowPhase r' (A.prefixModel.z y) a) ⁻¹' {α})) ≤
        (D * L) ^ ((2 ^ k : ℝ)⁻¹) := by
    change (∫ y, rowNorm e A j P r' a y
      ∂cond (A.prefixModel.M (cutoff P)) {y | rowPhase r' (A.prefixModel.z y) a = α}) ≤ _
    rw [integral_conditional_row e A j hk P r' a α]
    let n := rowLength P r' α
    let F (y : PositiveRecord k) := blockGowers k n (fun i => shiftedProjectedReading e A j i y)
    have hrow : (B : ℝ) / 2 - 1 ≤ (n : ℝ) := (AffineRowDescent.rowBounds B P r hB hr α).1
    have hB' : (64 : ℝ) ≤ B := by exact_mod_cast hB.1
    have hquarter : (B : ℝ) ≤ 4 * (n : ℝ) := by linarith
    have hmB' : (4 : ℝ) * m ≤ B := by exact_mod_cast hmB
    have hmn : m ≤ n := by exact_mod_cast (show (m : ℝ) ≤ (n : ℝ) by linarith)
    have herr : (m : ℝ) / n ≤ 4 * (m : ℝ) / B := by
      have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (hm.trans hmn)
      apply (div_le_div_iff₀ hn (by linarith)).2
      nlinarith only [mul_le_mul_of_nonneg_left hquarter (Nat.cast_nonneg m)]
    obtain ⟨hFm, hFb⟩ := projected_properties e A j t
    have hF₀ : ∀ᵐ y ∂A.prefixModel.M t, 0 ≤ F y := by
      filter_upwards [hFb] with y hy
      exact (CubeFacts.intervalBounds (blockInterval n) _ hk (fun i _ => hy i)).1
    have hFi : Integrable F (A.prefixModel.M t) := by
      simpa only [pow_one] using integrable_gowers_power (n := n) (d := 1) hk₀ hFm hFb
    have hFip := integrable_gowers_power (n := n) (d := 2 ^ k) hk₀ hFm hFb
    have hp : (∫ y, F y ^ (2 ^ k : ℕ) ∂A.prefixModel.M t) ≤ D * L :=
      (hshort e A t j m n hm hmn).trans (mul_le_mul_of_nonneg_left (add_le_add hXdom herr) hD.le)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      power_mean (by positivity : 0 < (2 ^ k : ℕ)) hF₀ hFi hFip (mul_nonneg hD.le hL) hp
  have hrowi := row_integrable e A j hk P r' a
  have hrowmean := average_of_conditional_bounds (measurable_phase A r' a) hrowi hfiber
  have hfst : MeasurePreserving Prod.fst (law A P ν) μ := measurePreserving_fst
  let H (x : Sample k Aux) := ‖markedMean e A j P r' a x.1 (G x)‖
  have hz := hfst.quasiMeasurePreserving.ae (projected_properties e A j (cutoff P)).2
  have hbdd : ∀ᵐ x ∂law A P ν, H x ≤ C * rowNorm e A j P r' a x.1 := by
    filter_upwards [hz, hGb] with x hx hGx
    exact hmarked e A j P r' (smallPrimeBounds hB hr).1 a x.1 (G x)
      (fun i _ _ => hx ((a : ℤ) + i)) hGx
  have hrowmap : Integrable (rowNorm e A j P r' a) (Measure.map Prod.fst (law A P ν)) :=
    hfst.map_eq.symm ▸ hrowi
  have hhi := (hrowmap.comp_measurable hfst.measurable).const_mul C
  have hHi : Integrable H (law A P ν) :=
    hhi.mono' (marked_measurable e A j ν P r' a hGm).norm.aestronglyMeasurable
      (hbdd.mono fun x hx => by simpa [abs_of_nonneg (norm_nonneg _), H] using hx)
  change (∫ x, H x ∂law A P ν) ≤ (C * D ^ ((2 ^ k : ℝ)⁻¹)) * L ^ ((2 ^ k : ℝ)⁻¹)
  calc
    _ ≤ ∫ x, C * rowNorm e A j P r' a x.1 ∂law A P ν :=
      integral_mono_ae hHi hhi hbdd
    _ = C * ∫ y, rowNorm e A j P r' a y ∂μ := by
      rw [integral_const_mul, ← integral_map hfst.measurable.aemeasurable
        (hfst.map_eq.symm ▸ hrowi.aestronglyMeasurable), hfst.map_eq]
    _ ≤ C * (D * L) ^ ((2 ^ k : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hrowmean hC.le
    _ = _ := by rw [Real.mul_rpow hD.le hL, mul_assoc]

end

end ComplexShiftLimits.Companion.MarkedRowDescent
