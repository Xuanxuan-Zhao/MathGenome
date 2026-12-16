import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredDescent
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CentredShort
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRowDescent
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal

namespace ShiftLimits.Mixing.CentredDescent

open OrdinaryV89
open OrdinaryV89.AffineRecords (PositiveRecord)
open OrdinaryV89.AffineFieldsSpec (reference shiftAt)
open OrdinaryV89.AffinePredictionSpec (AdmissibleB cutoff law Sample smallPrimes)
open OrdinaryV89.AffineRowDescentSpec (dividedCutoff rowLength rowPhase)
open OrdinaryV89.CodingModelSpec (Cutoff)
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (conjugateAt position)
open VaryingRecordsSpec (Model)
open CentredProjectionSpec (removePhase)

open private prefix_ac prefix_shift shiftAt_add shiftAt_zero
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private shifted_reading from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShort
open private norm_conjugateAt
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
open private smallPrimeBounds divides_iff_mod measurable_phase prefix_domination
  gowers_measurable integrable_gowers_power average_of_conditional_bounds power_mean
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRowDescent

noncomputable section

abbrev markedMean := @CentredDescentSpec.markedMean

variable {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (μ : ℂ)

private abbrev firstIndex : Fin k := ⟨0, by omega⟩

private abbrev X := CentredSpec.originalReading μ (firstIndex (hk := hk))
private abbrev Z := CentredSpec.projectedReading A μ (firstIndex (hk := hk))

private abbrev rowNorm (P r : ℕ+) (a : ℕ) (y : PositiveRecord k) : ℝ :=
  let α := rowPhase r (A.prefixModel.z y) a
  blockGowers k (rowLength P r α)
    (fun i => Z A μ (shiftAt A ((a : ℤ) + α.val + (r.val : ℤ) * i) y))

private theorem phase_factor (P r : ℕ+) (a : ℕ) (y : PositiveRecord k)
    (G : IntegerSequence) :
    markedMean A μ P r a y G true =
      conj (y.val.2.2.1 (firstIndex (hk := hk)) : ℂ) * markedMean A μ P r a y G false := by
  classical
  let j := firstIndex (hk := hk)
  let ζ := conj (y.val.2.2.1 j : ℂ)
  unfold markedMean CentredDescentSpec.markedMean
  dsimp only
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  split_ifs with h
  · rw [mul_left_comm ζ]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : CubeVertex k)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (∅ : CubeVertex k))]
    rw [← mul_assoc]
    congr 1
    · simp [removePhase, (CentredProjection.phases_fixed A 1 ((a : ℤ) + c.1) y).2,
        ζ, j]
    · apply Finset.prod_congr rfl
      intro ω hω
      simp [(Finset.mem_erase.mp hω).1]
  · simp

private theorem marked_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Model k hk) (μ : ℂ) (P r : ℕ+) (a : ℕ), r.val ≤ P.val →
        ∀ (y : PositiveRecord k), (∀ i : ℤ, ‖Z A μ (shiftAt A i y)‖ ≤ 1) →
        ∀ (G : IntegerSequence), (∀ i, 0 ≤ i → i < (P.val : ℤ) → ‖G i‖ ≤ 1) →
        ∀ unphase : Bool, ‖markedMean A μ P r a y G unphase‖ ≤ C * rowNorm A μ P r a y := by
  obtain ⟨C, hC, bound⟩ := AffineMarked.norm_markedCornerMean_le k hk
  refine ⟨C, hC, ?_⟩
  intro A μ P r a hr y hz G hG unphase
  classical
  have hnorm : ‖markedMean A μ P r a y G unphase‖ =
      ‖markedMean A μ P r a y G false‖ := by
    cases unphase
    · rfl
    · rw [phase_factor, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]
  rw [hnorm]
  let α := rowPhase r (A.prefixModel.z y) a
  let f : CubeVertex k → IntegerSequence := fun ω i =>
    if ω = ∅ then Z A μ (shiftAt A ((a : ℤ) + i) y) else conjugateAt ω (G i)
  have hf : ∀ ω i, 0 ≤ i → i < (P.val : ℤ) → ‖f ω i‖ ≤ 1 := by
    intro ω i hi hip
    by_cases hω : ω = ∅
    · simpa [f, hω] using hz ((a : ℤ) + i)
    · simpa only [f, ite_eq_right hω, norm_conjugateAt] using hG i hi hip
  convert bound P.val r.val r.property hr α f hf using 1
  · unfold markedMean CentredDescentSpec.markedMean
    dsimp only
    congr 2
    apply Finset.sum_congr rfl
    intro c _
    rw [divides_iff_mod]
    congr 2
    apply Finset.prod_congr rfl
    intro ω _
    by_cases hω : ω = ∅
    · subst ω
      simp [f, position, removePhase]
    · simp [f, hω]
  · simp [rowNorm, rowLength, α, f, add_assoc]

private theorem row_integrable (P r : ℕ+) (a : ℕ)
    (hm : ∀ i, AEMeasurable (fun y => Z A μ (shiftAt A i y)) (A.prefixModel.M (cutoff P)))
    (hb : ∀ᵐ y ∂A.prefixModel.M (cutoff P), ∀ i, ‖Z A μ (shiftAt A i y)‖ ≤ 1) :
    Integrable (rowNorm A μ P r a) (A.prefixModel.M (cutoff P)) := by
  classical
  let η := A.prefixModel.M (cutoff P)
  let _ := A.prefixModel.probability (cutoff P)
  let F (α : Fin r.val) (y : PositiveRecord k) :=
    blockGowers k (rowLength P r α)
      (fun i => Z A μ (shiftAt A ((a : ℤ) + α.val + (r.val : ℤ) * i) y))
  refine Integrable.of_bound ?_ 1 ?_
  · have hF (α : Fin r.val) : AEMeasurable (F α) η :=
      gowers_measurable (fun i => hm ((a : ℤ) + α.val + (r.val : ℤ) * i))
    have hf : rowNorm A μ P r a = fun y =>
        ∑ α : Fin r.val, {y | rowPhase r (A.prefixModel.z y) a = α}.indicator (F α) y := by
      funext y
      rw [Finset.sum_eq_single (rowPhase r (A.prefixModel.z y) a)]
      · simp [rowNorm, F, Set.indicator]
      · intro α _ h
        simp [Set.indicator, Ne.symm h]
      · simp
    rw [hf]
    exact (Finset.aemeasurable_fun_sum _ (fun α _ =>
      (hF α).indicator (measurable_phase A r a (measurableSet_singleton α)))).aestronglyMeasurable
  · filter_upwards [hb] with y hy
    have h := AffineCubeCs.intervalGowers_bounds
      (blockInterval (rowLength P r (rowPhase r (A.prefixModel.z y) a))) _
      (show 0 < k by omega)
      (fun i _ => hy ((a : ℤ) + (rowPhase r (A.prefixModel.z y) a).val + (r.val : ℤ) * i))
    simpa [rowNorm, blockGowers, abs_of_nonneg h.1] using h.2

private theorem conditional_row_integral (P r : ℕ+) (a : ℕ) (α : Fin r.val)
    (hi : Integrable (rowNorm A μ P r a) (A.prefixModel.M (cutoff P)))
    (hcov : ∀ᵐ x ∂reference A, ∀ i : ℤ,
      Z A μ (shiftAt A ((r.val : ℤ) * i) (A.prefixModel.D r x)) =
        Z A μ (shiftAt A i x)) :
    (∫ y, rowNorm A μ P r a y
      ∂cond (A.prefixModel.M (cutoff P)) {y | rowPhase r (A.prefixModel.z y) a = α}) =
      ∫ x, blockGowers k (rowLength P r α) (fun i => Z A μ (shiftAt A i x))
        ∂A.prefixModel.M (dividedCutoff P r) := by
  let η := A.prefixModel.M (cutoff P)
  let E := {y | rowPhase r (A.prefixModel.z y) a = α}
  let f := fun x => shiftAt A (-((a : ℤ) + α.val)) (A.prefixModel.D r x)
  have hp : MeasurePreserving f (A.prefixModel.M (dividedCutoff P r)) (cond η E) :=
    ⟨(prefix_shift A (cutoff P) _).measurable.comp (A.prefixModel.measurable_D r),
      AffineRowDescent.conditionalPhaseLaw A P r a α⟩
  have hac : cond η E ≪ η := (Measure.AbsolutelyContinuous.rfl.smul_left _).trans
    (Measure.restrict_le_self.absolutelyContinuous)
  change (∫ y, rowNorm A μ P r a y ∂cond η E) = _
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
    (hp.map_eq.symm ▸ hi.aestronglyMeasurable.mono_ac hac)]
  have hphase : ∀ᵐ x ∂A.prefixModel.M (dividedCutoff P r), f x ∈ E :=
    hp.quasiMeasurePreserving.ae (ae_cond_mem (measurable_phase A r a (measurableSet_singleton α)))
  apply integral_congr_ae
  filter_upwards [hphase, (prefix_ac A (dividedCutoff P r)).ae_le hcov] with x hx hxrow
  change rowPhase r (A.prefixModel.z (f x)) a = α at hx
  simp only [rowNorm, hx]
  congr 1
  funext i
  dsimp only [f]
  rw [shiftAt_add, show (a : ℤ) + α.val + (r.val : ℤ) * i + -((a : ℤ) + α.val) =
      (r.val : ℤ) * i by ring]
  exact hxrow i

private theorem marked_aemeasurable {Aux : Type} [MeasurableSpace Aux]
    (ν : Measure Aux) [IsProbabilityMeasure ν] (P r : ℕ+) (a : ℕ)
    {G : Sample k Aux → IntegerSequence}
    (hZ : ∀ i, AEMeasurable (fun y => Z A μ (shiftAt A i y)) (A.prefixModel.M (cutoff P)))
    (hG : ∀ i, AEMeasurable (fun x => G x i) (law A P ν)) :
    AEMeasurable (fun x => markedMean A μ P r a x.1 (G x) false) (law A P ν) := by
  classical
  let _ := A.prefixModel.probability (cutoff P)
  have hfst : MeasurePreserving Prod.fst (law A P ν) (A.prefixModel.M (cutoff P)) :=
    measurePreserving_fst
  unfold markedMean CentredDescentSpec.markedMean
  dsimp only
  apply AEMeasurable.div _ aemeasurable_const
  apply Finset.aemeasurable_fun_sum
  intro c _
  refine AEMeasurable.indicator ?_ ?_
  · apply AEMeasurable.const_mul
    apply Finset.aemeasurable_fun_prod
    intro ω _
    by_cases hω : ω = ∅
    · simpa only [hω, ite_true, removePhase, Bool.false_eq_true, ite_false, Function.comp_def, Z, firstIndex] using
        (hZ ((a : ℤ) + c.1)).comp_quasiMeasurePreserving hfst.quasiMeasurePreserving
    · simp only [hω, ite_false, conjugateAt]
      split
      · exact hG _
      · exact Complex.continuous_conj.measurable.comp_aemeasurable (hG _)
  · let _ : NeZero r.val := ⟨r.property.ne'⟩
    change MeasurableSet ((fun x : Sample k Aux =>
      ProfiniteInt.residue r.val (A.prefixModel.z x.1 + (a : ProfiniteInt) + (c.1 : ProfiniteInt)))
      ⁻¹' {0})
    exact ((ProfiniteInt.continuous_residue r.val).measurable.comp
      (((A.prefixModel.measurable_z.comp measurable_fst).add_const _).add_const _))
      (measurableSet_singleton _)

theorem expected_marked_bound : CentredDescentSpec.expectedMarkedBoundStatement := by
  intro k hk
  obtain ⟨C, hC, hmarked⟩ := marked_bound k hk
  obtain ⟨D, hD, hshort⟩ := CentredShort.short_windows k hk
  refine ⟨C * D ^ ((2 ^ k : ℝ)⁻¹), 4, mul_pos hC (Real.rpow_pos_of_pos hD _), by norm_num, ?_⟩
  intro A μ hμ Aux _ ν _ B P r a hB hr m hm hmB G hGm hGb unphase
  let r' : ℕ+ := ⟨r.val, r.property.pos⟩
  let T : Cutoff := ⟨B, Nat.cast_pos.mpr (by have := hB.1; omega)⟩
  let t := dividedCutoff P r'
  let Xnorm (y : PositiveRecord k) :=
    blockGowers k m (fun i => X (hk := hk) μ (shiftAt A i y))
  let L := 4 * (∫ y, Xnorm y ∂A.prefixModel.M T) + 4 * (m : ℝ) / B
  have hk₀ : 0 < k := by omega
  obtain ⟨hXm, hXb⟩ := CentredProjection.reading_properties A μ hμ false false
  obtain ⟨hZm, hZb⟩ := CentredProjection.reading_properties A μ hμ true false
  simp only [removePhase, Bool.false_eq_true, ite_false, eq_self, ite_true] at hXm hXb hZm hZb
  have hX₁ : ∀ᵐ y ∂reference A, ‖X (hk := hk) μ y‖ ≤ 1 := by
    filter_upwards [hXb] with y hy
    simpa only [shiftAt_zero] using (hy (firstIndex (hk := hk)) 1 0).1
  have hZ₁ : ∀ᵐ y ∂reference A, ‖Z A μ y‖ ≤ 1 := by
    filter_upwards [hZb] with y hy
    simpa only [shiftAt_zero] using (hy (firstIndex (hk := hk)) 1 0).1
  have hZshift (t : Cutoff) := shifted_reading A t (hZm (firstIndex (hk := hk))) hZ₁
  let _ := A.prefixModel.probability T
  obtain ⟨hXmeas, hXbounded⟩ := shifted_reading A T (hXm (firstIndex (hk := hk))) hX₁
  have hXi : Integrable Xnorm (A.prefixModel.M T) := by
    simpa only [pow_one] using integrable_gowers_power (n := m) (d := 1) hk₀ hXmeas hXbounded
  have hX₀ : 0 ≤ᵐ[A.prefixModel.M T] Xnorm := by
    filter_upwards [hXbounded] with y hy
    exact (AffineCubeCs.intervalGowers_bounds (blockInterval m) _ hk₀ (fun i _ => hy i)).1
  have hdom := prefix_domination A P B r hB hr
  change A.prefixModel.M t ≤ (4 : ℝ≥0∞) • A.prefixModel.M T at hdom
  have hXdom : (∫ y, Xnorm y ∂A.prefixModel.M t) ≤ 4 * (∫ y, Xnorm y ∂A.prefixModel.M T) := by
    have hi := integral_mono_measure hdom (Measure.ae_smul_measure hX₀ _)
      (hXi.smul_measure (by norm_num : (4 : ℝ≥0∞) ≠ ∞))
    simpa [integral_smul_measure, smul_eq_mul] using hi
  have hL : 0 ≤ L :=
    add_nonneg (mul_nonneg (by norm_num) (integral_nonneg_of_ae hX₀)) (by positivity)
  let η := A.prefixModel.M (cutoff P)
  let _ := A.prefixModel.probability (cutoff P)
  obtain ⟨hZmeas, hZbounded⟩ := hZshift (cutoff P)
  have hrowi := row_integrable A μ P r' a hZmeas hZbounded
  have hcov : ∀ᵐ x ∂reference A, ∀ i : ℤ,
      Z A μ (shiftAt A ((r'.val : ℤ) * i) (A.prefixModel.D r' x)) =
        Z A μ (shiftAt A i x) :=
    hZb.mono fun _ hx i => (hx (firstIndex (hk := hk)) r' i).2.2
  let _ := A.prefixModel.probability t
  have hconditional (α : Fin r'.val) :
      (∫ y, rowNorm A μ P r' a y ∂cond η {y | rowPhase r' (A.prefixModel.z y) a = α}) ≤
        (D * L) ^ ((2 ^ k : ℝ)⁻¹) := by
    rw [conditional_row_integral A μ P r' a α hrowi hcov]
    let n := rowLength P r' α
    let F (y : PositiveRecord k) := blockGowers k n (fun i => Z A μ (shiftAt A i y))
    have hrow : (B : ℝ) / 2 - 1 ≤ (n : ℝ) := (AffineRowDescent.rowBounds B P r hB hr α).1
    have hB' : (64 : ℝ) ≤ B := by exact_mod_cast hB.1
    have hquarter : (B : ℝ) ≤ 4 * (n : ℝ) := by linarith
    have hmB' : (4 : ℝ) * m ≤ B := by exact_mod_cast hmB
    have hmn : m ≤ n := by exact_mod_cast (show (m : ℝ) ≤ (n : ℝ) by linarith)
    have herr : (m : ℝ) / n ≤ 4 * (m : ℝ) / B := by
      have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (hm.trans_le hmn)
      have hBp : 0 < (B : ℝ) := by linarith
      apply (div_le_div_iff₀ hn hBp).2
      nlinarith only [mul_le_mul_of_nonneg_left hquarter (Nat.cast_nonneg m)]
    obtain ⟨hFm, hFb⟩ := hZshift t
    have hF₀ : 0 ≤ᵐ[A.prefixModel.M t] F := by
      filter_upwards [hFb] with y hy
      exact (AffineCubeCs.intervalGowers_bounds (blockInterval n) _ hk₀ (fun i _ => hy i)).1
    have hFi : Integrable F (A.prefixModel.M t) := by
      simpa only [pow_one] using integrable_gowers_power (n := n) (d := 1) hk₀ hFm hFb
    have hFip := integrable_gowers_power (n := n) (d := 2 ^ k) hk₀ hFm hFb
    have hshort' : (∫ y, F y ^ (2 ^ k : ℕ) ∂A.prefixModel.M t) ≤
        D * ((∫ y, Xnorm y ∂A.prefixModel.M t) + (m : ℝ) / (n : ℝ)) :=
      hshort A μ hμ false t m n hm hmn
    have hp : (∫ y, F y ^ (2 ^ k : ℕ) ∂A.prefixModel.M t) ≤ D * L :=
      hshort'.trans (mul_le_mul_of_nonneg_left (add_le_add hXdom herr) hD.le)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      power_mean (by positivity : 0 < (2 ^ k : ℕ)) hF₀ hFi hFip (mul_nonneg hD.le hL) hp
  have hrowmean := average_of_conditional_bounds (measurable_phase A r' a) hrowi hconditional
  have hfst : MeasurePreserving Prod.fst (law A P ν) η := measurePreserving_fst
  let H (x : Sample k Aux) := ‖markedMean A μ P r' a x.1 (G x) unphase‖
  have hz := hfst.quasiMeasurePreserving.ae hZbounded
  have hbdd : ∀ᵐ x ∂law A P ν, H x ≤ C * rowNorm A μ P r' a x.1 := by
    filter_upwards [hz, hGb] with x hx hGx
    exact hmarked A μ P r' a (smallPrimeBounds hB hr).1 x.1 hx (G x) hGx unphase
  have hrowmap : Integrable (rowNorm A μ P r' a) (Measure.map Prod.fst (law A P ν)) :=
    hfst.map_eq.symm ▸ hrowi
  have hhi := (hrowmap.comp_measurable hfst.measurable).const_mul C
  have hHm : AEMeasurable H (law A P ν) := by
    refine (marked_aemeasurable A μ ν P r' a hZmeas hGm).norm.congr (ae_of_all _ fun x => ?_)
    cases unphase
    · rfl
    · simp [H, phase_factor, Circle.norm_coe]
  have hHi : Integrable H (law A P ν) :=
    hhi.mono' hHm.aestronglyMeasurable
      (hbdd.mono fun x hx => by simpa [abs_of_nonneg (norm_nonneg _), H] using hx)
  change (∫ x, H x ∂law A P ν) ≤ (C * D ^ ((2 ^ k : ℝ)⁻¹)) * L ^ ((2 ^ k : ℝ)⁻¹)
  calc
    _ ≤ ∫ x, C * rowNorm A μ P r' a x.1 ∂law A P ν := integral_mono_ae hHi hhi hbdd
    _ = C * ∫ y, rowNorm A μ P r' a y ∂η := by
      rw [integral_const_mul, ← integral_map hfst.measurable.aemeasurable
        (hfst.map_eq.symm ▸ hrowi.aestronglyMeasurable), hfst.map_eq]
    _ ≤ C * (D * L) ^ ((2 ^ k : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hrowmean hC.le
    _ = _ := by rw [Real.mul_rpow hD.le hL, mul_assoc]

end
end ShiftLimits.Mixing.CentredDescent
