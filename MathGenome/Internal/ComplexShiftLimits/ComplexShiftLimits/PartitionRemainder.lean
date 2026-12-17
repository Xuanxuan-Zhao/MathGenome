import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FactorialIntensity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionCounts
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PartitionRemainder
import Mathlib.Logic.Equiv.Embedding

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace ComplexShiftLimits

noncomputable section

open ShiftLimits.ListsSpec (LengthSequence rankedLengths)
open ShiftLimits.StickIntensitySpec (simplexIntensity)
open ShiftLimits.StickLawSpec (tupleSum)
open PartitionCountsSpec (RankedPartition)

open private selectedLengths measurable_selectedLengths from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FactorialIntensity
open private simplex simplexIntegral measurableSet_simplex weight measurable_weight
  lintegral_scale_simplex simplexIntegral_le_one from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.StickIntensity

abbrev remainingLengths := @PartitionRemainderSpec.remainingLengths

local notation "PD" => (NoiseSpec.poissonDirichletOne : Measure LengthSequence)
private abbrev Tuple (k : ℕ) := Fin k → ℝ
private abbrev Sample (k : ℕ) := Tuple k × LengthSequence

private def zeroSelected {k : ℕ} (e : Fin k ↪ ℕ) (a : LengthSequence) (j : ℕ) : ℝ :=
  if j ∈ Set.range e then 0 else a j

private theorem measurable_remainingLengths {k : ℕ} (e : Fin k ↪ ℕ) :
    Measurable (remainingLengths e) := by
  apply ShiftLimits.measurable_rankedLengths.comp
  apply Measurable.of_eval
  intro j
  by_cases hj : j ∈ Set.range e
  · simp [hj]
  · simpa [zeroSelected, hj] using (lp.lipschitzWith_one_eval 1 j).continuous.measurable

private theorem zeroSelected_memℓp {k : ℕ} (e : Fin k ↪ ℕ) (a : LengthSequence) :
    Memℓp (zeroSelected e a) 1 := by
  apply Memℓp.mono (lp.memℓp a).norm
  intro j
  by_cases hj : j ∈ Set.range e <;> simp [zeroSelected, hj]

private theorem remainingLengths_ranked {k : ℕ} (e : Fin k ↪ ℕ)
    {a : LengthSequence} (ha : ∀ j, 0 ≤ a j) (hmass : (∑' j, a j) ≤ 1) :
    RankedPartition (remainingLengths e a) := by
  have hn (j : ℕ) : 0 ≤ zeroSelected e a j := by
    by_cases hj : j ∈ Set.range e <;> simp [zeroSelected, hj, ha]
  have hs := zeroSelected_memℓp e a
  refine ⟨ShiftLimits.rankedLengths_nonneg hs hn, ShiftLimits.rankedLengths_antitone hs hn, ?_⟩
  change (∑' j, rankedLengths (zeroSelected e a) j) ≤ 1
  rw [ShiftLimits.tsum_rankedLengths hs hn]
  refine (hs.summable_of_one.tsum_le_tsum ?_ (lp.memℓp a).summable_of_one).trans hmass
  intro j
  by_cases hj : j ∈ Set.range e <;> simp [zeroSelected, hj, ha]

/-- Counting each ordered selection gives a measure on the selected sizes and remainder. -/
private def leftMeasure (k : ℕ) : Measure (Sample k) :=
  Measure.sum fun e : Fin k ↪ ℕ =>
    Measure.map (fun a => (selectedLengths e a, remainingLengths e a)) PD

private def scaleSample {k : ℕ} (z : Sample k) : Sample k :=
  (z.1, (1 - ∑ i, z.1 i) • z.2)

private theorem measurable_scaleSample (k : ℕ) : Measurable (@scaleSample k) := by
  unfold scaleSample
  fun_prop

private def rightMeasure (k : ℕ) : Measure (Sample k) :=
  ((simplexIntensity 0 k).prod PD).map scaleSample

private theorem lintegral_leftMeasure {k : ℕ} {F : Sample k → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂leftMeasure k) =
    ∫⁻ a, ∑' e : Fin k ↪ ℕ, F (selectedLengths e a, remainingLengths e a) ∂PD := by
  have hm (e : Fin k ↪ ℕ) :=
    (measurable_selectedLengths e).prodMk (measurable_remainingLengths e)
  rw [leftMeasure, lintegral_sum_measure, lintegral_tsum (μ := PD)
    (f := fun e a => F (selectedLengths e a, remainingLengths e a)) (fun e => (hF.comp (hm e)).aemeasurable)]
  exact tsum_congr fun e => lintegral_map hF (hm e)

private theorem lintegral_rightMeasure {k : ℕ} {F : Sample k → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂rightMeasure k) =
    ∫⁻ x, ∫⁻ a, F (x, (1 - ∑ i, x i) • a) ∂PD ∂simplexIntensity 0 k := by
  rw [rightMeasure, lintegral_map hF (measurable_scaleSample k),
    lintegral_prod (f := fun z => F (scaleSample z))
      (hF.comp (measurable_scaleSample k)).aemeasurable]
  rfl

private theorem leftMeasure_fst {k : ℕ} (hk : 0 < k) :
    (leftMeasure k).map Prod.fst = simplexIntensity 0 k := by
  ext A hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map (f := A.indicator (1 : Tuple k → ℝ≥0∞))
      (measurable_const.indicator hA) measurable_fst,
    lintegral_leftMeasure (F := fun z => A.indicator (1 : Tuple k → ℝ≥0∞) z.1)
      ((measurable_const.indicator hA).comp measurable_fst)]
  exact poissonDirichletOneFactorialIntensity k hk (A.indicator 1)
    (measurable_const.indicator hA)

private theorem rightMeasure_fst (k : ℕ) :
    (rightMeasure k).map Prod.fst = simplexIntensity 0 k := by
  ext A hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map (f := A.indicator (1 : Tuple k → ℝ≥0∞))
      (measurable_const.indicator hA) measurable_fst,
    lintegral_rightMeasure (F := fun z => A.indicator (1 : Tuple k → ℝ≥0∞) z.1)
      ((measurable_const.indicator hA).comp measurable_fst)]
  simp

private def selectedWeight {k : ℕ} (z : Sample k) : ℝ≥0∞ := weight z.1

private theorem measurable_selectedWeight (k : ℕ) : Measurable (@selectedWeight k) :=
  (measurable_weight k).comp measurable_fst

private theorem weight_pos {k : ℕ} {x : Tuple k} (hx : ∀ i, 0 < x i) : weight x ≠ 0 := by
  unfold weight
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr (hx i)).ne'

private theorem weight_ne_top {k : ℕ} (x : Tuple k) : weight x ≠ ∞ := by
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private def density (k : ℕ) (r : ℝ) (x : Tuple k) : ℝ≥0∞ :=
  (simplex k r).indicator (fun y => (weight y)⁻¹) x

private theorem measurable_density (k : ℕ) (r : ℝ) : Measurable (density k r) :=
  (measurable_weight k).inv.indicator (measurableSet_simplex k r)

private theorem intensity_eq_density (k : ℕ) :
    simplexIntensity 0 k = volume.withDensity (density k 1) := by
  classical
  unfold simplexIntensity
  congr 1
  funext x
  by_cases hx : (∀ i, 0 < x i) ∧ (∑ i, x i) < 1
  · have hm : x ∈ simplex k 1 := hx
    simp only [ite_eq_left hx, density, indicator_of_mem hm, weight]
    exact (ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr ENNReal.ofReal_ne_top)).symm
  · have hm : x ∉ simplex k 1 := hx
    simp [hx, density, indicator_of_notMem hm]

private theorem ae_intensity_mem (k : ℕ) :
    ∀ᵐ x ∂simplexIntensity 0 k, x ∈ simplex k 1 := by
  rw [intensity_eq_density, ae_withDensity_iff (measurable_density k 1)]
  exact ae_of_all _ fun x hx => by
    by_contra hn
    exact hx (indicator_of_notMem hn _)

private theorem lintegral_weight_simplex {k : ℕ} {f : Tuple k → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, weight x * f x ∂simplexIntensity 0 k) = simplexIntegral 1 f := by
  classical
  rw [intensity_eq_density,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_density k 1)
      (g := fun x => weight x * f x) ((measurable_weight k).mul hf),
    simplexIntegral, ← lintegral_indicator (measurableSet_simplex k 1)]
  apply lintegral_congr
  intro x
  change density k 1 x * (weight x * f x) = _
  by_cases hx : x ∈ simplex k 1
  · have hp : ∀ i, 0 < x i := hx.1
    rw [density, indicator_of_mem hx, indicator_of_mem hx, ← mul_assoc,
      ENNReal.inv_mul_cancel (weight_pos hp) (weight_ne_top x), one_mul]
  · rw [density, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

private theorem density_ne_top {k : ℕ} {r : ℝ} (x : Tuple k) : density k r x ≠ ∞ := by
  by_cases hx : x ∈ simplex k r
  · exact (indicator_of_mem hx _).trans_ne (ENNReal.inv_ne_top.mpr (weight_pos hx.1))
  · simp [density, hx]

private instance simplexIntensitySigmaFinite (k : ℕ) : SigmaFinite (simplexIntensity 0 k) := by
  rw [intensity_eq_density]
  exact SigmaFinite.withDensity_of_ne_top' density_ne_top

/-- Dilation scales each coordinate and cancels against its reciprocal density. -/
private theorem lintegral_scaled_intensity {l : ℕ} {r : ℝ} (hr : 0 < r)
    {H : Tuple l → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ y, H (r • y) ∂simplexIntensity 0 l) =
    ∫⁻ y, density l r y * H y := by
  let c := ENNReal.ofReal r ^ l
  have hc₀ : c ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'
  have hcTop : c ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h := lintegral_scale_simplex hr ((measurable_weight l).inv.mul hH)
  have hs (y : Tuple l) : weight (r • y) = c * weight y := by
    simp only [weight, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hr.le, c,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change c * simplexIntegral 1 (fun y => (weight (r • y))⁻¹ * H (r • y)) =
    simplexIntegral r (fun y => (weight y)⁻¹ * H y) at h
  calc
    _ = simplexIntegral 1 (fun y => (weight y)⁻¹ * H (r • y)) := by
      rw [intensity_eq_density, lintegral_withDensity_eq_lintegral_mul _
        (measurable_density l 1) (g := fun y => H (r • y)) (hH.comp (measurable_const_smul r)),
        simplexIntegral, ← lintegral_indicator (measurableSet_simplex l 1)]
      apply lintegral_congr
      intro y
      change density l 1 y * H (r • y) = _
      by_cases hy : y ∈ simplex l 1 <;> simp [density, hy]
    _ = c * simplexIntegral 1 (fun y => (weight (r • y))⁻¹ * H (r • y)) := by
      unfold simplexIntegral
      rw [← lintegral_const_mul c (f := fun y => (weight (r • y))⁻¹ * H (r • y))
        (((measurable_weight l).inv.mul hH).comp (measurable_const_smul r))]
      apply lintegral_congr
      intro y
      rw [hs, ENNReal.mul_inv (Or.inl hc₀) (Or.inl hcTop), ← mul_assoc, ← mul_assoc,
        ENNReal.mul_inv_cancel hc₀ hcTop, one_mul]
    _ = simplexIntegral r (fun y => (weight y)⁻¹ * H y) := h
    _ = _ := by
      rw [simplexIntegral, ← lintegral_indicator (measurableSet_simplex l r)]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ simplex l r <;> simp [density, hy]

private def splitTuple (k l : ℕ) : Tuple (k + l) ≃ᵐ Tuple k × Tuple l :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin l => ℝ) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => ℝ))

private theorem splitTuple_fst {k l : ℕ} (z : Tuple (k + l)) :
    (splitTuple k l z).1 = fun i => z (Fin.castAdd l i) := by
  funext i
  have h : finSumFinEquiv.symm (Fin.castAdd l i) = Sum.inl i := by
    apply finSumFinEquiv.injective
    simp
  change MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin l => ℝ) finSumFinEquiv.symm z
    (Sum.inl i) = _
  rw [← h, MeasurableEquiv.piCongrLeft_apply_apply]

private theorem splitTuple_snd {k l : ℕ} (z : Tuple (k + l)) :
    (splitTuple k l z).2 = fun i => z (Fin.natAdd k i) := by
  funext i
  have h : finSumFinEquiv.symm (Fin.natAdd k i) = Sum.inr i := by
    apply finSumFinEquiv.injective
    simp
  change MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin l => ℝ) finSumFinEquiv.symm z
    (Sum.inr i) = _
  rw [← h, MeasurableEquiv.piCongrLeft_apply_apply]

private theorem volume_splitTuple (k l : ℕ) :
    MeasurePreserving (splitTuple k l) volume
      ((volume : Measure (Tuple k)).prod (volume : Measure (Tuple l))) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin k ⊕ Fin l => ℝ) finSumFinEquiv.symm)

private theorem density_splitTuple {k l : ℕ} (z : Tuple (k + l)) :
    density (k + l) 1 z =
      density k 1 (splitTuple k l z).1 *
        density l (1 - ∑ i, (splitTuple k l z).1 i) (splitTuple k l z).2 := by
  rw [splitTuple_fst, splitTuple_snd]
  let x : Tuple k := fun i => z (Fin.castAdd l i)
  let y : Tuple l := fun i => z (Fin.natAdd k i)
  have hs : (∑ i, z i) = (∑ i, x i) + ∑ j, y j := Fin.sum_univ_add z
  have hw : weight z = weight x * weight y := Fin.prod_univ_add _
  have hp : (∀ i, 0 < z i) ↔ (∀ i, 0 < x i) ∧ ∀ j, 0 < y j := by
    refine ⟨fun h => ⟨fun i => h _, fun j => h _⟩, fun h i => ?_⟩
    refine Fin.addCases (m := k) (n := l) (motive := fun i => 0 < z i) h.1 h.2 i
  have hn (hy : ∀ i, 0 < y i) : 0 ≤ ∑ i, y i :=
    Finset.sum_nonneg fun i _ => (hy i).le
  have hm : z ∈ simplex (k + l) 1 ↔
      x ∈ simplex k 1 ∧ y ∈ simplex l (1 - ∑ i, x i) := by
    change ((∀ i, 0 < z i) ∧ (∑ i, z i) < 1) ↔
      ((∀ i, 0 < x i) ∧ (∑ i, x i) < 1) ∧
      ((∀ i, 0 < y i) ∧ (∑ i, y i) < 1 - ∑ i, x i)
    rw [hp, hs]
    constructor
    · rintro ⟨⟨hx, hy⟩, h⟩
      exact ⟨⟨hx, by linarith [hn hy]⟩, ⟨hy, by linarith⟩⟩
    · rintro ⟨⟨hx, _⟩, ⟨hy, h⟩⟩
      exact ⟨⟨hx, hy⟩, by linarith⟩
  change _ = density k 1 x * density l (1 - ∑ i, x i) y
  by_cases hx : x ∈ simplex k 1 <;> by_cases hy : y ∈ simplex l (1 - ∑ i, x i)
  · simp only [density, indicator_of_mem ((hm).2 ⟨hx, hy⟩), indicator_of_mem hx,
      indicator_of_mem hy, hw]
    exact ENNReal.mul_inv (Or.inl (weight_pos hx.1)) (Or.inl (weight_ne_top x))
  all_goals simp [density, hx, hy, hm]

/-- Once the first tuple is fixed, the remaining simplex has radius equal to the remaining mass. -/
private theorem lintegral_split_intensity {k l : ℕ} {G : Tuple k → ℝ≥0∞}
    {H : Tuple l → ℝ≥0∞} (hG : Measurable G) (hH : Measurable H) :
    (∫⁻ z, G (splitTuple k l z).1 * H (splitTuple k l z).2 ∂simplexIntensity 0 (k + l)) =
    ∫⁻ x, G x * (∫⁻ y, H ((1 - ∑ i, x i) • y) ∂simplexIntensity 0 l)
      ∂simplexIntensity 0 k := by
  let D : Tuple k × Tuple l → ℝ≥0∞ := fun xy =>
    density k 1 xy.1 * G xy.1 * (density l (1 - ∑ i, xy.1 i) xy.2 * H xy.2)
  have hD : Measurable D := by
    unfold D
    unfold density
    have hm : MeasurableSet {xy : Tuple k × Tuple l | xy.2 ∈
        simplex l (1 - ∑ i, xy.1 i)} := by
      change MeasurableSet {xy : Tuple k × Tuple l |
        (∀ i, 0 < xy.2 i) ∧ (∑ i, xy.2 i) < 1 - ∑ i, xy.1 i}
      rw [Set.ofPred_and, Set.ofPred_forall]
      exact (MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const (show Measurable (fun xy : Tuple k × Tuple l => xy.2 i) from
          (measurable_pi_apply i).comp measurable_snd)).inter
          (measurableSet_lt (f := fun xy : Tuple k × Tuple l => ∑ i, xy.2 i)
            (g := fun xy => 1 - ∑ i, xy.1 i) (by fun_prop) (by fun_prop))
    apply (((measurable_density k 1).comp measurable_fst).mul (hG.comp measurable_fst)).mul
    apply Measurable.mul _ (hH.comp measurable_snd)
    exact (((measurable_weight l).comp measurable_snd).inv).ite hm measurable_const
  rw [intensity_eq_density, lintegral_withDensity_eq_lintegral_mul _
    (measurable_density (k + l) 1)
    (g := fun z => G (splitTuple k l z).1 * H (splitTuple k l z).2)
    (((hG.comp measurable_fst).mul (hH.comp measurable_snd)).comp (splitTuple k l).measurable)]
  have hcomp : (density (k + l) 1 * (fun z => G (splitTuple k l z).1 * H (splitTuple k l z).2)) =
      D ∘ splitTuple k l := by
    funext z
    simp only [Pi.mul_apply, Function.comp_apply, D, density_splitTuple]
    ac_rfl
  rw [hcomp, Function.comp_def, (volume_splitTuple k l).lintegral_comp hD,
    lintegral_prod D hD.aemeasurable, intensity_eq_density]
  have hinner : Measurable (fun x : Tuple k =>
      ∫⁻ y, H ((1 - ∑ i, x i) • y) ∂simplexIntensity 0 l) := by
    exact Measurable.lintegral_prod_right' (ν := simplexIntensity 0 l)
      (f := fun xy : Tuple k × Tuple l => H ((1 - ∑ i, xy.1 i) • xy.2))
      (hH.comp (by fun_prop))
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_density k 1)
    (g := fun x => G x * ∫⁻ y, H ((1 - ∑ i, x i) • y) ∂simplexIntensity 0 l)
    (hG.mul hinner)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ simplex k 1
  · have hxsum : (∑ i, x i) < 1 := hx.2
    have hmeas : Measurable (fun y => density l (1 - ∑ i, x i) y * H y) :=
      (measurable_density l _).mul hH
    change (∫⁻ y, (density k 1 x * G x) * _) = _
    rw [lintegral_const_mul _ hmeas, ← lintegral_scaled_intensity (sub_pos.mpr hxsum) hH]
    exact mul_assoc _ _ _
  · simp [D, density, hx]

open ShiftLimits.BinLawsSpec (IsBinning Slots binRectangle stickBinCounts mixedFactorial)
open private stick_tuple_eq rectangleMeasurable measurable_stickBinCounts
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinLaws

private def binTest {r : ℕ} (B : Fin r → Set ℝ) (m : Fin r → ℕ) :
    Tuple (Fintype.card (Slots m)) → ℝ≥0∞ :=
  (binRectangle B m).indicator 1

private theorem measurable_binTest {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) (m : Fin r → ℕ) : Measurable (binTest B m) :=
  measurable_const.indicator (rectangleMeasurable hB m)

private theorem binTest_vanishes {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) (m : Fin r → ℕ) (x : Tuple (Fintype.card (Slots m)))
    (hx : ∃ i, x i ≤ δ) : binTest B m x = 0 := by
  obtain ⟨i, hi⟩ := hx
  exact indicator_of_notMem (fun h : x ∈ binRectangle B m =>
    hi.not_gt (hB.1 _ (h i)).1) _

private theorem tupleSum_binTest {r : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {B : Fin r → Set ℝ} (hB : IsBinning δ B) (m : Fin r → ℕ) (a : LengthSequence) :
    tupleSum _ a (binTest B m) = (mixedFactorial m (stickBinCounts B a) : ℝ≥0∞) := by
  classical
  rw [← stick_tuple_eq hδ hB]
  unfold tupleSum ShiftLimits.ListsSpec.lengthTupleMeasure
  rw [Measure.sum_apply _ (rectangleMeasurable hB m)]
  apply tsum_congr
  intro e
  by_cases he : ∀ i, δ < a (e i)
  · simp only [ite_eq_left he, Measure.dirac_apply' _ (rectangleMeasurable hB m)]
    rfl
  · push Not at he
    rw [binTest_vanishes hB m _ he]
    have hn : ¬ ∀ i, δ < a (e i) := fun hh => by
      obtain ⟨i, hi⟩ := he
      exact hi.not_gt (hh i)
    rw [ite_eq_right hn, Measure.coe_zero, Pi.zero_apply]

private theorem complement_tupleSum {k l : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (e : Fin k ↪ ℕ) (a : LengthSequence) (H : Tuple l → ℝ≥0∞)
    (hH : ∀ y, (∃ i, y i ≤ δ) → H y = 0) :
    tupleSum l (zeroSelected e a) H =
      ∑' d : Fin l ↪ ↥(Set.range e)ᶜ, H (fun i => a (d i)) := by
  let incl (d : Fin l ↪ ↥(Set.range e)ᶜ) := d.trans (Function.Embedding.subtype _)
  have hi : Function.Injective incl := by
    intro d f h
    ext i
    exact congrArg (fun g : Fin l ↪ ℕ => g i) h
  change (∑' d : Fin l ↪ ℕ, H (fun i => zeroSelected e a (d i))) = _
  rw [← hi.tsum_eq (f := fun d => H (fun i => zeroSelected e a (d i)))]
  · apply tsum_congr
    intro d
    congr 1
    funext i
    exact ite_eq_right (d i).property
  · intro d hd
    have hp (i : Fin l) : d i ∈ (Set.range e)ᶜ := by
      by_contra hn
      have hm : d i ∈ Set.range e := by simpa using hn
      exact hd (hH _ ⟨i, by simp [zeroSelected, hm, hδ.le]⟩)
    exact ⟨d.codRestrict _ hp, rfl⟩

private theorem remaining_binMoment {k r : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {B : Fin r → Set ℝ} (hB : IsBinning δ B) (m : Fin r → ℕ)
    (e : Fin k ↪ ℕ) {a : LengthSequence} (ha : ∀ j, 0 ≤ a j) :
    (mixedFactorial m (stickBinCounts B (remainingLengths e a)) : ℝ≥0∞) =
      ∑' d : Fin (Fintype.card (Slots m)) ↪ ↥(Set.range e)ᶜ, binTest B m (fun i => a (d i)) := by
  have hn (j : ℕ) : 0 ≤ zeroSelected e a j := by
    by_cases hj : j ∈ Set.range e <;> simp [zeroSelected, hj, ha]
  rw [← stick_tuple_eq hδ hB]
  rw [← lintegral_indicator_one (rectangleMeasurable hB m)]
  change (∫⁻ x, binTest B m x ∂ShiftLimits.ListsSpec.lengthTupleMeasure δ _
    (rankedLengths (zeroSelected e a))) = _
  rw [ShiftLimits.lintegral_rankedLengthTupleMeasure δ _ _ _
    hδ (zeroSelected_memℓp e a) hn (measurable_binTest hB m) (binTest_vanishes hB m)]
  exact complement_tupleSum hδ e a _ (binTest_vanishes hB m)

private def splitEmbedding (k l : ℕ) : (Fin (k + l) ↪ ℕ) ≃
    Σ e : Fin k ↪ ℕ, Fin l ↪ ↥(Set.range e)ᶜ :=
  (finSumFinEquiv.symm.embeddingCongr (Equiv.refl ℕ)).trans
    Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted

/-- A further ordered selection from the complement extends the original tuple. -/
private theorem sum_splitEmbedding {k l : ℕ} (a : LengthSequence)
    (G : Tuple k → ℝ≥0∞) (H : Tuple l → ℝ≥0∞) :
    (∑' e : Fin k ↪ ℕ, G (selectedLengths e a) *
      ∑' d : Fin l ↪ ↥(Set.range e)ᶜ, H (fun i => a (d i))) =
    tupleSum (k + l) a (fun z => G (splitTuple k l z).1 * H (splitTuple k l z).2) := by
  unfold tupleSum
  rw [← (splitEmbedding k l).symm.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro e
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro d
  let f := (splitEmbedding k l).symm ⟨e, d⟩
  change _ = G (splitTuple k l (selectedLengths f a)).1 *
    H (splitTuple k l (selectedLengths f a)).2
  have hf : splitEmbedding k l f = ⟨e, d⟩ :=
    (splitEmbedding k l).apply_symm_apply ⟨e, d⟩
  have hfirst (g : Fin (k + l) ↪ ℕ) (i : Fin k) :
      (splitEmbedding k l g).1 i = g (Fin.castAdd l i) := by
    rfl
  have hsecond (g : Fin (k + l) ↪ ℕ) (i : Fin l) :
      ((splitEmbedding k l g).2 i : ℕ) = g (Fin.natAdd k i) := by
    rfl
  rw [splitTuple_fst, splitTuple_snd]
  congr 2
  · funext i
    exact congrArg a ((congrArg (fun p => p.1 i) hf).symm.trans (hfirst f i))
  · funext i
    exact congrArg a ((congrArg (fun p => (p.2 i : ℕ)) hf).symm.trans (hsecond f i))

private theorem measurable_binMoment {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) (m : Fin r → ℕ) :
    Measurable (fun a : LengthSequence => (mixedFactorial m (stickBinCounts B a) : ℝ≥0∞)) :=
  (measurable_of_countable (fun q : Fin r → ℕ => (mixedFactorial m q : ℝ≥0∞))).comp
    (measurable_stickBinCounts hB)

private theorem lintegral_selected {k : ℕ} {μ : Measure (Sample k)}
    (hμ : μ.map Prod.fst = simplexIntensity 0 k)
    {G : Tuple k → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ z, G z.1 ∂μ) = ∫⁻ x, G x ∂simplexIntensity 0 k := by
  rw [← hμ, lintegral_map hG measurable_fst]

private theorem same_binMoments {k r : ℕ} (hk : 0 < k)
    {G : Tuple k → ℝ≥0∞} (hG : Measurable G)
    {δ : ℝ} (hδ : 0 < δ) {B : Fin r → Set ℝ} (hB : IsBinning δ B) (m : Fin r → ℕ) :
    (∫⁻ z, G z.1 * (mixedFactorial m (stickBinCounts B z.2) : ℝ≥0∞) ∂leftMeasure k) =
    ∫⁻ z, G z.1 * (mixedFactorial m (stickBinCounts B z.2) : ℝ≥0∞) ∂rightMeasure k := by
  let l := Fintype.card (Slots m)
  by_cases hl : 0 < l
  · let H : Tuple l → ℝ≥0∞ := binTest B m
    have hH : Measurable H := measurable_binTest hB m
    let J : Sample k → ℝ≥0∞ := fun z => G z.1 * (mixedFactorial m (stickBinCounts B z.2) : ℝ≥0∞)
    have hJ : Measurable J := (hG.comp measurable_fst).mul
      ((measurable_binMoment hB m).comp measurable_snd)
    change (∫⁻ z, J z ∂leftMeasure k) = ∫⁻ z, J z ∂rightMeasure k
    rw [lintegral_leftMeasure hJ, lintegral_rightMeasure hJ]
    trans (∫⁻ a, tupleSum (k + l) a
      (fun z => G (splitTuple k l z).1 * H (splitTuple k l z).2) ∂PD)
    · apply lintegral_congr_ae
      filter_upwards [poissonDirichletOneParts] with a ha
      rw [← sum_splitEmbedding a G H]
      apply tsum_congr
      intro e
      unfold J H
      rw [remaining_binMoment hδ hB m e (fun i => (ha.1 i).1.le)]
    rw [poissonDirichletOneFactorialIntensity (k + l) (by omega)
      (fun z => G (splitTuple k l z).1 * H (splitTuple k l z).2)
      (((hG.comp measurable_fst).mul (hH.comp measurable_snd)).comp
        (splitTuple k l).measurable), lintegral_split_intensity hG hH]
    apply lintegral_congr
    intro x
    have hm : Measurable (fun a : LengthSequence =>
        (mixedFactorial m (stickBinCounts B ((1 - ∑ i, x i) • a)) : ℝ≥0∞)) :=
      (measurable_binMoment hB m).comp (measurable_const_smul _)
    rw [← poissonDirichletOneFactorialIntensity l hl (fun y => H ((1 - ∑ i, x i) • y))
      (hH.comp (measurable_const_smul _))]
    have he (a : LengthSequence) :
        tupleSum l (fun i => a i) (fun y => H ((1 - ∑ i, x i) • y)) =
          (mixedFactorial m (stickBinCounts B ((1 - ∑ i, x i) • a)) : ℝ≥0∞) := by
      rw [← tupleSum_binTest hδ hB]
      rfl
    simp_rw [he]
    rw [← lintegral_const_mul _ hm]
  · have hm (i : Fin r) : m i = 0 := by
      by_contra h
      have hne : Nonempty (Slots m) := ⟨⟨i, ⟨0, Nat.pos_of_ne_zero h⟩⟩⟩
      exact hl (Fintype.card_pos_iff.mpr hne)
    simp only [mixedFactorial, hm, Nat.descFactorial_zero, Finset.prod_const_one, Nat.cast_one,
      mul_one]
    exact (lintegral_selected (leftMeasure_fst hk) hG).trans
      (lintegral_selected (rightMeasure_fst k) hG).symm

private theorem measurableSet_antitoneLengths :
    MeasurableSet {a : LengthSequence | Antitone (fun i => a i)} := by
  rw [show {a : LengthSequence | Antitone (fun i => a i)} =
      ⋂ i : ℕ, ⋂ j : ℕ, {a : LengthSequence | i ≤ j → a j ≤ a i} by
    ext a
    simp [Antitone]]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i ≤ j
  · simp only [hij, true_implies]
    exact measurableSet_le (lp.lipschitzWith_one_eval 1 j).continuous.measurable
      (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  · simp [hij]

private theorem measurableSet_rankedPartition : MeasurableSet {a : LengthSequence | RankedPartition a} := by
  have hnonneg : MeasurableSet {a : LengthSequence | ∀ i, 0 ≤ a i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
      (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  have hsum : Measurable (fun a : LengthSequence => ∑' i, a i) := by
    apply measurable_of_tendsto_metrizable (f := fun n a => ∑ i ∈ Finset.range n, a i)
    · exact fun n => (Finset.range n).measurable_fun_sum fun i _ =>
        (lp.lipschitzWith_one_eval 1 i).continuous.measurable
    · rw [tendsto_pi_nhds]
      exact fun a => (lp.memℓp a).summable_of_one.hasSum.tendsto_sum_nat
  exact hnonneg.inter (measurableSet_antitoneLengths.inter (measurableSet_le hsum measurable_const))

private theorem ae_pd_ranked : ∀ᵐ a ∂PD, RankedPartition a := by
  have hant : ∀ᵐ a ∂PD, Antitone (fun i => a i) := by
    open ShiftLimits.ListsSpec in
    change ∀ᵐ a ∂(stickInputs : Measure (ℕ → ℝ)).map (fun v => rankedLengths (stickLengths v)),
      Antitone (fun i => a i)
    rw [ae_map_iff measurableRankedStickLengths.aemeasurable measurableSet_antitoneLengths]
    filter_upwards [ShiftLimits.ae_stickInputs_mem_openUnitInterval, stickLengthsPositiveMassOne] with v hv hp
    exact ShiftLimits.rankedLengths_antitone
      (ShiftLimits.stickLengths_memℓp (fun j => Ioo_subset_Icc_self (hv j))) (fun j => (hp.1 j).le)
  filter_upwards [hant, poissonDirichletOneParts] with a ha hp
  exact ⟨fun i => (hp.1 i).1.le, ha, hp.2.le⟩

private theorem ae_left_ranked (k : ℕ) : ∀ᵐ z ∂leftMeasure k, RankedPartition z.2 := by
  rw [leftMeasure, Measure.ae_sum_eq, eventually_iSup]
  intro e
  apply (ae_map_iff ((measurable_selectedLengths e).prodMk
    (measurable_remainingLengths e)).aemeasurable
    (p := fun z : Sample k => RankedPartition z.2)
    (measurableSet_rankedPartition.preimage measurable_snd)).mpr
  filter_upwards [poissonDirichletOneParts] with a ha
  exact remainingLengths_ranked e (fun i => (ha.1 i).1.le) ha.2.le

private theorem rankedPartition_smul {a : LengthSequence} (ha : RankedPartition a)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : RankedPartition (c • a) := by
  have h (i : ℕ) : (c • a) i = c * a i := congrFun (lp.coeFn_smul c a) i
  refine ⟨fun i => by rw [h]; exact mul_nonneg hc.1 (ha.1 i), ?_, ?_⟩
  · intro i j hij
    change (c • a) j ≤ (c • a) i
    rw [h, h]
    exact mul_le_mul_of_nonneg_left (ha.2.1 hij) hc.1
  · simp only [h, tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left ha.2.2 hc.1).trans (by simpa using hc.2)

private theorem ae_right_ranked (k : ℕ) : ∀ᵐ z ∂rightMeasure k, RankedPartition z.2 := by
  unfold rightMeasure
  apply (ae_map_iff (measurable_scaleSample k).aemeasurable
    (p := fun z : Sample k => RankedPartition z.2)
    (measurableSet_rankedPartition.preimage measurable_snd)).mpr
  apply (Measure.ae_prod_iff_ae_ae
    (p := fun z : Sample k => RankedPartition (scaleSample z).2)
    ((measurableSet_rankedPartition.preimage measurable_snd).preimage
      (measurable_scaleSample k))).mpr
  filter_upwards [ae_intensity_mem k] with x hx
  filter_upwards [ae_pd_ranked] with a ha
  have hs : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hx.1 i).le
  exact rankedPartition_smul ha ⟨sub_nonneg.mpr hx.2.le, sub_le_self _ hs⟩

/-- Multiplying by the product of the selected sizes cancels the reciprocal
density of the first marginal, so the joint measure has finite mass. -/
private def weightedMeasure {k : ℕ} (μ : Measure (Sample k)) : Measure (Sample k) :=
  μ.withDensity selectedWeight

private theorem weightedMeasure_finite {k : ℕ} {μ : Measure (Sample k)}
    (hμ : μ.map Prod.fst = simplexIntensity 0 k) : IsFiniteMeasure (weightedMeasure μ) := by
  refine ⟨?_⟩
  have h : weightedMeasure μ univ = simplexIntegral (s := k) 1 (fun _ => 1) := by
    rw [weightedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ z, weight z.1 ∂μ) = _
    rw [lintegral_selected hμ (measurable_weight k)]
    simpa only [mul_one] using lintegral_weight_simplex (k := k) (f := fun _ => 1) measurable_const
  rw [h]
  exact lt_of_le_of_lt
    (simplexIntegral_le_one (fun _ : Tuple k => le_rfl)) ENNReal.one_lt_top

private theorem weightedMeasures_eq {k : ℕ} (hk : 0 < k) :
    weightedMeasure (leftMeasure k) = weightedMeasure (rightMeasure k) := by
  let μ : FiniteMeasure (Sample k) := ⟨weightedMeasure (leftMeasure k),
    weightedMeasure_finite (leftMeasure_fst hk)⟩
  let ν : FiniteMeasure (Sample k) := ⟨weightedMeasure (rightMeasure k),
    weightedMeasure_finite (rightMeasure_fst k)⟩
  have heq : μ = ν := by
    apply restrictedPartitionLawDetermined k μ ν
    · exact (ae_left_ranked k).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    · exact (ae_right_ranked k).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    intro A hA δ hδ _ r B hB m
    let J : Sample k → ℝ≥0∞ := fun z =>
      A.indicator (fun _ => (mixedFactorial m (stickBinCounts B z.2) : ℝ≥0∞)) z.1
    have hJForm (z : Sample k) : J z = A.indicator 1 z.1 *
        (mixedFactorial m (stickBinCounts B z.2) : ℝ≥0∞) := by
      by_cases h : z.1 ∈ A <;> simp [J, h]
    have hJ : Measurable J := by
      rw [show J = _ from funext hJForm]
      exact ((measurable_const.indicator hA).comp measurable_fst).mul
        ((measurable_binMoment hB m).comp measurable_snd)
    have hf (z : Sample k) : J z < ∞ := by
      by_cases h : z.1 ∈ A <;> simp [J, h, ENNReal.natCast_lt_top]
    have hReal (z : Sample k) : (J z).toReal =
        A.indicator (fun _ => (mixedFactorial m (stickBinCounts B z.2) : ℝ)) z.1 := by
      by_cases h : z.1 ∈ A <;> simp [J, h]
    simp_rw [← hReal]
    rw [integral_toReal hJ.aemeasurable (ae_of_all _ hf),
      integral_toReal hJ.aemeasurable (ae_of_all _ hf)]
    congr 1
    change (∫⁻ z, J z ∂(leftMeasure k).withDensity selectedWeight) =
      ∫⁻ z, J z ∂(rightMeasure k).withDensity selectedWeight
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_selectedWeight k) hJ,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_selectedWeight k) hJ]
    have he (z : Sample k) : ((@selectedWeight k) * J) z =
      (weight z.1 * A.indicator 1 z.1) * (mixedFactorial m (stickBinCounts B z.2) : ℝ≥0∞) := by
      rw [Pi.mul_apply, hJForm, mul_assoc]
      rfl
    simp_rw [he]
    exact same_binMoments hk ((measurable_weight k).mul (measurable_const.indicator hA)) hδ hB m
  exact congrArg FiniteMeasure.toMeasure heq

private theorem ae_weight_ne_zero {k : ℕ} {μ : Measure (Sample k)}
    (hμ : μ.map Prod.fst = simplexIntensity 0 k) : ∀ᵐ z ∂μ, selectedWeight z ≠ 0 := by
  have h : ∀ᵐ x ∂μ.map Prod.fst, x ∈ simplex k 1 := hμ ▸ ae_intensity_mem k
  exact ((ae_map_iff measurable_fst.aemeasurable (measurableSet_simplex k 1)).mp h).mono
    fun _ hx => weight_pos hx.1

private theorem lintegral_unweight {k : ℕ} {μ : Measure (Sample k)}
    (hμ : μ.map Prod.fst = simplexIntensity 0 k) {F : Sample k → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂μ) = ∫⁻ z, (selectedWeight z)⁻¹ * F z ∂weightedMeasure μ := by
  rw [weightedMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_selectedWeight k)
    (g := fun z => (selectedWeight z)⁻¹ * F z) ((measurable_selectedWeight k).inv.mul hF)]
  apply lintegral_congr_ae
  filter_upwards [ae_weight_ne_zero hμ] with z hz
  change F z = selectedWeight z * ((selectedWeight z)⁻¹ * F z)
  rw [← mul_assoc, ENNReal.mul_inv_cancel hz (weight_ne_top z.1), one_mul]

/-- The ranked remainder in factorial sampling is an independent partition
scaled by the mass left after the ordered selection. -/
theorem poissonDirichletOneFactorialRemainder : PartitionRemainderSpec.factorialRemainderStatement := by
  intro k hk F hF
  change (∫⁻ a, ∑' e : Fin k ↪ ℕ, F (selectedLengths e a, remainingLengths e a) ∂PD) = _
  rw [← lintegral_leftMeasure hF, ← lintegral_rightMeasure hF,
    lintegral_unweight (leftMeasure_fst hk) hF, lintegral_unweight (rightMeasure_fst k) hF,
    weightedMeasures_eq hk]

end
end ComplexShiftLimits
