import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLogBridge
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeNorm
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Field.GeomSum

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction ComplexConjugate

namespace OrdinaryV89.AffineLogBridge

open AffineRecords AffineModelSpec AffineLogBridgeSpec CodingModelSpec CodingRawSpec

noncomputable section

variable {k : ℕ} {v : Factors k}

private theorem observable_bounds {s m : ℕ} (hs : 0 < s) (y : Record k) :
    0 ≤ observable v s m y ∧ observable v s m y ≤ 1 :=
  AffineCubeCs.intervalGowers_bounds _ _ hs fun i _ => (y.2.2.2 (first v) 1 i).property

private theorem continuous_observable (v : Factors k) {s m : ℕ} (hs : 0 < s) :
    Continuous (observable v s m) := by
  apply (AffineCubeNorm.intervalSeminorm (blockInterval m) hs).1.2.2.2.2.comp
  apply continuous_pi
  intro i
  unfold shiftedReading
  exact continuous_subtype_val.comp ((continuous_apply i).comp
    ((continuous_apply (1 : ℕ+)).comp ((continuous_apply (first v)).comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

private theorem observable_sample (v : Factors k) {s m : ℕ} (hs : 0 < s)
    (N : ℝ) (n : ℕ) (ζ : Phases k) :
    observable v s m (sample v N n ζ) = A s m (v.seq (first v)) n := by
  unfold observable A blockGowers
  have h1 : v.seq (first v) 1 = 1 := (v.completelyMultiplicative (first v)).1
  change LocalUniformity.CubeSpec.intervalGowers s (blockInterval m)
      (fun i => (ζ (first v) : ℂ) * conj (v.seq (first v) 1) *
        zeroExtend (v.seq (first v)) ((1 : ℤ) * (n : ℤ) + i)) = _
  simp only [h1, map_one, mul_one, one_mul]
  exact AffineCubeNorm.intervalUnitPhase _ _ _ hs (Circle.norm_coe _)

/-- Continuous on the compactified time coordinate and equal to the reciprocal
of the original time above one. -/
private def inverseWeight (x : ℝ) : ℝ := (1 - x) / max x (1 / 2)

private theorem inverseWeight_eq {y : PositiveRecord k} (hu : 1 < time y.val) :
    inverseWeight y.val.1 = (time y.val)⁻¹ := by
  have hd : 0 < 1 - (y.val.1 : ℝ) := sub_pos.mpr y.property.2
  have hhalf : (1 / 2 : ℝ) ≤ y.val.1 := by
    have := (lt_div_iff₀ hd).mp hu
    linarith
  simp only [inverseWeight, max_eq_left hhalf, time, inv_div]

private def test (v : Factors k) {s m : ℕ} (hs : 0 < s) : Record k →ᵇ ℝ where
  toFun y := observable v s m y * inverseWeight y.1
  continuous_toFun := (continuous_observable v hs).mul
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
      ((continuous_subtype_val.comp continuous_fst).max continuous_const)
      (fun y => ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _))))
  map_bounded' := ⟨2, fun x y => by
    have hb (z : Record k) : 0 ≤ observable v s m z * inverseWeight z.1 ∧
        observable v s m z * inverseWeight z.1 ≤ 2 := by
      have hz := observable_bounds (v := v) (m := m) hs z
      have hd : 0 < max (z.1 : ℝ) (1 / 2) :=
        (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)
      have hw : 0 ≤ inverseWeight z.1 := div_nonneg (sub_nonneg.mpr z.1.property.2) hd.le
      refine ⟨mul_nonneg hz.1 hw, (mul_le_of_le_one_left hw hz.2).trans ?_⟩
      apply (div_le_iff₀ hd).mpr
      linarith [z.1.property.1, le_max_right (z.1 : ℝ) (1 / 2)]
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hb x).1, (hb y).2], by linarith [(hb x).2, (hb y).1]⟩⟩

private theorem prefix_test_limit (M : Model v) (N : ℕ → ℝ) (hN : Realizes M N)
    (t : Cutoff) (f : Record k →ᵇ ℝ) :
    Tendsto (fun l => (⌊t.val * (4 * N l)⌋₊ : ℝ) / (4 * N l) *
      ∫ y, f y ∂finiteLaw v (N l) t.val) atTop
      (𝓝 (∫ y in M.prefixModel.toPrefixData.cutoffEvent t,
        f y.val ∂raw M.prefixModel.toPrefixData)) := by
  have h := (tendsto_nat_floor_mul_div_atTop t.property.le).comp
    (hN.1.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have e := h.mul (hN.2 t f)
  rw [compactLaw, integral_map measurable_subtype_coe.aemeasurable
    f.continuous.measurable.aestronglyMeasurable] at e
  rw [OrdinaryV89.CodingRaw.restrictRaw _ _, integral_smul_measure,
    ENNReal.toReal_ofReal t.property.le, smul_eq_mul]
  exact e

private theorem integral_finite_prefix (v : Factors k) {s m : ℕ} (hs : 0 < s)
    (N t : ℝ) :
    ∫ y, test v hs (m := m) y ∂finiteLaw v N t =
      (⌊4 * t * N⌋₊ : ℝ)⁻¹ * ∑ n ∈ prefixIndices (4 * t * N),
        A s m (v.seq (first v)) n *
          inverseWeight (sample v N n (1 : Phases k)).1 := by
  let f := test v hs (m := m)
  let S := prefixIndices (4 * t * N)
  let g := fun n : ℕ => A s m (v.seq (first v)) n *
    inverseWeight (sample v N n (1 : Phases k)).1
  change ∫ y, f y ∂finiteLaw v N t = _ * ∑ n ∈ S, g n
  unfold finiteLaw
  rw [integral_map (measurable_sample v N).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  have e (p : ℕ × Phases k) : f (sample v N p.1 p.2) = g p.1 := by
    change observable v s m (sample v N p.1 p.2) * _ = g p.1
    rw [observable_sample v hs]
    rfl
  simp_rw [e]
  rw [← integral_map measurable_fst.aemeasurable (measurable_of_countable g).aestronglyMeasurable,
    (measurePreserving_fst (μ := uniformOn (S : Set ℕ)) (ν := phaseLaw k)).map_eq]
  rw [uniformOn, ProbabilityTheory.cond, Measure.count_apply_finset' S.measurableSet, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, setIntegral_finset]
  · simp [S, prefixIndices, LocalUniformity.initialSegment, smul_eq_mul]
  · rw [← (S : Set ℕ).biUnion_of_singleton, integrableOn_finite_biUnion S.finite_toSet]
    exact fun i _ => integrableOn_singleton (by simp) (by simp)

private theorem positive_prefix_test (v : Factors k) {s m : ℕ} (hs : 0 < s)
    {N t : ℝ} (ht : 1 ≤ 4 * t * N) :
    (⌊t * (4 * N)⌋₊ : ℝ) / (4 * N) * (∫ y, test v hs (m := m) y ∂finiteLaw v N t) =
      ∑ n ∈ prefixIndices (t * (4 * N)),
        A s m (v.seq (first v)) n * inverseWeight (sample v N n (1 : Phases k)).1 /
          (4 * N) := by
  have e : 4 * t * N = t * (4 * N) := by ring
  rw [integral_finite_prefix v hs, e, ← Finset.sum_div]
  have hd : (⌊t * (4 * N)⌋₊ : ℝ) ≠ 0 := by
    rw [← e]
    exact Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr ht).ne'
  rw [div_eq_mul_inv, ← mul_assoc, mul_right_comm _ _ ((⌊t * (4 * N)⌋₊ : ℝ)⁻¹),
    mul_inv_cancel₀ hd, one_mul, mul_comm, ← div_eq_mul_inv]

private theorem cutoff_measurable (P : PrefixData (PositiveRecord k)) (t : Cutoff) :
    MeasurableSet (P.cutoffEvent t) := measurableSet_le P.measurable_u measurable_const

private theorem prefix_finite (P : PrefixData (PositiveRecord k)) (t : Cutoff) :
    IsFiniteMeasure ((raw P).restrict (P.cutoffEvent t)) := by
  let := P.probability t
  rw [OrdinaryV89.CodingRaw.restrictRaw P t]
  exact (P.M t).smul_finite ENNReal.ofReal_ne_top

-- Subtract prefix integrals to impose the open lower endpoint on the same test.
private theorem prefix_test_sub (M : Model v) {s m : ℕ} (hs : 0 < s) {R : ℝ}
    (hR : 2 < R) :
    let P := M.prefixModel.toPrefixData
    let f := test v hs (m := m)
    (∫ y in P.cutoffEvent ⟨R, by linarith⟩, f y.val ∂raw P) -
      (∫ y in P.cutoffEvent ⟨1, one_pos⟩, f y.val ∂raw P) = windowIntegral M s m R := by
  let P := M.prefixModel.toPrefixData
  let f := test v hs (m := m)
  let E := P.cutoffEvent ⟨R, by linarith⟩
  let D := P.cutoffEvent ⟨1, one_pos⟩
  have hD : MeasurableSet D := cutoff_measurable _ _
  let : IsFiniteMeasure ((raw P).restrict E) := prefix_finite _ _
  have hi : Integrable (fun y : PositiveRecord k => f y.val) ((raw P).restrict E) := by
    exact (integrable_map_measure f.continuous.measurable.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mp (f.integrable _)
  have he : D ∩ E = D := inter_eq_left.mpr (fun y (hy : P.u y ≤ 1) => show P.u y ≤ R by linarith)
  have hw : Dᶜ ∩ E = P.u ⁻¹' Ioc 1 R := by
    ext y
    change (¬ P.u y ≤ 1) ∧ P.u y ≤ R ↔ 1 < P.u y ∧ P.u y ≤ R
    rw [not_le]
  have ec := integral_add_compl hD hi
  rw [Measure.restrict_restrict hD, Measure.restrict_restrict hD.compl, he, hw] at ec
  change (∫ y in E, f y.val ∂raw P) - (∫ y in D, f y.val ∂raw P) = _
  rw [← ec, add_sub_cancel_left]
  apply setIntegral_congr_fun (measurableSet_Ioc.preimage P.measurable_u)
  intro y hy
  change observable v s m y.val * inverseWeight y.val.1 = observable v s m y.val / P.u y
  rw [inverseWeight_eq (by simpa only [← M.time_eq] using hy.1), ← M.time_eq, div_eq_mul_inv]

private theorem finite_test_sub (v : Factors k) {s m : ℕ} (hs : 0 < s) {R N : ℝ}
    (hR : 2 < R) (hN : 1 ≤ 4 * N) :
    (⌊R * (4 * N)⌋₊ : ℝ) / (4 * N) * (∫ y, test v hs (m := m) y ∂finiteLaw v N R) -
      (⌊1 * (4 * N)⌋₊ : ℝ) / (4 * N) * (∫ y, test v hs (m := m) y ∂finiteLaw v N 1) =
      ∑ n ∈ Finset.Ioc ⌊4 * N⌋₊ ⌊R * (4 * N)⌋₊, A s m (v.seq (first v)) n / (n : ℝ) := by
  classical
  have hpos : 0 < N := by linarith
  have hRN : 4 * N ≤ R * (4 * N) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  rw [positive_prefix_test v hs (by linarith : 1 ≤ 4 * R * N),
    positive_prefix_test v hs (by simpa using hN : 1 ≤ 4 * 1 * N), one_mul]
  have hsub : prefixIndices (4 * N) ⊆ prefixIndices (R * (4 * N)) := by
    intro n hn
    obtain ⟨hn', hnx⟩ := (mem_prefixIndices _ _).mp hn
    exact (mem_prefixIndices _ _).mpr ⟨hn', hnx.trans hRN⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have e : prefixIndices (R * (4 * N)) \ prefixIndices (4 * N) =
      Finset.Ioc ⌊4 * N⌋₊ ⌊R * (4 * N)⌋₊ := by
    ext n
    simp only [prefixIndices, LocalUniformity.initialSegment, Finset.mem_sdiff,
      Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [e]
  apply Finset.sum_congr rfl
  intro n hn
  have hlt : (4 * N) < (n : ℝ) :=
    (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hn).1
  have hnpos : 0 < n := Nat.cast_pos.mp (show 0 < (n : ℝ) by linarith)
  let y : PositiveRecord k :=
    ⟨sample v N n 1, sample_mem_positiveTime v N n 1 hpos hnpos⟩
  have ht : time y.val = n / (4 * N) := time_sample v N n 1 hpos
  change _ * inverseWeight y.val.1 / (4 * N) = _
  rw [inverseWeight_eq (by rw [ht]; exact (lt_div_iff₀ (by positivity)).mpr (by simpa)),
    ht, inv_div]
  field_simp

private theorem logWindow_tendsto (M : Model v) (N : ℕ → ℝ) (hN : Realizes M N)
    {s m : ℕ} (hs : 0 < s) {R : ℝ} (hR : 2 < R) :
    Tendsto (fun l => ∑ n ∈ Finset.Ioc ⌊4 * N l⌋₊ ⌊R * (4 * N l)⌋₊,
      A s m (v.seq (first v)) n / (n : ℝ)) atTop (𝓝 (windowIntegral M s m R)) := by
  have H := (prefix_test_limit M N hN ⟨R, by linarith⟩ (test v hs (m := m))).sub
    (prefix_test_limit M N hN ⟨1, one_pos⟩ (test v hs (m := m)))
  rw [prefix_test_sub M hs hR] at H
  refine H.congr' ?_
  filter_upwards [(hN.1.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).eventually_ge_atTop 1] with l hl
  exact finite_test_sub v hs hR hl


private theorem localNorm_bounds (v : Factors k) {s m : ℕ} (hs : 0 < s) (n : ℕ) :
    0 ≤ A s m (v.seq (first v)) n ∧ A s m (v.seq (first v)) n ≤ 1 := by
  rw [← observable_sample v hs 1 n 1]
  exact observable_bounds hs _

private theorem logAverage_nonneg (v : Factors k) {s m : ℕ} (hs : 0 < s)
    {R : ℝ} (hR : 1 < R) (x : ℝ) :
    0 ≤ logCubeAverage s m (v.seq (first v)) x R := by
  apply div_nonneg _ (Real.log_pos hR).le
  exact Finset.sum_nonneg fun n _ => div_nonneg (localNorm_bounds v hs n).1 (by positivity)

private theorem logAverage_bounded (v : Factors k) {s m : ℕ} (hs : 0 < s)
    {R : ℝ} (hR : 1 < R) {x : ℝ} (hx : 0 < x) :
    logCubeAverage s m (v.seq (first v)) x R ≤ R / Real.log R := by
  apply div_le_div_of_nonneg_right _ (Real.log_pos hR).le
  calc
    _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊R * x⌋₊, 1 / x := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' : x < (n : ℝ) := (Nat.floor_lt hx.le).mp (Finset.mem_Ioc.mp hn).1
      exact (div_le_div_of_nonneg_right (localNorm_bounds v hs n).2 (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one hx hn'.le)
    _ = ((Finset.Ioc ⌊x⌋₊ ⌊R * x⌋₊).card : ℝ) / x := by simp [div_eq_mul_inv]
    _ ≤ R := by
      apply (div_le_iff₀ hx).mpr
      rw [Nat.card_Ioc]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))

theorem logWindow : logWindowStatement := by
  intro k v M N hN s m R hs _ hR
  have hs' : 0 < s := by omega
  have H := logWindow_tendsto M N hN hs' (m := m) hR
  refine ⟨H, ?_⟩
  have hlog : 0 < Real.log R := Real.log_pos (by linarith)
  have hX := hN.1.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  let g := fun x => logCubeAverage s m (v.seq (first v)) x R
  have hg : Tendsto (g ∘ fun l => 4 * N l) atTop
      (𝓝 (windowIntegral M s m R / Real.log R)) :=
    H.div_const _
  have hupper : atTop.IsBoundedUnder (· ≤ ·) g :=
    isBoundedUnder_of_eventually_le (a := R / Real.log R)
      (eventually_atTop.2 ⟨1, fun x hx => logAverage_bounded v hs' (by linarith) (by linarith)⟩)
  have hlower : (map (fun l => 4 * N l) atTop).IsCoboundedUnder (· ≤ ·) g :=
    isCoboundedUnder_le_of_le _ fun x => logAverage_nonneg v hs' (by linarith) x
  have hle := hX.limsup_comp_le_limsup hlower hupper
  rw [hg.limsup_eq] at hle
  exact (div_le_iff₀ hlog).mp hle |>.trans_eq (mul_comm _ _)


private theorem dyadic_tail (a J : ℕ) (ha : a ≤ J + 1) :
    ∑ j ∈ Finset.Icc a J, ((2 : ℝ) ^ j)⁻¹ ≤ 2 / (2 : ℝ) ^ a := by
  have e : Finset.Icc a J = Finset.Ico a (J + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [e]
  simp_rw [← inv_pow]
  rw [geom_sum_Ico' (by norm_num : (2 : ℝ)⁻¹ ≠ 1) ha,
    show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, div_inv_eq_mul]
  simp only [inv_pow, div_eq_mul_inv]
  have h : 0 ≤ ((2 : ℝ) ^ (J + 1))⁻¹ := by positivity
  linarith

private theorem dyadic_weight (u : ℝ) (J : ℕ) :
    (∑ j ∈ Finset.Icc 1 J, if u ≤ (2 : ℝ) ^ j then ((2 : ℝ) ^ j)⁻¹ else 0) ≤
      if u ≤ 1 then 1 else 2 / u := by
  classical
  split_ifs with hu
  · calc
      _ ≤ ∑ j ∈ Finset.Icc 1 J, ((2 : ℝ) ^ j)⁻¹ :=
        Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, by positivity]
      _ ≤ 1 := by simpa using dyadic_tail 1 J (by omega)
  · let S := (Finset.Icc 1 J).filter fun j => u ≤ (2 : ℝ) ^ j
    rw [← Finset.sum_filter]
    change ∑ j ∈ S, ((2 : ℝ) ^ j)⁻¹ ≤ 2 / u
    by_cases hS : S.Nonempty
    · let a := S.min' hS
      have ha := Finset.mem_filter.mp (S.min'_mem hS)
      have haJ := (Finset.mem_Icc.mp ha.1).2
      calc
        _ ≤ ∑ j ∈ Finset.Icc a J, ((2 : ℝ) ^ j)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            exact Finset.mem_Icc.mpr ⟨S.min'_le j hj, (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2⟩
          · intros
            positivity
        _ ≤ 2 / (2 : ℝ) ^ a := dyadic_tail a J (by omega)
        _ ≤ 2 / u := div_le_div_of_nonneg_left (by norm_num) (by linarith) ha.2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      exact div_nonneg (by norm_num) (by linarith)

theorem dyadicSum : dyadicSumStatement := by
  classical
  intro k v M s m R hs _ hR
  have hs' : 0 < s := by omega
  let P := M.prefixModel.toPrefixData
  let J := ⌊Real.logb 2 R⌋₊
  let tR : Cutoff := ⟨R, by linarith⟩
  let E := P.cutoffEvent tR
  let D := P.cutoffEvent ⟨1, one_pos⟩
  let W := P.u ⁻¹' Ioc 1 R
  let μ := (raw P).restrict E
  let F := fun y : PositiveRecord k => observable v s m y.val
  let f := test v hs' (m := m)
  let T := fun j => P.cutoffEvent (dyadicCutoff j)
  let g := fun j => (T j).indicator (fun y => ((2 : ℝ) ^ j)⁻¹ * F y)
  let upper := D.indicator (fun _ => (1 : ℝ)) + W.indicator (fun y => 2 * f y.val)
  have hT (j) : MeasurableSet (T j) := cutoff_measurable P _
  have hD : MeasurableSet D := cutoff_measurable P _
  have hW : MeasurableSet W := measurableSet_Ioc.preimage P.measurable_u
  have hDE : D ⊆ E := fun y (hy : P.u y ≤ 1) => show P.u y ≤ R by linarith
  have hWE : W ⊆ E := fun y hy => (show P.u y ∈ Ioc 1 R from hy).2
  -- All dyadic prefixes are contained in the finite raw prefix at R.
  have hTE (j) (hj : j ∈ Finset.Icc 1 J) : T j ⊆ E := by
    have hlog : (j : ℝ) ≤ Real.logb 2 R :=
      (Nat.le_floor_iff (Real.logb_nonneg (by norm_num) (by linarith))).mp (Finset.mem_Icc.mp hj).2
    have hjR := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)).mp hlog
    rw [Real.rpow_natCast] at hjR
    exact fun y (hy : P.u y ≤ (2 : ℝ) ^ j) => hy.trans hjR
  have hrestr (B : Set (PositiveRecord k)) (hB : MeasurableSet B) (hBE : B ⊆ E) :
      μ.restrict B = (raw P).restrict B := by
    dsimp [μ]
    rw [Measure.restrict_restrict hB, inter_eq_left.mpr hBE]
  let : IsFiniteMeasure μ := prefix_finite P tR
  have hF : Integrable F μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact ((continuous_observable v hs').comp continuous_subtype_val).measurable.aestronglyMeasurable
    · exact ae_of_all _ fun y => by
        have hb := observable_bounds (v := v) (m := m) hs' y.val
        simpa [F, Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  have hf : Integrable (fun y : PositiveRecord k => f y.val) μ :=
    (integrable_map_measure f.continuous.measurable.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mp (f.integrable _)
  have hgi (j : ℕ) : Integrable (g j) μ := (hF.const_mul _).indicator (hT j)
  have hui : Integrable upper μ :=
    ((integrable_const _).indicator hD).add ((hf.const_mul _).indicator hW)
  have hgi_eq (j) (hj : j ∈ Finset.Icc 1 J) :
      ∫ y, g j y ∂μ = P.expectation (dyadicCutoff j) F := by
    dsimp only [g]
    rw [integral_indicator (hT j), hrestr _ (hT j) (hTE j hj)]
    change ∫ y, ((2 : ℝ) ^ j)⁻¹ * F y ∂(raw P).restrict (P.cutoffEvent _) = _
    rw [OrdinaryV89.CodingRaw.restrictRaw, integral_smul_measure, ENNReal.toReal_ofReal
      (dyadicCutoff j).property.le, smul_eq_mul, integral_const_mul]
    change (2 : ℝ) ^ j * (((2 : ℝ) ^ j)⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rfl
  have hupper_eq : ∫ y, upper y ∂μ = 1 + 2 * windowIntegral M s m R := by
    dsimp only [upper, Pi.add_apply]
    rw [integral_add ((integrable_const _).indicator hD)
      ((hf.const_mul _).indicator hW), integral_indicator hD, integral_indicator hW,
      hrestr _ hD hDE, hrestr _ hW hWE]
    have h1 : (∫ _ in D, (1 : ℝ) ∂raw P) = 1 := by
      let t : Cutoff := ⟨1, one_pos⟩
      let := P.probability t
      change ∫ _, (1 : ℝ) ∂(raw P).restrict (P.cutoffEvent t) = _
      rw [OrdinaryV89.CodingRaw.restrictRaw, integral_smul_measure]
      simp [t]
    rw [h1, integral_const_mul]
    apply congrArg (fun a : ℝ => 1 + 2 * a)
    apply setIntegral_congr_fun hW
    intro y hy
    have hu : 1 < P.u y := hy.1
    change F y * inverseWeight y.val.1 = F y / P.u y
    rw [inverseWeight_eq (by simpa only [← M.time_eq] using hu)]
    simp only [div_eq_mul_inv, ← M.time_eq]
    rfl
  change ∑ j ∈ Finset.Icc 1 J, P.expectation (dyadicCutoff j) F ≤ _
  have heq := Finset.sum_congr (s₁ := Finset.Icc 1 J) rfl hgi_eq
  rw [← heq, ← integral_finsetSum _ (fun j _ => hgi j), ← hupper_eq]
  apply integral_mono_ae (integrable_finsetSum _ fun j _ => hgi j) hui
  filter_upwards [ae_restrict_mem (cutoff_measurable P tR)] with y hy
  have hFy := observable_bounds (v := v) (m := m) hs' y.val
  have e : (∑ j ∈ Finset.Icc 1 J, g j y) =
      (∑ j ∈ Finset.Icc 1 J, if P.u y ≤ (2 : ℝ) ^ j then ((2 : ℝ) ^ j)⁻¹ else 0) * F y := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change (T j).indicator _ y = _
    by_cases hc : P.u y ≤ (2 : ℝ) ^ j
    · rw [indicator_of_mem (show y ∈ T j from hc), ite_eq_left hc]
    · rw [indicator_of_notMem (show y ∉ T j from hc), ite_eq_right hc, zero_mul]
  rw [e]
  refine (mul_le_mul_of_nonneg_right (dyadic_weight (P.u y) J) hFy.1).trans ?_
  by_cases hu : P.u y ≤ 1
  · rw [ite_eq_left hu, one_mul]
    have hnW : y ∉ W := fun hy => (not_lt_of_ge hu) hy.1
    simpa [upper, Pi.add_apply, indicator_of_mem (show y ∈ D from hu), indicator_of_notMem hnW, F]
      using hFy.2
  · rw [ite_eq_right hu]
    have hyW : y ∈ W := ⟨lt_of_not_ge hu, hy⟩
    simp only [upper, Pi.add_apply, indicator_of_notMem (show y ∉ D from hu),
      indicator_of_mem hyW, zero_add]
    change 2 / P.u y * F y ≤ 2 * (F y * inverseWeight y.val.1)
    rw [inverseWeight_eq (by simpa only [← M.time_eq] using hyW.1), ← M.time_eq]
    change 2 / P.u y * F y ≤ 2 * (F y * (P.u y)⁻¹)
    ring_nf
    exact le_rfl

end
end OrdinaryV89.AffineLogBridge
