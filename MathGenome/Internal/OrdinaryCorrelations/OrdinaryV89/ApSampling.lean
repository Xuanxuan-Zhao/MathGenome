import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSampling
import Mathlib.Analysis.SpecificLimits.Normed

namespace OrdinaryV89.ApSampling

open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Specs.OrdinaryV89.ApSampling

private instance : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw, Real.volume_Ico]

private theorem measurable_index (n : ℕ) : Measurable (dyadicIndex n) := by
  unfold dyadicIndex
  fun_prop

private theorem index_step (n : ℕ) (x : ℝ) :
    dyadicIndex (n + 1) x = 2 * dyadicIndex n x + digitValue (binaryDigit n x) := by
  have hlo := Int.floor_le ((2 : ℝ)^n * x)
  have hhi := Int.lt_floor_add_one ((2 : ℝ)^n * x)
  have hlo' := Int.floor_le ((2 : ℝ)^(n+1) * x)
  have hhi' := Int.lt_floor_add_one ((2 : ℝ)^(n+1) * x)
  rw [pow_succ] at hlo' hhi'
  have lo : 2 * dyadicIndex n x ≤ dyadicIndex (n+1) x := by
    by_contra! h
    have hh : dyadicIndex (n+1) x + 1 ≤ 2 * dyadicIndex n x := by omega
    have hc : (⌊(2:ℝ)^n * 2 * x⌋ : ℤ) + 1 ≤
        2 * ((⌊(2:ℝ)^n * x⌋ : ℤ) : ℝ) := by
      exact_mod_cast (by simpa only [dyadicIndex, pow_succ] using hh :
        ⌊(2:ℝ)^n * 2 * x⌋ + 1 ≤ 2 * ⌊(2:ℝ)^n * x⌋)
    linarith
  have hi : dyadicIndex (n+1) x ≤ 2 * dyadicIndex n x + 1 := by
    by_contra! h
    have hh : 2 * dyadicIndex n x + 2 ≤ dyadicIndex (n+1) x := by omega
    simp only [dyadicIndex, pow_succ] at hh
    have hh' : 2 * (⌊(2:ℝ)^n * x⌋ : ℤ) + 2 ≤ (⌊(2:ℝ)^n * 2 * x⌋ : ℤ) := hh
    have hc : 2 * ((⌊(2:ℝ)^n * x⌋ : ℤ) : ℝ) + 2 ≤ (⌊(2:ℝ)^n * 2 * x⌋ : ℤ) := by
      exact_mod_cast hh'
    linarith
  classical
  by_cases h : 2 * dyadicIndex n x < dyadicIndex (n+1) x
  · simp [binaryDigit, digitValue, h]
    omega
  · simp [binaryDigit, digitValue, h]
    omega

private theorem measurable_digit (n : ℕ) : Measurable (binaryDigit n) := by
  classical
  apply measurable_to_countable'
  intro b
  cases b
  · convert (measurableSet_le (measurable_index (n+1))
        (measurable_const.mul (measurable_index n) : Measurable (fun x => 2 * dyadicIndex n x))) using 1
    ext x
    simp [binaryDigit, not_lt]
  · convert (measurableSet_lt
        (measurable_const.mul (measurable_index n) : Measurable (fun x => 2 * dyadicIndex n x))
        (measurable_index (n+1))) using 1
    ext x
    simp [binaryDigit]

private theorem word_bounds (n : ℕ) (w : Fin n → Bool) :
    0 ≤ wordIndex n w ∧ wordIndex n w < (2 : ℤ)^n := by
  induction n with
  | zero => simp [wordIndex]
  | succ n ih =>
    have ⟨hl, hu⟩ := ih (fun i => w i.castSucc)
    simp only [wordIndex, pow_succ]
    cases w (Fin.last n) <;> simp [digitValue] <;> omega

private theorem index_eq_word {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ∀ (n : ℕ) (w : Fin n → Bool), dyadicIndex n x = wordIndex n w ↔
      ∀ i : Fin n, binaryDigit i x = w i := by
  intro n
  induction n with
  | zero =>
    intro w
    simp [dyadicIndex, wordIndex, Int.floor_eq_iff, hx.1, hx.2]
  | succ n ih =>
    intro w
    rw [index_step n x]
    simp only [wordIndex]
    constructor
    · intro he
      have hh : dyadicIndex n x = wordIndex n (fun i => w i.castSucc) ∧
          binaryDigit n x = w (Fin.last n) := by
        cases ha : binaryDigit n x <;> cases hb : w (Fin.last n) <;>
          simp [ha, hb, digitValue] at he ⊢ <;> omega
      exact Fin.lastCases hh.2 ((ih _).1 hh.1)
    · intro he
      rw [(ih _).2 (fun i => he i.castSucc)]
      exact congrArg (fun b => 2 * wordIndex n (fun i => w i.castSucc) + digitValue b)
        (he (Fin.last n))

private theorem cell_subset (n : ℕ) (w : Fin n → Bool) :
    Ico ((wordIndex n w : ℝ) / 2^n) (((wordIndex n w : ℝ) + 1) / 2^n) ⊆
      Ico (0 : ℝ) 1 := by
  have ⟨hl, hu⟩ := word_bounds n w
  have hu' : wordIndex n w + 1 ≤ (2 : ℤ)^n := by omega
  refine Ico_subset_Ico (div_nonneg (by exact_mod_cast hl) (by positivity)) ?_
  apply (div_le_iff₀ (by positivity)).2
  rw [one_mul]
  exact_mod_cast hu'

theorem dyadicCells : Specs.OrdinaryV89.ApSampling.dyadicCells := by
  intro n w
  have hcell : {x ∈ Ico (0 : ℝ) 1 | ∀ i : Fin n, binaryDigit i x = w i} =
      Ico ((wordIndex n w : ℝ) / 2^n) (((wordIndex n w : ℝ) + 1) / 2^n) := by
    ext x
    have hpow : (0 : ℝ) < 2^n := by positivity
    have hfloor : dyadicIndex n x = wordIndex n w ↔
        x ∈ Ico ((wordIndex n w : ℝ) / 2^n) (((wordIndex n w : ℝ) + 1) / 2^n) := by
      rw [dyadicIndex, Int.floor_eq_iff]
      simp only [mem_Ico, div_le_iff₀ hpow, lt_div_iff₀ hpow, mul_comm x]
    exact ⟨fun h => hfloor.1 ((index_eq_word h.1 n w).2 h.2),
      fun h => ⟨cell_subset n w h, (index_eq_word (cell_subset n w h) n w).1 (hfloor.2 h)⟩⟩
  refine ⟨hcell, ?_⟩
  rw [unitLaw, Measure.restrict_apply' measurableSet_Ico, inter_comm]
  change volume {x ∈ Ico (0 : ℝ) 1 | ∀ i : Fin n, binaryDigit i x = w i} = _
  rw [hcell, Real.volume_Ico]
  congr 1
  ring

theorem dyadicConvention : Specs.OrdinaryV89.ApSampling.dyadicConvention := by
  constructor
  · unfold unitLaw
    exact (countable_range _).measure_zero _
  · intro m k n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have index_exact (e : ℕ) :
        dyadicIndex (m + e) ((k : ℝ) / (2 : ℝ)^m) = (2 : ℤ)^e * k := by
      unfold dyadicIndex
      have he : (2 : ℝ)^(m + e) * ((k : ℝ) / (2 : ℝ)^m) =
          (((2 : ℤ)^e * k : ℤ) : ℝ) := by
        rw [pow_add]
        push_cast
        have hpow : (2 : ℝ)^m ≠ 0 := by positivity
        field_simp
      rw [he, Int.floor_intCast]
    have hnext : dyadicIndex (m + d + 1) ((k : ℝ) / (2 : ℝ)^m) =
        2 * dyadicIndex (m + d) ((k : ℝ) / (2 : ℝ)^m) := by
      rw [Nat.add_assoc, index_exact (d+1), index_exact d, pow_succ']
      ring
    simp [binaryDigit, hnext]

private instance : IsProbabilityMeasure fairBit := by
  unfold fairBit
  infer_instance

private theorem fairBit_singleton (b : Bool) : fairBit {b} = ENNReal.ofReal (1 / 2) := by
  cases b <;> norm_num [fairBit, bernoulliMeasure_apply, measurableSet_singleton,
    unitInterval.symm, unitInterval.toNNReal, ENNReal.ofReal] <;>
    apply congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
  all_goals
    apply NNReal.eq
    change (1 / 2 : ℝ) = ((1 / 2 : ℝ).toNNReal : ℝ)
    rw [Real.coe_toNNReal _ (by norm_num)]

private theorem prefix_law (n : ℕ) :
    unitLaw.map (fun x (i : Fin n) => binaryDigit i x) = Measure.pi (fun _ : Fin n => fairBit) := by
  apply Measure.ext_of_singleton
  intro w
  have hm : Measurable (fun (x : ℝ) (i : Fin n) => binaryDigit i.val x) :=
    measurable_pi_iff.2 (fun i => measurable_digit i.val)
  rw [Measure.map_apply hm (measurableSet_singleton w), Measure.pi_singleton]
  have he : (fun x (i : Fin n) => binaryDigit i x) ⁻¹' {w} =
      {x | ∀ i : Fin n, binaryDigit i x = w i} := by
    ext x
    simp [funext_iff]
  rw [he, (dyadicCells n w).2]
  simp only [fairBit_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  rw [div_pow, one_pow]

private theorem digit_law (n : ℕ) : unitLaw.map (binaryDigit n) = fairBit := by
  let i : Fin (n+1) := Fin.last n
  have he := (measurePreserving_eval (μ := fun _ : Fin (n+1) => fairBit) i).map_eq
  rw [← prefix_law, Measure.map_map (measurable_pi_apply i)
    (measurable_pi_iff.2 (fun j => measurable_digit j))] at he
  exact he

theorem independentFairDigits : Specs.OrdinaryV89.ApSampling.independentFairDigits := by
  refine ⟨measurable_digit, ?_, digit_law⟩
  apply iIndepFun_iff_finset.2
  intro s
  let N := s.sup id + 1
  let j (i : s) : Fin N := ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  have hj : Function.Injective j := fun i k h => Subtype.ext (congrArg Fin.val h)
  have hp : iIndepFun (fun (i : Fin N) => binaryDigit i.val) unitLaw := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun (i : Fin N) => (measurable_digit i.val).aemeasurable)).2
    rw [prefix_law]
    simp only [digit_law]
  exact hp.precomp (g := j) hj

private theorem digit_value_bounds (b : Bool) : 0 ≤ (digitValue b : ℝ) ∧ (digitValue b : ℝ) ≤ 1 := by
  cases b <;> norm_num [digitValue]

private theorem weight_hasSum : HasSum (fun n : ℕ => (1 / 2 : ℝ)^(n + 1)) 1 := by
  have h := (hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)).mul_left (1 / 2)
  simp only [pow_succ']
  convert h using 1
  norm_num

private theorem summable_digits (w : ℕ → Bool) :
    Summable (fun n : ℕ => (digitValue (w n) : ℝ) * (1 / 2)^(n + 1)) :=
  weight_hasSum.summable.of_nonneg_of_le
    (fun n => mul_nonneg (digit_value_bounds (w n)).1 (by positivity))
    (fun n => mul_le_of_le_one_left (by positivity) (digit_value_bounds (w n)).2)

private theorem measurable_value : Measurable binaryValue := by
  apply measurable_of_tendsto_metrizable
    (f := fun n (w : ℕ → Bool) => ∑ k ∈ Finset.range n, (digitValue (w k) : ℝ) * (1 / 2)^(k+1))
  · intro n
    exact Finset.measurable_sum _ fun k _ =>
      ((measurable_of_countable (fun b : Bool => (digitValue b : ℝ))).comp
        (measurable_pi_apply k)).mul_const _
  · exact tendsto_pi_nhds.2 fun w => (summable_digits w).hasSum.tendsto_sum_nat

private theorem value_bounds (w : ℕ → Bool) : binaryValue w ∈ Icc 0 1 := by
  refine ⟨tsum_nonneg (fun n => mul_nonneg (digit_value_bounds (w n)).1 (by positivity)), ?_⟩
  rw [← weight_hasSum.tsum_eq]
  exact (summable_digits w).tsum_le_tsum
    (fun n => mul_le_of_le_one_left (by positivity) (digit_value_bounds (w n)).2) weight_hasSum.summable

theorem binaryReconstruction : Specs.OrdinaryV89.ApSampling.binaryReconstruction := by
  intro x hx
  have eq_sum (n : ℕ) :
      (∑ k ∈ Finset.range n, (digitValue (binaryDigit k x) : ℝ) * (1 / 2)^(k+1)) =
        (dyadicIndex n x : ℝ) / 2^n := by
    induction n with
    | zero =>
      have hz : dyadicIndex 0 x = 0 := by
        simp [dyadicIndex, Int.floor_eq_iff, hx.1, hx.2]
      simp [hz]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, index_step, div_pow, one_pow, pow_succ (2 : ℝ)]
      push_cast
      have hn : (2 : ℝ)^n ≠ 0 := by positivity
      field_simp
  apply tendsto_nhds_unique ((summable_digits fun n => binaryDigit n x).hasSum.tendsto_sum_nat)
  have ht : Tendsto (fun n : ℕ => x - (1 / 2 : ℝ)^n) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    rw [eq_sum, div_pow, one_pow, sub_le_iff_le_add, ← add_div,
      le_div_iff₀ (by positivity : (0:ℝ) < 2^n), mul_comm x]
    exact (Int.lt_floor_add_one _).le
  · intro n
    dsimp only
    rw [eq_sum, div_le_iff₀ (by positivity : (0:ℝ) < 2^n), mul_comm x]
    exact Int.floor_le _

private theorem ae_unit : ∀ᵐ x ∂unitLaw, x ∈ Ico (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

private theorem bit_sequence_law :
    unitLaw.map (fun x n => binaryDigit n x) = infinitePi (fun _ : ℕ => fairBit) := by
  rw [independentFairDigits.2.1.map_fun_eq_infinitePi_map measurable_digit]
  simp only [digit_law]

private theorem value_law : (infinitePi (fun _ : ℕ => fairBit)).map binaryValue = unitLaw := by
  rw [← bit_sequence_law, Measure.map_map measurable_value (measurable_pi_iff.2 measurable_digit)]
  calc
    unitLaw.map (binaryValue ∘ fun x n => binaryDigit n x) =
        unitLaw.map id := Measure.map_congr (ae_unit.mono binaryReconstruction)
    _ = unitLaw := Measure.map_id

private noncomputable def normalizeEndpoint (y : ℝ) : ℝ := if y = 1 then 0 else y

private theorem measurable_normalize : Measurable normalizeEndpoint :=
  Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_id

private theorem normalized_value_law :
    (infinitePi (fun _ : ℕ => fairBit)).map (normalizeEndpoint ∘ binaryValue) = unitLaw := by
  rw [← Measure.map_map measurable_normalize measurable_value, value_law]
  calc
    unitLaw.map normalizeEndpoint = unitLaw.map id :=
      Measure.map_congr (ae_unit.mono (fun x hx => by simp [normalizeEndpoint, hx.2.ne]))
    _ = unitLaw := Measure.map_id

theorem independentUniformStreams : Specs.OrdinaryV89.ApSampling.independentUniformStreams := by
  intro ι positions hpositions
  let B (x : ℝ) (i : ι) (n : ℕ) := binaryDigit (positions (i,n)) x
  have mB (i : ι) : Measurable (fun x => B x i) :=
    measurable_pi_iff.2 (fun n => measurable_digit _)
  have mb : Measurable (fun x (p : ι × ℕ) => binaryDigit (positions p) x) :=
    measurable_pi_iff.2 (fun p => measurable_digit _)
  have hB : unitLaw.map B = infinitePi (fun _ : ι => infinitePi (fun _ : ℕ => fairBit)) := by
    have he : B = MeasurableEquiv.curry ι ℕ Bool ∘
        (fun x (p : ι × ℕ) => binaryDigit (positions p) x) := rfl
    rw [he, ← Measure.map_map (MeasurableEquiv.curry ι ℕ Bool).measurable mb]
    have hp : unitLaw.map (fun x (p : ι × ℕ) => binaryDigit (positions p) x) =
        infinitePi (fun _ : ι × ℕ => fairBit) := by
      rw [(independentFairDigits.2.1.precomp hpositions).map_fun_eq_infinitePi_map
        (fun p => measurable_digit (positions p))]
      simp only [digit_law]
    rw [hp]
    exact infinitePi_map_curry (fun (_ : ι) (_ : ℕ) => fairBit)
  have hrow (i : ι) : unitLaw.map (fun x => B x i) = infinitePi (fun _ : ℕ => fairBit) := by
    change unitLaw.map (Function.eval i ∘ B) = _
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.2 mB), hB,
      infinitePi_map_eval]
  have ms (i : ι) : Measurable (uniformStream positions i) :=
    (measurable_normalize.comp measurable_value).comp (mB i)
  have hlaw (i : ι) : unitLaw.map (uniformStream positions i) = unitLaw := by
    change unitLaw.map ((normalizeEndpoint ∘ binaryValue) ∘ fun x => B x i) = _
    rw [← Measure.map_map (measurable_normalize.comp measurable_value) (mB i), hrow,
      normalized_value_law]
  refine ⟨ms, ?_, ?_, ?_, hlaw⟩
  · intro i x
    have hv := value_bounds (B x i)
    change normalizeEndpoint (binaryValue (B x i)) ∈ Ico 0 1
    unfold normalizeEndpoint
    split_ifs with h
    · norm_num
    · exact ⟨hv.1, lt_of_le_of_ne hv.2 h⟩
  · intro i
    have hraw : unitLaw.map (binaryValue ∘ fun x => B x i) = unitLaw := by
      rw [← Measure.map_map measurable_value (mB i), hrow, value_law]
    have hae : ∀ᵐ x ∂unitLaw, (binaryValue ∘ fun x => B x i) x ∈ Ico 0 1 := by
      apply (ae_map_iff (measurable_value.comp (mB i)).aemeasurable measurableSet_Ico).1
      rw [hraw]
      exact ae_unit
    exact hae.mono fun x hx => ite_eq_right hx.2.ne
  · apply (iIndepFun_iff_map_fun_eq_infinitePi_map ms).2
    simp only [hlaw]
    let F (w : ι → ℕ → Bool) (i : ι) := normalizeEndpoint (binaryValue (w i))
    change unitLaw.map (F ∘ B) = _
    have mF : Measurable F := measurable_pi_iff.2 (fun i =>
      (measurable_normalize.comp measurable_value).comp (measurable_pi_apply i))
    rw [← Measure.map_map mF (measurable_pi_iff.2 mB), hB]
    exact (infinitePi_map_pi _ (fun _ => measurable_normalize.comp measurable_value)).trans
      (congrArg infinitePi (funext fun _ => normalized_value_law))

private theorem cumulative_succ (p : ℕ → ℝ) (n : ℕ) :
    cumulative p (n + 1) = cumulative p n + p n :=
  Finset.sum_range_succ p n

private theorem cumulative_mono {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) :
    Monotone (cumulative p) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cumulative_succ]
  exact le_add_of_nonneg_right (hp n)

private theorem cumulative_le_one {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (ht : HasSum p 1) (n : ℕ) : cumulative p n ≤ 1 :=
  le_of_tendsto_of_tendsto tendsto_const_nhds ht.tendsto_sum_nat
    (eventually_atTop.2 ⟨n, fun _ hk => cumulative_mono hp hk⟩)

private theorem exists_endpoint {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (ht : HasSum p 1) {x : ℝ} (hx : x < 1) : ∃ n, x < cumulative p (n + 1) := by
  have hev : ∀ᶠ n in atTop, x < cumulative p n := ht.tendsto_sum_nat.eventually (Ioi_mem_nhds hx)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨n, lt_of_lt_of_le hn (cumulative_mono hp (Nat.le_succ n))⟩

private theorem sample_eq_iff {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (ht : HasSum p 1) {x : ℝ} (hx : x < 1) (n : ℕ) :
    sample p x = n ↔ x < cumulative p (n + 1) ∧ (n = 0 ∨ cumulative p n ≤ x) := by
  classical
  have he := exists_endpoint hp ht hx
  rw [sample, dite_eq_left he, Nat.find_eq_iff he]
  simp only [not_lt]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hm
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr (hm n (Nat.lt_succ_self _))
  · rintro (rfl | h) m hm
    · omega
    · exact (cumulative_mono hp (by omega)).trans h

private theorem sample_eq_zero_of_one_le {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n)
    (ht : HasSum p 1) {x : ℝ} (hx : 1 ≤ x) : sample p x = 0 := by
  classical
  rw [sample, dite_eq_right]
  rintro ⟨n, hn⟩
  exact (not_lt_of_ge ((cumulative_le_one hp ht (n+1)).trans hx)) hn

private theorem sample_cell {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (ht : HasSum p 1)
    (n : ℕ) :
    {x ∈ Ico (0 : ℝ) 1 | sample p x = n} = Ico (cumulative p n) (cumulative p (n+1)) := by
  have hz : cumulative p 0 = 0 := by simp [cumulative]
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨hr, he | hl⟩ := (sample_eq_iff hp ht hx.2 n).1 hn
    · exact ⟨by simpa [he, hz] using hx.1, hr⟩
    · exact ⟨hl, hr⟩
  · intro hx
    have hx' : x ∈ Ico (0 : ℝ) 1 :=
      ⟨(hz ▸ cumulative_mono hp (Nat.zero_le n)).trans hx.1,
        hx.2.trans_le (cumulative_le_one hp ht (n+1))⟩
    exact ⟨hx', (sample_eq_iff hp ht hx'.2 n).2 ⟨hx.2, Or.inr hx.1⟩⟩

private theorem measurable_sample {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (ht : HasSum p 1) :
    Measurable (sample p) := by
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
    have he : sample p ⁻¹' {0} = Iio (cumulative p 1) ∪ Ici 1 := by
      ext x
      by_cases hx : x < 1
      · simp [sample_eq_iff hp ht hx, not_le_of_gt hx]
      · have hx' := le_of_not_gt hx
        simp [sample_eq_zero_of_one_le hp ht hx', hx']
    rw [he]
    exact measurableSet_Iio.union measurableSet_Ici
  | succ n =>
    have he : sample p ⁻¹' {n+1} = Ico (cumulative p (n+1)) (cumulative p (n+1+1)) := by
      ext x
      by_cases hx : x < 1
      · simp [sample_eq_iff hp ht hx, and_comm]
      · have hx' := le_of_not_gt hx
        have hc := (cumulative_le_one hp ht (n+1+1)).trans hx'
        simp [sample_eq_zero_of_one_le hp ht hx', not_lt_of_ge hc]
    rw [he]
    exact measurableSet_Ico

theorem countableSampling : Specs.OrdinaryV89.ApSampling.countableSampling := by
  intro p hp ht
  refine ⟨measurable_sample hp ht, fun n => ⟨sample_cell hp ht n, ?_⟩⟩
  rw [Measure.map_apply (measurable_sample hp ht) (measurableSet_singleton _),
    unitLaw, Measure.restrict_apply' measurableSet_Ico, inter_comm]
  change volume {x ∈ Ico (0 : ℝ) 1 | sample p x = n} = _
  rw [sample_cell hp ht, Real.volume_Ico, cumulative_succ, add_sub_cancel_left]

private theorem extend_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∀ n, 0 ≤ extendVector p n := by
  intro n
  unfold extendVector
  split_ifs with h
  · exact hp _
  · exact le_rfl

private theorem extend_hasSum {m : ℕ} {p : Fin m → ℝ} (ht : ∑ i, p i = 1) :
    HasSum (extendVector p) 1 := by
  have he : extendVector p = Function.extend (Fin.val : Fin m → ℕ) p 0 := by
    funext n
    unfold extendVector
    split_ifs with h
    · exact (Fin.val_injective.extend_apply p 0 ⟨n,h⟩).symm
    · symm
      apply Function.extend_apply' _ _ _
      rintro ⟨i, rfl⟩
      exact h i.isLt
  rw [he]
  exact (hasSum_extend_zero Fin.val_injective).2 (ht ▸ hasSum_fintype p)

private theorem sample_lt_size {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) {x : ℝ} (hx : x < 1) :
    sample (extendVector p) x < m := by
  have hc : cumulative (extendVector p) m = 1 := by
    rw [cumulative, ← Fin.sum_univ_eq_sum_range, ← ht]
    apply Finset.sum_congr rfl
    intro i _
    simp [extendVector, i.isLt]
  have hn := (sample_eq_iff (extend_nonneg hp) (extend_hasSum ht) hx _).1 rfl
  rcases hn.2 with he | he
  · have hm : m ≠ 0 := by
      intro hm
      subst m
      norm_num [cumulative] at hc
    omega
  · by_contra! h
    exact hx.not_ge (hc ▸ (cumulative_mono (extend_nonneg hp) h).trans he)

theorem finiteSampling : Specs.OrdinaryV89.ApSampling.finiteSampling := by
  intro m p hp ht
  let q := extendVector p
  let truncate (n : ℕ) : Fin (m+1) := if h : n < m+1 then ⟨n, h⟩ else 0
  have ms : Measurable (sampleFinite p) :=
    (measurable_of_countable truncate).comp (measurable_sample (extend_nonneg hp) (extend_hasSum ht))
  refine ⟨ms, fun i => ?_⟩
  have he : {x ∈ Ico (0 : ℝ) 1 | sampleFinite p x = i} =
      {x ∈ Ico (0 : ℝ) 1 | sample q x = i.val} := by
    ext x
    constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩
    · have hl := sample_lt_size hp ht hx.2
      exact congrArg Fin.val (by simpa [sampleFinite, hl] using h :
        (⟨sample q x, hl⟩ : Fin (m+1)) = i)
    · have hl := sample_lt_size hp ht hx.2
      simpa [sampleFinite, hl] using (Fin.ext h : (⟨sample q x, hl⟩ : Fin (m+1)) = i)
  refine ⟨he.trans (sample_cell (extend_nonneg hp) (extend_hasSum ht) i), ?_⟩
  rw [Measure.map_apply ms (measurableSet_singleton _),
    unitLaw, Measure.restrict_apply' measurableSet_Ico, inter_comm]
  change volume {x ∈ Ico (0 : ℝ) 1 | sampleFinite p x = i} = _
  rw [he, sample_cell (extend_nonneg hp) (extend_hasSum ht),
    Real.volume_Ico, cumulative_succ, add_sub_cancel_left]
  simp [extendVector, i.isLt]

theorem independentSamples : Specs.OrdinaryV89.ApSampling.independentSamples := by
  intro p hp ht
  obtain ⟨hm, _, _, hi, hl⟩ := independentUniformStreams Nat.pairEquiv Nat.pairEquiv.injective
  have ms (i : ℕ) := measurable_sample (hp i) (ht i)
  exact ⟨fun i => (ms i).comp (hm i), hi.comp (fun i => sample (p i)) ms,
    fun i n => by
      change (unitLaw.map (sample (p i) ∘ uniformStream Nat.pairEquiv i)) {n} = _
      rw [← Measure.map_map (ms i) (hm i), hl]
      exact ((countableSampling (p i) (hp i) (ht i)).2 n).2⟩

theorem independentPrimeDigits : Specs.OrdinaryV89.ApSampling.independentPrimeDigits := by
  have base (i : PrimeIndex × ℕ) : 0 < i.1.val := i.1.property.pos
  let m (i : PrimeIndex × ℕ) := i.1.val - 1
  have he (i : PrimeIndex × ℕ) : m i + 1 = i.1.val := Nat.sub_add_cancel (base i)
  let e (i : PrimeIndex × ℕ) : Fin (m i + 1) ≃ Fin i.1.val := finCongr (he i)
  let p (i : PrimeIndex × ℕ) (_ : Fin (m i + 1)) : ℝ := 1 / (i.1.val : ℝ)
  have hp (i : PrimeIndex × ℕ) (a : Fin (m i + 1)) : 0 ≤ p i a := by
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  have ht (i : PrimeIndex × ℕ) : ∑ a, p i a = 1 := by
    simp [p, he i, Nat.ne_of_gt (base i)]
  let positions (j : (PrimeIndex × ℕ) × ℕ) :=
    Nat.pairEquiv (Nat.pairEquiv (j.1.1.val, j.1.2), j.2)
  have hinj : Function.Injective positions := by
    intro a b h
    have h₁ := Nat.pairEquiv.injective h
    have h₂ := Nat.pairEquiv.injective (congrArg Prod.fst h₁)
    exact Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h₂)) (congrArg (Prod.snd : ℕ × ℕ → ℕ) h₂))
      (congrArg (Prod.snd : ℕ × ℕ → ℕ) h₁)
  obtain ⟨hm, _, _, hi, hl⟩ := independentUniformStreams positions hinj
  have hs (i : PrimeIndex × ℕ) := (finiteSampling (p i) (hp i) (ht i)).1
  have me (i : PrimeIndex × ℕ) : Measurable (e i) := measurable_of_countable _
  have mi (i : PrimeIndex × ℕ) := (me i).comp (hs i)
  refine ⟨fun i => (e i ∘ sampleFinite (p i)) ∘ uniformStream positions i,
    fun i => (mi i).comp (hm i), hi.comp _ mi, ?_⟩
  intro i a
  rw [← Measure.map_map (mi i) (hm i), hl, ← Measure.map_map (me i) (hs i),
    Measure.map_apply (me i) (measurableSet_singleton a)]
  have hpre : (e i) ⁻¹' {a} = {(e i).symm a} := by
    ext b
    simp [Equiv.eq_symm_apply]
  rw [hpre]
  exact ((finiteSampling (p i) (hp i) (ht i)).2 ((e i).symm a)).2

end OrdinaryV89.ApSampling
