import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Start
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Down
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace LocalUniformity.Start

noncomputable section

open StartSpec (IsSchedule stageLength)

private theorem length_strictMono : StrictMono stageLength :=
  Real.exp_strictMono.comp Real.exp_strictMono

private theorem backward_tendsto :
    Tendsto (fun t : ℝ => Real.log t ^ (2 : ℕ)) atTop atTop :=
  (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp Real.tendsto_log_atTop

private theorem schedule_exists {X H R : ℝ}
    (hR : 2 ≤ R)
    (hstep : ∀ s ≥ R, Real.log s ^ (2 : ℕ) ≤ s / 2)
    (hX : 1 < Real.log (Real.log (Real.log X)))
    (hH : stageLength R ≤ Real.sqrt H) :
    ∃ m t, IsSchedule X H m t := by
  let b : ℕ → ℝ := Nat.rec (Real.log (Real.log (Real.log X)))
    (fun _ s => Real.log s ^ (2 : ℕ))
  have hb (i : ℕ) : b (i + 1) = Real.log (b i) ^ (2 : ℕ) := rfl
  have large (i : ℕ) (hi : ¬ stageLength (b (i + 1)) ≤ Real.sqrt H) :
      R < b (i + 1) :=
    length_strictMono.lt_iff_lt.mp (hH.trans_lt (lt_of_not_ge hi))
  have hit : ∃ i : ℕ, stageLength (b (i + 1)) ≤ Real.sqrt H := by
    by_contra! h
    have drop (i : ℕ) : b (i + 1) ≤ b 1 - (i : ℝ) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.cast_succ, hb (i + 1)]
        have hi := large i (not_le.mpr (h i))
        linarith [hstep (b (i + 1)) hi.le]
    obtain ⟨i, hi⟩ := exists_nat_gt (b 1)
    linarith [drop i, large i (not_le.mpr (h i))]
  let m := Nat.find hit + 1
  let t := fun i => b (m - i)
  have hm : 0 < m := Nat.succ_pos _
  have ht (i : ℕ) (hi : i < m) : t i = Real.log (t (i + 1)) ^ (2 : ℕ) := by
    change b (m - i) = Real.log (b (m - (i + 1))) ^ (2 : ℕ)
    have he : m - i = (m - (i + 1)) + 1 := by omega
    rw [he, hb]
  have hbefore (i : ℕ) (hi : 0 < i) (him : i < m) :
      Real.sqrt H < stageLength (t i) := by
    have he : m - i = (m - i - 1) + 1 := by omega
    change Real.sqrt H < stageLength (b (m - i))
    rw [he]
    apply lt_of_not_ge (Nat.find_min hit (m := m - i - 1) ?_)
    dsimp [m] at *
    omega
  have htop : t m = Real.log (Real.log (Real.log X)) := by
    simp [t, b]
  have hone (i : ℕ) (hi : 0 < i) (him : i ≤ m) : 1 < t i := by
    rcases eq_or_lt_of_le him with rfl | hlt
    · rw [htop]; exact hX
    · exact (show 1 ≤ R by linarith).trans_lt
        (length_strictMono.lt_iff_lt.mp (hH.trans_lt (hbefore i hi hlt)))
  have hpos (i : ℕ) (hi : i ≤ m) : 0 < t i := by
    by_cases h : i = 0
    · subst i
      rw [ht 0 hm]
      exact sq_pos_of_pos (Real.log_pos (hone 1 (by decide) hm))
    · exact zero_lt_one.trans (hone i (Nat.pos_of_ne_zero h) hi)
  refine ⟨m, t, hm, htop, hpos, ?_, ?_, hbefore⟩
  · intro i hi
    refine ⟨ht i hi, ?_⟩
    rw [ht i hi, Real.sqrt_sq (Real.log_pos (hone (i + 1) (by omega) hi)).le,
      Real.exp_log (hpos _ hi)]
  · simpa only [t, Nat.sub_zero] using Nat.find_spec hit

theorem schedule : StartSpec.scheduleStatement := by
  classical
  intro X H hAdm
  rcases hAdm with ⟨hX, hH, hAdm⟩
  have htop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hX))
  have hsqrt := Real.tendsto_sqrt_atTop.comp hH
  have hsmall : ∀ᶠ s : ℝ in atTop, Real.log s ^ (2 : ℕ) ≤ s / 2 := by
    have hh := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
      (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hh, eventually_ge_atTop (0 : ℝ)] with s h hs
    simpa [Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg (sq_nonneg (Real.log s)),
      div_eq_mul_inv, mul_comm] using h
  obtain ⟨R, hR⟩ := eventually_atTop.1 hsmall
  have he : ∀ᶠ j in atTop, ∃ m t, IsSchedule (X j) (H j) m t := by
    filter_upwards [htop.eventually (eventually_gt_atTop 1),
      hsqrt.eventually (eventually_ge_atTop (stageLength (max 2 R)))] with j hj hk
    exact schedule_exists (le_max_left _ _) (fun s hs => hR s ((le_max_right _ _).trans hs)) hj hk
  let choose (j : ℕ) : ℕ × (ℕ → ℝ) :=
    if h : ∃ p : ℕ × (ℕ → ℝ), IsSchedule (X j) (H j) p.1 p.2
    then h.choose else (0, 0)
  have hc : ∀ᶠ j in atTop, IsSchedule (X j) (H j) (choose j).1 (choose j).2 := by
    filter_upwards [he] with j hj
    have h : ∃ p : ℕ × (ℕ → ℝ), IsSchedule (X j) (H j) p.1 p.2 := by
      rcases hj with ⟨m, t, ht⟩
      exact ⟨(m,t), ht⟩
    simpa only [choose, dite_eq_left h] using h.choose_spec
  refine ⟨fun j => (choose j).1, fun j => (choose j).2, ?_, ?_, hc⟩
  · apply tendsto_atTop.2
    intro A
    obtain ⟨S, hS⟩ := eventually_atTop.1
      (backward_tendsto.eventually (eventually_ge_atTop A))
    filter_upwards [hc, htop.eventually (eventually_ge_atTop S),
      hsqrt.eventually (eventually_ge_atTop (stageLength S))] with j hj htopj hHj
    rcases hj with ⟨hm, ht, _, hstep, _, hbefore⟩
    rw [(hstep 0 hm).1]
    apply hS
    rcases eq_or_lt_of_le (show 1 ≤ (choose j).1 from hm) with heq | hlt
    · simpa only [heq, Nat.zero_add, ht, Function.comp_apply] using htopj
    · exact (length_strictMono.lt_iff_lt.mp
        (hHj.trans_lt (hbefore 1 (by decide) hlt))).le
  · apply squeeze_zero' _ _ (tendsto_inv_atTop_zero.comp hsqrt)
    · filter_upwards [hAdm] with j hj
      exact div_nonneg (Real.exp_pos _).le hj.1.le
    · filter_upwards [hc, hAdm] with j hj hpos
      have hs := Real.sq_sqrt hpos.1.le
      have hs' := Real.sqrt_pos.2 hpos.1
      apply (div_le_div_of_nonneg_right hj.2.2.2.2.1 hpos.1.le).trans
      change Real.sqrt (H j) / H j ≤ (Real.sqrt (H j))⁻¹
      apply le_of_eq
      apply (div_eq_iff hpos.1.ne').2
      calc
        Real.sqrt (H j) = (Real.sqrt (H j))⁻¹ * (Real.sqrt (H j) * Real.sqrt (H j)) := by
          field_simp
        _ = (Real.sqrt (H j))⁻¹ * H j := by rw [← sq, hs]

universe u v

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}

private theorem extend_bound (r : ArithmeticSequence) (hr : OneBounded r) (n : ℤ) :
    ‖zeroExtend r n‖ ≤ 1 := by
  unfold zeroExtend
  split
  next h => exact hr _ (Int.pos_iff_toNat_pos.mp h)
  next => simp

private theorem sum_bound (s : Finset ℤ) (a : IntegerSequence)
    (ha : ∀ n ∈ s, ‖a n‖ ≤ 1) :
    ‖∑ n ∈ s, a n‖ ≤ (s.card : ℝ) := by
  exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum ha)

private theorem card_window (x V : ℝ) (hV : 0 ≤ V) :
    ((ShortInterval.mk x V).integers.card : ℝ) ≤ V + 1 := by
  have hf : ⌊x⌋ ≤ ⌊x + V⌋ := Int.floor_mono (le_add_of_nonneg_right hV)
  have hc := congrArg (fun z : ℤ => (z : ℝ)) (Int.card_Ioc_of_le _ _ hf)
  push_cast at hc
  change ((Finset.Ioc ⌊x⌋ ⌊x + V⌋).card : ℝ) ≤ V + 1
  rw [hc]
  linarith [Int.floor_le (x + V), Int.lt_floor_add_one x]

private theorem correlation_nonneg (F : M.Quotient → ℂ) (r : ArithmeticSequence)
    (x V : ℝ) : 0 ≤ AtomSpec.localCorrelation F r x V :=
  Real.iSup_nonneg fun _ => norm_nonneg _

private theorem correlation_bound (F : M.Quotient → ℂ) (r : ArithmeticSequence)
    (hF : ∀ z, ‖F z‖ ≤ 1) (hr : OneBounded r) (x V : ℝ) (hV : 0 ≤ V) :
    AtomSpec.localCorrelation F r x V ≤ V + 1 := by
  apply Real.iSup_le _ (by linarith)
  intro g
  exact (sum_bound _ _ (fun n _ => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (extend_bound r hr n)).trans
      (hF _))).trans (card_window x V hV)

private theorem sum_split (a : IntegerSequence) {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    (∑ n ∈ Finset.Ioc ⌊x⌋ ⌊z⌋, a n) =
      (∑ n ∈ Finset.Ioc ⌊x⌋ ⌊y⌋, a n) + ∑ n ∈ Finset.Ioc ⌊y⌋ ⌊z⌋, a n := by
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (Int.floor_mono hxy) (Int.floor_mono hyz),
    Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]

private theorem partition_bound (F : M.Quotient → ℂ) (r : ArithmeticSequence)
    (hF : ∀ z, ‖F z‖ ≤ 1) (hr : OneBounded r) {X H h x : ℝ}
    (hx : x ∈ Icc X (2 * X)) (hX : 0 < X) (hh : 0 < h) (hH : 0 < H) (hHX : H ≤ X) :
    let θ := h / X
    let K := ⌈H / h⌉₊
    let C := fun y => AtomSpec.localCorrelation F r y (θ * y)
    AtomSpec.localCorrelation F r x H ≤ (3 * h + 1) +
      ∑ i ∈ Finset.range K, (Icc X (3 * X)).indicator C ((1 + θ) ^ i * x) := by
  dsimp only
  let θ := h / X
  let K := ⌈H / h⌉₊
  let C := fun y => AtomSpec.localCorrelation F r y (θ * y)
  let y := fun i : ℕ => (1 + θ) ^ i * x
  have hθ : 0 < θ := div_pos hh hX
  have hxpos : 0 < x := hX.trans_le hx.1
  have hy0 : y 0 = x := by simp [y]
  have hym : Monotone y := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hij) hxpos.le
  have hys (i : ℕ) : y (i + 1) = y i + θ * y i := by
    dsimp [y]
    rw [pow_succ]
    ring
  have hyK : x + H ≤ y K := by
    have hK : H ≤ (K : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
    have hmin : h ≤ θ * x := (div_mul_cancel₀ h hX.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hx.1 hθ.le)
    have hb := mul_le_mul_of_nonneg_right (one_add_mul_le_pow (show -2 ≤ θ by linarith) K)
      hxpos.le
    have hhK := mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg K)
    dsimp [y]
    linarith only [hb, hK, hhK, show (1 + (K : ℝ) * θ) * x = x + (K : ℝ) * (θ * x) by ring]
  have hex : ∃ i : ℕ, x + H ≤ y (i + 1) := by
    have h := hym (Nat.le_succ K)
    exact ⟨K, hyK.trans h⟩
  let m := Nat.find hex
  have hmK : m ≤ K := Nat.find_min' hex (hyK.trans (hym (Nat.le_succ K)))
  have hmEnd : y m ≤ x + H := by
    cases hm : m with
    | zero => rw [hy0]; linarith
    | succ j =>
      exact (lt_of_not_ge (Nat.find_min hex (show j < Nat.find hex by
        change j < m
        omega))).le
  have ht : x + H - y m ≤ 3 * h := by
    have hm := Nat.find_spec hex
    change x + H ≤ y (m + 1) at hm
    rw [hys] at hm
    have htail : θ * y m ≤ 3 * h := calc
      _ ≤ θ * (3 * X) := mul_le_mul_of_nonneg_left (hmEnd.trans (by linarith [hx.2])) hθ.le
      _ = 3 * h := by dsimp [θ]; field_simp
    linarith
  apply Real.iSup_le _ (by
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      indicator_nonneg (fun y _ => correlation_nonneg F r y _) _))
  intro g
  let a : IntegerSequence := fun n => zeroExtend r n * AtomSpec.nilsequence F g n
  have ha n : ‖a n‖ ≤ 1 := by
    dsimp [a]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (extend_bound r hr n)).trans (hF _)
  have split (j : ℕ) :
      (∑ n ∈ Finset.Ioc ⌊x⌋ ⌊y j⌋, a n) =
        ∑ i ∈ Finset.range j, ∑ n ∈ (DownSpec.window θ (y i)).integers, a n := by
    induction j with
    | zero => simp [hy0]
    | succ j ih =>
      rw [Finset.sum_range_succ, ← ih, sum_split a
        (show x ≤ y j by simpa only [hy0] using hym (Nat.zero_le j)) (hym (Nat.le_succ j))]
      congr 1
      simp only [DownSpec.window, ShortInterval.integers, hys]
  have hsum :
      (∑ n ∈ (ShortInterval.mk x H).integers, a n) =
        (∑ i ∈ Finset.range m, ∑ n ∈ (DownSpec.window θ (y i)).integers, a n) +
          ∑ n ∈ Finset.Ioc ⌊y m⌋ ⌊x + H⌋, a n := by
    rw [ShortInterval.integers, sum_split a
      (show x ≤ y m by simpa only [hy0] using hym (Nat.zero_le m)) hmEnd, split]
  have hrest : ‖∑ n ∈ Finset.Ioc ⌊y m⌋ ⌊x + H⌋, a n‖ ≤ 3 * h + 1 := by
    have he : y m + (x + H - y m) = x + H := by ring
    have hc := card_window (y m) (x + H - y m) (sub_nonneg.mpr hmEnd)
    simp only [ShortInterval.integers, he] at hc
    exact (sum_bound _ _ (fun n _ => ha n)).trans (hc.trans (by linarith))
  have hf (i : ℕ) (hi : i ∈ Finset.range m) :
      ‖∑ n ∈ (DownSpec.window θ (y i)).integers, a n‖ ≤ (Icc X (3 * X)).indicator C (y i) := by
    have hix : x ≤ y i := by simpa only [hy0] using hym (Nat.zero_le i)
    have hiS : y i ∈ Icc X (3 * X) := ⟨hx.1.trans hix,
      (hym (Finset.mem_range.mp hi).le).trans (hmEnd.trans (by linarith [hx.2]))⟩
    rw [indicator_of_mem hiS]
    change _ ≤ ⨆ g' : M.AdaptedPolynomial, ‖∑ n ∈ (DownSpec.window θ (y i)).integers,
      zeroExtend r n * AtomSpec.nilsequence F g' n‖
    refine le_ciSup (f := fun g' : M.AdaptedPolynomial =>
      ‖∑ n ∈ (DownSpec.window θ (y i)).integers, zeroExtend r n * AtomSpec.nilsequence F g' n‖) ?_ g
    have hV : 0 ≤ θ * y i := mul_nonneg hθ.le (hxpos.le.trans hix)
    exact ⟨θ * y i + 1, fun z ⟨g', hg'⟩ => hg' ▸
      (sum_bound _ _ (fun n _ => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (extend_bound r hr n)).trans
          (hF _))).trans (card_window (y i) (θ * y i) hV)⟩
  change ‖∑ n ∈ (ShortInterval.mk x H).integers, a n‖ ≤ _
  rw [hsum]
  have hn (i : ℕ) : 0 ≤ (Icc X (3 * X)).indicator C (y i) :=
    indicator_nonneg (fun y _ => correlation_nonneg F r y (θ * y)) _
  calc
    _ ≤ ‖∑ i ∈ Finset.range m, ∑ n ∈ (DownSpec.window θ (y i)).integers, a n‖ +
        ‖∑ n ∈ Finset.Ioc ⌊y m⌋ ⌊x + H⌋, a n‖ := norm_add_le _ _
    _ ≤ (∑ i ∈ Finset.range m, (Icc X (3 * X)).indicator C (y i)) + (3 * h + 1) :=
      add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum hf)) hrest
    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hmK) (fun i _ _ => hn i)) _

private theorem localCorrelation_measurable (F : M.Quotient → ℂ)
    (r : ArithmeticSequence) (θ : ℝ) :
    Measurable (fun y => AtomSpec.localCorrelation F r y (θ * y)) := by
  let J : ℝ → Finset ℤ := fun y => (DownSpec.window θ y).integers
  have hJ : Measurable J := by
    have h := Sel.measurableWindows (ι := Unit) (fun y _ => DownSpec.window θ y)
      (fun _ => measurable_id) (fun _ => measurable_const.mul measurable_id)
    exact (measurable_pi_iff.mp h) ()
  apply Sel.fiberMeasurable J _ hJ
  intro s
  let D (g : M.AdaptedPolynomial) := ‖∑ n ∈ s, zeroExtend r n * AtomSpec.nilsequence F g n‖
  have he : (fun z : {y // J y = s} =>
      AtomSpec.localCorrelation F r z.val (θ * z.val)) = fun _ => ⨆ g, D g := by
    funext z
    unfold AtomSpec.localCorrelation
    change (⨆ g, ‖∑ n ∈ J z.val, zeroExtend r n * AtomSpec.nilsequence F g n‖) = _
    rw [z.property]
  rw [he]
  exact measurable_const

private theorem location_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : ℝ} (hX : 0 < X) (f : ℝ → E) :
    (∫ y in Icc X (3 * X), f y ∂QuantSpec.locationMeasure) =
      ∫ y in Icc X (3 * X), y⁻¹ • f y := by
  let w : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal z⁻¹
  have hw : Measurable w := by dsimp [w]; fun_prop
  unfold QuantSpec.locationMeasure
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hw
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f measurableSet_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  change (ENNReal.ofReal y⁻¹).toReal • f y = _
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hX.le.trans hy.1))]

private theorem integrated_partition (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable B F) (r : ArithmeticSequence) (hr : OneBounded r)
    {X H h : ℝ} (hh : 0 < h) (hhH : h ≤ H) (hHX : H ≤ X) :
    let θ := h / X
    let C := fun y => AtomSpec.localCorrelation F r y (θ * y)
    AtomSpec.localUniformity F r X H ≤ X * (3 * h + 1) +
      18 * X * H * (∫ y in Icc X (3 * X), C y / (θ * y) * y⁻¹) := by
  dsimp only
  let θ := h / X
  let C := fun y => AtomSpec.localCorrelation F r y (θ * y)
  let A := fun y => C y / (θ * y) * y⁻¹
  let S := Icc X (3 * X)
  let D := Icc X (2 * X)
  let K := ⌈H / h⌉₊
  have hH := hh.trans_le hhH
  have hX := hH.trans_le hHX
  have hθ : 0 < θ := div_pos hh hX
  have hmC : Measurable C := localCorrelation_measurable F r θ
  have hmA : Measurable A := by
    unfold A
    fun_prop
  have hy {y : ℝ} (hy : y ∈ S) : 0 < y := hX.trans_le hy.1
  have hlo {y : ℝ} (hy : y ∈ S) : h ≤ θ * y := by
    calc
      h = θ * X := (div_mul_cancel₀ _ hX.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hy.1 hθ.le
  have hhi {y : ℝ} (hy : y ∈ S) : θ * y ≤ 3 * h := by
    calc
      _ ≤ θ * (3 * X) := mul_le_mul_of_nonneg_left hy.2 hθ.le
      _ = 3 * h := by dsimp [θ]; field_simp
  have hCnon (y : ℝ) : 0 ≤ C y := correlation_nonneg F r y _
  have hCb {y : ℝ} (hy' : y ∈ S) : ‖C y‖ ≤ 3 * h + 1 := by
    rw [Real.norm_of_nonneg (hCnon y)]
    exact (correlation_bound F r hF.2.2 hr y _ (by positivity [hy hy'])).trans
      (add_le_add_left (hhi hy') 1)
  have hAint : IntegrableOn A S := by
    apply IntegrableOn.of_bound (C := (3 * h + 1) / h * X⁻¹) measure_Icc_lt_top
      hmA.aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [] with y hy'
    simp only [A, norm_mul, norm_div, norm_inv, Real.norm_of_nonneg (hy hy').le,
      Real.norm_of_nonneg hθ.le]
    exact mul_le_mul (div_le_div₀ (by positivity) (hCb hy') hh (hlo hy'))
      (inv_anti₀ hX hy'.1) (inv_nonneg.mpr (hy hy').le)
      (div_nonneg (by positivity) hh.le)
  have hCint : IntegrableOn C S := by
    apply IntegrableOn.of_bound (C := 3 * h + 1) measure_Icc_lt_top hmC.aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun _ hy' => hCb hy'
  have hg (i : ℕ) :
      Integrable (fun x => S.indicator C ((1 + θ) ^ i * x)) := by
    exact (hCint.integrable_indicator measurableSet_Icc).comp_mul_left'
      (pow_ne_zero _ (by positivity))
  have hgsum : Integrable (fun x => ∑ i ∈ Finset.range K, S.indicator C ((1 + θ) ^ i * x))
      (volume.restrict D) := integrable_finsetSum _ (fun i _ => (hg i).restrict)
  have hconst : IntegrableOn (fun _ : ℝ => 3 * h + 1) D :=
    integrableOn_const (ne_of_lt measure_Icc_lt_top)
  have hstep (i : ℕ) :
      (∫ x in D, S.indicator C ((1 + θ) ^ i * x)) ≤ ∫ y in S, C y := by
    have hnon (x : ℝ) : 0 ≤ S.indicator C ((1 + θ) ^ i * x) :=
      indicator_nonneg (fun y _ => hCnon y) _
    calc
      _ ≤ ∫ x, S.indicator C ((1 + θ) ^ i * x) :=
        setIntegral_le_integral (hg i) (Eventually.of_forall hnon)
      _ = |((1 + θ) ^ i)⁻¹| * (∫ y in S, C y) := by
        rw [Measure.integral_comp_mul_left, integral_indicator measurableSet_Icc, smul_eq_mul]
      _ ≤ _ := by
        have hq : 1 ≤ (1 + θ) ^ i := one_le_pow₀ (by linarith)
        rw [abs_of_nonneg (inv_nonneg.mpr (by positivity))]
        exact mul_le_of_le_one_left (integral_nonneg (fun _ => hCnon _))
          (inv_le_one_of_one_le₀ hq)
  have htoA : (∫ y in S, C y) ≤ (9 * X * h) * ∫ y in S, A y := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hCint (hAint.const_mul _) measurableSet_Icc
    intro y hy'
    have hθy : 0 < θ * y := mul_pos hθ (hy hy')
    have hbound : θ * y * y ≤ 9 * X * h := by
      calc
        _ ≤ (3 * h) * (3 * X) := mul_le_mul (hhi hy') hy'.2 (hy hy').le (by positivity)
        _ = _ := by ring
    dsimp [A]
    rw [← div_eq_mul_inv, div_div, ← mul_div_assoc, le_div_iff₀ (mul_pos hθy (hy hy'))]
    linarith only [mul_le_mul_of_nonneg_right hbound (hCnon y),
      show C y * (θ * y * y) = θ * y * y * C y by ring]
  have hk : (K : ℝ) ≤ 2 * (H / h) := by
    have hquot : 1 ≤ H / h := (le_div_iff₀ hh).2 (by simpa using hhH)
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ H / h by positivity)
    dsimp [K]
    linarith
  have hApos : 0 ≤ ∫ y in S, A y := by
    apply setIntegral_nonneg measurableSet_Icc
    intro y hy'
    exact mul_nonneg (div_nonneg (hCnon y) (by positivity [hy hy'])) (by positivity [hy hy'])
  unfold AtomSpec.localUniformity
  calc
    _ ≤ ∫ x in D, (3 * h + 1) + ∑ i ∈ Finset.range K, S.indicator C ((1 + θ) ^ i * x) :=
      setIntegral_mono_on ((Sel.localCorrelation B F hF r hr).2 X H hH hHX)
        (hconst.add hgsum) measurableSet_Icc
        (fun x hx => partition_bound F r hF.2.2 hr hx hX hh hH hHX)
    _ = X * (3 * h + 1) + ∑ i ∈ Finset.range K,
        ∫ x in D, S.indicator C ((1 + θ) ^ i * x) := by
      rw [integral_add hconst hgsum, integral_finsetSum _ (fun i _ => (hg i).restrict),
        setIntegral_const, smul_eq_mul]
      congr 1
      simp [D, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal, hX.le,
        show 2 * X - X = X by ring]
    _ ≤ X * (3 * h + 1) + (K : ℝ) * ∫ y in S, C y := by
      apply add_le_add_right
      simpa using (Finset.sum_le_sum (s := Finset.range K) (fun i _ => hstep i))
    _ ≤ _ := by
      apply add_le_add_right
      refine (mul_le_mul_of_nonneg_left htoA (Nat.cast_nonneg K)).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hApos
      calc
        _ ≤ (2 * (H / h)) * (9 * X * h) :=
          mul_le_mul_of_nonneg_right hk (by positivity)
        _ = 18 * X * H := by field_simp; ring

private theorem phase (z : ℂ) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (conjugate c * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  have hn := norm_ne_zero_iff.mpr hz
  refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hn]
  · change ((starRingEnd ℂ) (z / (‖z‖ : ℂ)) * z).re = _
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm _ z,
      Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re,
      pow_two, mul_div_cancel_right₀ _ hn]

private theorem select_test (F : M.Quotient → ℂ) (hF : ∀ z, ‖F z‖ ≤ 1)
    (r : ArithmeticSequence) (hr : OneBounded r) (θ ε : ℝ) (hε : 0 < ε) :
    ∃ a : DownSpec.Representative,
      DownSpec.measurableRepresentative a ∧
      (∀ y, sampleOn (DownSpec.window θ y) (a y) ∈
        AtomSpec.atomSet (AtomSpec.conjugateObservable F) (DownSpec.window θ y)) ∧
      ∀ y, AtomSpec.localCorrelation F r y (θ * y) - ε ≤
        (∑ n ∈ (DownSpec.window θ y).integers, zeroExtend r n * conjugate (a y n)).re := by
  classical
  let J : ℝ → Finset ℤ := fun y => (DownSpec.window θ y).integers
  let F' := AtomSpec.conjugateObservable F
  let T : (s : Finset ℤ) → Set (s → ℂ) :=
    fun s => {0} ∪ {a | ∃ (c : ℂ) (g : M.AdaptedPolynomial), ‖c‖ ≤ 1 ∧
      a = fun n : s => c * AtomSpec.nilsequence F' g n}
  let D (s : Finset ℤ) (_ : {y // J y = s}) (a : s → ℂ) :=
    (∑ n : s, zeroExtend r n * conjugate (a n)).re
  have hJ : Measurable J := by
    have h := Sel.measurableWindows (ι := Unit) (fun y _ => DownSpec.window θ y)
      (fun _ => measurable_id) (fun _ => measurable_const.mul measurable_id)
    exact (measurable_pi_iff.mp h) ()
  have hB (s : Finset ℤ) (a : s → ℂ) (ha : a ∈ T s) (n : s) : ‖a n‖ ≤ 1 := by
    rcases ha with h | ⟨c, g, hc, rfl⟩
    · have he : a = 0 := h
      simp [he]
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
        (by simpa [F', AtomSpec.nilsequence, AtomSpec.conjugateObservable, conjugate]
          using hF (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g (n.val : ℝ))))
  have hclose (s : Finset ℤ) : IsCompact (closure (T s)) := by
    apply (isCompact_closedBall (0 : s → ℂ) 1).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro a ha
    exact mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (hB s a ha))
  have hcont (s : Finset ℤ) (x : {y // J y = s}) : Continuous (D s x) := by
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun n _ =>
      continuous_const.mul (Complex.continuous_conj.comp (continuous_apply n)))
  have hne (s : Finset ℤ) : (T s).Nonempty := ⟨0, Or.inl rfl⟩
  obtain ⟨a, ha, _, hsel⟩ := Sel.windowSupSelection J T D hJ hne hclose hcont
    (fun _ _ => measurable_const) ε hε
  refine ⟨a, fun n => (measurable_pi_iff.mp ha) n, fun y => (hsel y).1, ?_⟩
  intro y
  have hb : BddAbove (range (fun t : T (J y) => D (J y) ⟨y, rfl⟩ t)) := by
    refine ⟨(J y).card, ?_⟩
    rintro _ ⟨t, rfl⟩
    apply (Complex.re_le_norm _).trans
    classical
    simpa only [D, Finset.card_univ, Fintype.card_coe] using
      (norm_sum_le _ (fun n : J y => zeroExtend r n * conjugate (t.val n))).trans
        (by
          simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (J y)))
            (g := fun _ => (1 : ℝ)) fun n _ => by
              rw [show ‖conjugate (t.val n)‖ = ‖t.val n‖ from Complex.norm_conj _]
              exact (mul_le_of_le_one_left (norm_nonneg _) (extend_bound r hr n)).trans
                (hB _ _ t.property n)))
  have hdom : AtomSpec.localCorrelation F r y (θ * y) ≤
      ⨆ t : T (J y), D (J y) ⟨y, rfl⟩ t := by
    apply Real.iSup_le _
    · have hz : (0 : J y → ℂ) ∈ T (J y) := Or.inl rfl
      simpa [D, conjugate] using le_ciSup hb ⟨0, hz⟩
    · intro g
      let z : ℂ := ∑ n ∈ J y, zeroExtend r n * AtomSpec.nilsequence F g n
      obtain ⟨c, hc, hphase⟩ := phase z
      let t : T (J y) := ⟨fun n => c * AtomSpec.nilsequence F' g n,
        Or.inr ⟨c, g, hc, rfl⟩⟩
      have he : D (J y) ⟨y, rfl⟩ t = ‖z‖ := by
        rw [← hphase]
        change (∑ n : J y, zeroExtend r n *
            (starRingEnd ℂ) (c * (starRingEnd ℂ) (AtomSpec.nilsequence F g n))).re = _
        congr 1
        simp only [map_mul, Complex.conj_conj]
        rw [show z = ∑ n : J y, zeroExtend r n * AtomSpec.nilsequence F g n from
          (Finset.sum_coe_sort _ _).symm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        change (zeroExtend r n) * ((starRingEnd ℂ) c * AtomSpec.nilsequence F g n) =
          (starRingEnd ℂ) c * (zeroExtend r n * AtomSpec.nilsequence F g n)
        ring
      exact he ▸ le_ciSup hb t
  have hfinal := (sub_le_sub_right hdom ε).trans (hsel y).2.le
  change _ ≤ (∑ n ∈ J y, zeroExtend r n * conjugate (a y n)).re
  rw [← Finset.sum_coe_sort]
  exact hfinal

private theorem test_of_bias (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable B F) (r : ArithmeticSequence) (hr : OneBounded r)
    {X H h η : ℝ} (hη : 0 < η) (hh : 0 < h) (hhH : h ≤ H) (hHX : H ≤ X)
    (htail : 3 * h + 1 ≤ η * H / 2)
    (hbias : η * X * H ≤ AtomSpec.localUniformity F r X H) :
    let θ := h / X
    ∃ a : DownSpec.Representative,
      DownSpec.isUnitTest (AtomSpec.conjugateObservable F) θ X 1 1 1 3 a ∧
      η / 100 ≤ ‖DownSpec.pairing θ (fun _ => 1) (fun _ => zeroExtend r) a‖ := by
  classical
  dsimp only
  let θ := h / X
  let ε := η * h / 1000
  let S := Icc X (3 * X)
  let C := fun y => AtomSpec.localCorrelation F r y (θ * y)
  let A := fun y => C y / (θ * y) * y⁻¹
  have hX : 0 < X := hh.trans_le (hhH.trans hHX)
  have hθ : 0 < θ := div_pos hh hX
  have hSpos {y : ℝ} (hy : y ∈ S) : 0 < y := hX.trans_le hy.1
  have hlength {y : ℝ} (hy : y ∈ S) : h ≤ θ * y :=
    (div_mul_cancel₀ _ hX.ne').symm.le.trans (mul_le_mul_of_nonneg_left hy.1 hθ.le)
  have hupper {y : ℝ} (hy : y ∈ S) : θ * y ≤ 3 * h := by
    calc
      _ ≤ θ * (3 * X) := mul_le_mul_of_nonneg_left hy.2 hθ.le
      _ = 3 * h := by dsimp [θ]; field_simp
  have hA : η / 36 ≤ ∫ y in S, A y := by
    have hb := hbias.trans (integrated_partition B F hF r hr hh hhH hHX)
    change η * X * H ≤ X * (3 * h + 1) + 18 * X * H * (∫ y in S, A y) at hb
    by_contra! hc
    linarith only [hb, mul_le_mul_of_nonneg_left htail hX.le,
      mul_lt_mul_of_pos_left hc (show 0 < 18 * X * H by positivity [hh.trans_le hhH]),
      show X * (η * H / 2) + 18 * X * H * (η / 36) = η * X * H by ring]
  obtain ⟨b, hb, hba, hnear⟩ := select_test F hF.2.2 r hr θ ε (by positivity)
  let a : DownSpec.Representative := S.indicator b
  have hameas : DownSpec.measurableRepresentative a := by
    intro n
    have he : (fun y => a y n) = S.indicator (fun y => b y n) := by
      funext y
      by_cases hy : y ∈ S <;> simp [a, hy]
    rw [he]
    exact (hb n).indicator measurableSet_Icc
  have hasupp : DownSpec.supportedOn θ a S := by
    intro y hy n _
    simp [a, hy]
  let F' := AtomSpec.conjugateObservable F
  have haAtom (y : ℝ) : sampleOn (DownSpec.window θ y) (a y) ∈
      AtomSpec.atomSet F' (DownSpec.window θ y) := by
    by_cases hy : y ∈ S
    · simpa [a, hy] using hba y
    · have he : a y = 0 := indicator_of_notMem hy _
      rw [he]
      exact Atoms.zeroAtom F' (DownSpec.window θ y)
  have haHull (y : ℝ) : sampleOn (DownSpec.window θ y) (a y) ∈
      AtomSpec.closedAtomHull F' (DownSpec.window θ y) :=
    subset_closure (subset_convexHull ℝ _ (haAtom y))
  refine ⟨a, ⟨hameas, ?_, fun y _ => haHull y⟩, ?_⟩
  · simpa [DownSpec.levelScale, QuantSpec.locationRange, S] using hasupp
  let P := DownSpec.pairingIntegrand θ (fun _ => 1) (fun _ => zeroExtend r) a
  let G : ℝ → ℂ := fun y => y⁻¹ • P y
  have hPr : DownSpec.pairing θ (fun _ => 1) (fun _ => zeroExtend r) a = ∫ y in S, P y
      ∂QuantSpec.locationMeasure := by
    apply Down.pairingRestrict _ _ _ _ _ measurableSet_Icc (fun y hy => hSpos hy)
    intro y _ hy
    change y ∉ S at hy
    have he : a y = 0 := indicator_of_notMem hy _
    simp [DownSpec.pairingIntegrand, he, ShortInterval.average, conjugate]
  rw [hPr, location_integral hX]
  change η / 100 ≤ ‖∫ y in S, G y‖
  have hpM : Measurable P := by
    exact Sel.windowAverage (DownSpec.window θ) _ _ measurable_id
      (measurable_const.mul measurable_id) (fun _ => measurable_const)
      (fun n => measurable_const.mul (Complex.continuous_conj.measurable.comp (hameas n)))
  have hG : IntegrableOn G S := by
    apply IntegrableOn.of_bound (C := X⁻¹ * ((3 * h + 1) / h)) measure_Icc_lt_top
      (measurable_id.inv.smul hpM).aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [] with y hy
    have hpos := hSpos hy
    have hpos' : 0 < θ * y := mul_pos hθ hpos
    have hterm (n : ℤ) (hn : n ∈ (DownSpec.window θ y).integers) :
        ‖zeroExtend r n * conjugate (a y n)‖ ≤ 1 := by
      rw [norm_mul, show ‖conjugate (a y n)‖ = ‖a y n‖ from Complex.norm_conj _]
      exact (mul_le_of_le_one_left (norm_nonneg _) (extend_bound r hr n)).trans
        (Atoms.closedAtomHullUnitBound B F' (DownSpec.window θ y)
          (Atoms.conjugateFixedObservable B F hF) _ (haHull y) ⟨n, hn⟩)
    have hsum := (sum_bound _ _ hterm).trans
      ((card_window y (θ * y) hpos'.le).trans (add_le_add_left (hupper hy) 1))
    have hp : ‖P y‖ ≤ (3 * h + 1) / h := by
      dsimp [P, DownSpec.pairingIntegrand]
      rw [unweighted_average, norm_div, Complex.norm_real,
        show (DownSpec.window θ y).length = θ * y from rfl, Real.norm_of_nonneg hpos'.le]
      exact div_le_div₀ (by positivity) hsum hh (hlength hy)
    change ‖y⁻¹ • P y‖ ≤ _
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
    exact mul_le_mul (inv_anti₀ hX hy.1) hp (norm_nonneg _) (inv_nonneg.mpr hX.le)
  let E : ℝ := η / (1000 * X)
  have hE (y : ℝ) (hy : y ∈ S) : ε / (θ * y) * y⁻¹ ≤ E := by
    have hε : 0 ≤ ε := by positivity
    calc
      _ ≤ (ε / h) * X⁻¹ := mul_le_mul (div_le_div_of_nonneg_left hε hh (hlength hy))
        (inv_anti₀ hX hy.1) (inv_nonneg.mpr (hSpos hy).le) (div_nonneg hε hh.le)
      _ = E := by dsimp [ε, E]; field_simp
  have hpoint (y : ℝ) (hy : y ∈ S) : A y - E ≤ (G y).re := by
    have h := hnear y
    have he : a y = b y := indicator_of_mem hy _
    rw [← he] at h
    have hpos := hSpos hy
    have hpos' : 0 < θ * y := mul_pos hθ hpos
    have hd := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h hpos'.le) (inv_nonneg.mpr hpos.le)
    have hrew : (G y).re =
        (∑ n ∈ (DownSpec.window θ y).integers, zeroExtend r n * conjugate (a y n)).re /
          (θ * y) * y⁻¹ := by
      change (y⁻¹ • (DownSpec.window θ y).average
        (fun n => zeroExtend r n * conjugate (a y n))).re = _
      rw [unweighted_average, Complex.smul_re, Complex.div_ofReal_re]
      exact mul_comm _ _
    rw [hrew]
    dsimp [A, C]
    rw [sub_div, sub_mul] at hd
    linarith only [hd, hE y hy]
  have hAm : Measurable A := by
    have hCm : Measurable C := localCorrelation_measurable F r θ
    unfold A
    fun_prop
  have hAi : IntegrableOn A S := by
    apply IntegrableOn.of_bound (C := (3 * h + 1) / h * X⁻¹) measure_Icc_lt_top
      hAm.aestronglyMeasurable
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [] with y hy
    have hpos := hSpos hy
    have hc : ‖C y‖ ≤ 3 * h + 1 := by
      rw [Real.norm_of_nonneg (correlation_nonneg F r y _)]
      exact (correlation_bound F r hF.2.2 hr y _ (mul_nonneg hθ.le hpos.le)).trans
        (add_le_add_left (hupper hy) 1)
    simp only [A, norm_mul, norm_div, norm_inv, Real.norm_of_nonneg hpos.le,
      Real.norm_of_nonneg hθ.le]
    exact mul_le_mul (div_le_div₀ (by positivity) hc hh (hlength hy)) (inv_anti₀ hX hy.1)
      (inv_nonneg.mpr hpos.le) (by positivity)
  have hEi : IntegrableOn (fun _ : ℝ => E) S := integrableOn_const (ne_of_lt measure_Icc_lt_top)
  have hvol : (∫ _ in S, E) = η / 500 := by
    rw [setIntegral_const, smul_eq_mul]
    have he : volume.real S = 2 * X := by
      simp [S, measureReal_def, Real.volume_Icc,
        show 3 * X - X = 2 * X by ring, hX.le]
    rw [he]
    dsimp [E]
    field_simp
    norm_num
  have hReal := hG.re
  change IntegrableOn (fun y => (G y).re) S at hReal
  have hcomp := setIntegral_mono_on (hAi.sub hEi) hReal measurableSet_Icc hpoint
  change (∫ y in S, A y - E) ≤ ∫ y in S, RCLike.re (G y) at hcomp
  rw [integral_sub hAi hEi, hvol, integral_re hG] at hcomp
  change (∫ y in S, A y) - η / 500 ≤ (∫ y in S, G y).re at hcomp
  exact (show η / 100 ≤ (∫ y in S, G y).re by linarith only [hA, hcomp, hη]).trans
    (Complex.re_le_norm _)

theorem initialTest : StartSpec.initialTestStatement.{u,v} := by
  intro N k d M B F hF η hη
  refine ⟨η / 100, by positivity, ?_⟩
  intro X H r hAdm hb
  obtain ⟨m, t, ht, hh, hs⟩ := schedule X H hAdm
  refine ⟨m, t, ht, hh, ?_⟩
  have hsmall := hh.eventually (gt_mem_nhds (show (0 : ℝ) < min 1 (η / 8) by positivity))
  filter_upwards [hs, hb, hAdm.2.2, hsmall] with j hsj hbj haj hsj'
  let h := stageLength (t j 0)
  have hp : 0 < h := Real.exp_pos _
  have hlarge : 1 ≤ h := Real.one_le_exp (Real.exp_pos _).le
  have hsmall' : h / H j ≤ min 1 (η / 8) := hsj'.le
  have hhH : h ≤ H j := by
    simpa using (div_le_iff₀ haj.1).mp (hsmall'.trans (min_le_left _ _))
  have hbound : h ≤ η / 8 * H j :=
    (div_le_iff₀ haj.1).mp (hsmall'.trans (min_le_right _ _))
  have htail : 3 * h + 1 ≤ η * H j / 2 := by
    linarith only [hlarge, hbound, show 4 * (η / 8 * H j) = η * H j / 2 by ring]
  exact ⟨hsj, test_of_bias B F hF _ hbj.1 hη hp hhH haj.2 htail hbj.2⟩

end

end LocalUniformity.Start
