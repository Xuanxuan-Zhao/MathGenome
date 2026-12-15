import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PointPiece
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ConcatEntropy

open Filter Set
open scoped Topology BigOperators ENat

namespace OrdinaryV89.PointPiece

noncomputable section

private def singlePartition (N : ℕ) : IntervalPartition N where
  intervals := if h : 0 < N then {⟨1, N, h⟩} else ∅
  disjoint := by
    classical
    split <;> simp
  cover := by
    classical
    split
    · simp [IntegerInterval.indices, LocalUniformity.initialSegment]
    · rename_i h
      have : N = 0 := by omega
      subst N
      simp [LocalUniformity.initialSegment]

private theorem piecewise_to_pointwise {b : ArithmeticSequence} (h : M.{u} b) : O.{u} b := by
  intro Y _ _ _ T hT he f y
  have hp : BoundedPeriodic (fun _ => (1 : ℂ)) :=
    ⟨⟨1, zero_le_one, by simp⟩, ⟨1, Nat.one_pos, by simp⟩⟩
  have hc : SublinearPartitionCount singlePartition := by
    unfold SublinearPartitionCount
    apply (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      |>.congr' 
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    simp [singlePartition, hN]
  have ht := h Y T hT he f _ hp singlePartition hc
  have hn : Tendsto (fun N => ‖orbitAverage T b f y N‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro N
    by_cases hN : 0 < N
    · simp only [piecewiseAverage, singlePartition, dite_eq_left hN, Finset.sum_singleton]
      rw [orbitAverage, norm_div, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      have hb : BddAbove (Set.range fun z : Y =>
          ‖∑ n ∈ Finset.Icc 1 N, b n * f ((T^[n - 1]) z)‖) := by
        have hh : Continuous (fun z : Y =>
            ‖∑ n ∈ Finset.Icc 1 N, b n * f ((T^[n - 1]) z)‖) :=
          (continuous_finsetSum _ fun n _ => continuous_const.mul
            (f.continuous.comp (hT.iterate _))).norm
        exact (isCompact_range hh).bddAbove
      simp only [IntegerInterval.indices, one_mul]
      refine le_trans (le_of_eq ?_) (le_ciSup hb (T y))
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : (n - 1).succ = n := by
        have := (Finset.mem_Icc.mp hn).1
        omega
      rw [← Function.iterate_succ_apply, hn']
    · have : N = 0 := by omega
      subst N
      simp [orbitAverage, piecewiseAverage]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hn

private theorem interval_mem_prefix {N : ℕ} (P : IntervalPartition N)
    {I : IntegerInterval} (hI : I ∈ P.intervals) {n : ℕ} (hn : n ∈ I.indices) :
    n ∈ LocalUniformity.initialSegment N := by
  rw [← P.cover]
  exact Finset.mem_biUnion.mpr ⟨I, hI, hn⟩

private theorem exists_interval {N n : ℕ} (P : IntervalPartition N)
    (hn : n ∈ LocalUniformity.initialSegment N) :
    ∃ I, I ∈ P.intervals ∧ n ∈ I.indices := by
  rwa [← P.cover, Finset.mem_biUnion] at hn

private theorem interval_unique {N n : ℕ} (P : IntervalPartition N)
    {I J : IntegerInterval} (hI : I ∈ P.intervals) (hJ : J ∈ P.intervals)
    (hi : n ∈ I.indices) (hj : n ∈ J.indices) : I = J := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint hI hJ hne) hi hj

private theorem unit_phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨(star z) / (‖z‖ : ℂ), ?_, ?_⟩
  · simp [Complex.norm_real, hn]
  · change (starRingEnd ℂ) z / (‖z‖ : ℂ) * z = _
    rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) z), Complex.mul_conj]
    rw [← Complex.sq_norm, Complex.ofReal_pow]
    rw [pow_two, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hn)]

private def row {Y : Type*} (T : Y → Y) (b a : ArithmeticSequence)
    (f : Y → ℂ) (I : IntegerInterval) (y : Y) :=
  ∑ n ∈ I.indices, a n * (b n * f ((T^[n - I.lower]) y))

private theorem continuous_row {Y : Type*} [TopologicalSpace Y] {T : Y → Y}
    (hT : Continuous T) (b a : ArithmeticSequence) {f : Y → ℂ} (hf : Continuous f)
    (I : IntegerInterval) : Continuous (row T b a f I) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul
    (continuous_const.mul (hf.comp (hT.iterate _)))

private theorem exists_max {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {F : Y → ℝ} (hF : Continuous F) : ∃ y, ∀ z, F z ≤ F y := by
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF.continuousOn
  exact ⟨y, fun z => hy (Set.mem_univ z)⟩

private theorem iSup_eq_max {Y : Type*} {F : Y → ℝ} {y : Y}
    (hy : ∀ z, F z ≤ F y) : ⨆ z, F z = F y := by
  have : Nonempty Y := ⟨y⟩
  exact le_antisymm (ciSup_le hy) (le_ciSup ⟨F y, fun _ ⟨z, hz⟩ => hz ▸ hy z⟩ y)

/-- Normalizing the weight and observable preserves failure of convergence. -/
private theorem normalize
    {b : ArithmeticSequence} {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {T : Y → Y} (hT : Continuous T) {f : C(Y, ℂ)} {a : ArithmeticSequence}
    (ha : BoundedPeriodic a) (P : (N : ℕ) → IntervalPartition N)
    (h : ¬ Tendsto (fun N => piecewiseAverage T a (fun n y => b n * f y) (P N)) atTop (𝓝 0)) :
    ∃ (g : C(Y, ℂ)) (c : ArithmeticSequence), (∀ y, ‖g y‖ ≤ 1) ∧
      OneBounded c ∧ BoundedPeriodic c ∧
      ¬ Tendsto (fun N => piecewiseAverage T c (fun n y => b n * g y) (P N)) atTop (𝓝 0) := by
  obtain ⟨⟨A, hA, ha⟩, q, hq, hper⟩ := ha
  obtain ⟨y₀, hy₀⟩ := exists_max f.continuous.norm
  let D : ℝ := A + ‖f y₀‖ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let g : C(Y, ℂ) := ⟨fun y => f y / (D : ℂ), f.continuous.div_const _⟩
  let c : ArithmeticSequence := fun n => a n / (D : ℂ)
  have hg : ∀ y, ‖g y‖ ≤ 1 := by
    intro y
    change ‖f y / (D : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD, div_le_iff₀ hD, one_mul]
    exact (hy₀ y).trans (by dsimp [D]; linarith)
  have hc : OneBounded c := by
    intro n hn
    change ‖a n / (D : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD, div_le_iff₀ hD, one_mul]
    exact (ha n hn).trans (by dsimp [D]; linarith [norm_nonneg (f y₀)])
  refine ⟨g, c, hg, hc, ⟨⟨1, zero_le_one, hc⟩, q, hq, ?_⟩, ?_⟩
  · intro n hn
    simp [c, hper n hn]
  intro ht
  apply h
  have hrow (I : IntegerInterval) (y : Y) :
      ‖row T b a f I y‖ = (D * D) * ‖row T b c g I y‖ := by
    have he : row T b a f I y = ((D : ℂ) * (D : ℂ)) * row T b c g I y := by
      simp only [row, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      change _ = (D : ℂ) * (D : ℂ) * (a n / (D : ℂ) * (b n * (f _ / (D : ℂ))))
      field_simp [Complex.ofReal_ne_zero.mpr hD.ne']
    rw [he, norm_mul, norm_mul (D : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  have hs (I : IntegerInterval) :
      (⨆ y, ‖row T b a f I y‖) = (D * D) * (⨆ y, ‖row T b c g I y‖) := by
    obtain ⟨y, hy⟩ := exists_max (continuous_row hT b c g.continuous I).norm
    rw [iSup_eq_max hy, iSup_eq_max (y := y) (F := fun z => ‖row T b a f I z‖)]
    · exact hrow I y
    · intro z
      rw [hrow I z, hrow I y]
      exact mul_le_mul_of_nonneg_left (hy z) (by positivity)
  have ht' := tendsto_const_nhds (x := D * D) |>.mul ht
  rw [mul_zero] at ht'
  convert ht' using 1
  funext N
  change (∑ I ∈ (P N).intervals, ⨆ y, ‖row T b a f I y‖) / _ =
    (D * D) * ((∑ I ∈ (P N).intervals, ⨆ y, ‖row T b c g I y‖) / _)
  simp_rw [hs, ← Finset.mul_sum, mul_div_assoc]

/-- Each chosen cutoff spends less than one quarter of the deviation on each loss. -/
private theorem select_cutoffs {F : ℕ → ℝ} (hF : ∀ n, 0 ≤ F n)
    (hf : ¬ Tendsto F atTop (𝓝 0)) (P : (N : ℕ) → IntervalPartition N)
    (hp : SublinearPartitionCount P) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ → ℕ, N 0 = 0 ∧ StrictMono N ∧
      ∀ k, η ≤ F (N (k + 1)) ∧
        2 * (N k : ℝ) < (η / 4) * N (k + 1) ∧
        (k + 1 : ℝ) * (P (N (k + 1))).intervals.card < (η / 4) * N (k + 1) := by
  classical
  have hh : ∃ η : ℝ, 0 < η ∧ ∀ A : ℕ, ∃ n ≥ A, η ≤ F n := by
    by_contra! h
    apply hf
    apply tendsto_order.mpr
    refine ⟨fun x hx => Eventually.of_forall fun n => hx.trans_le (hF n), ?_⟩
    intro η hη
    obtain ⟨A, hA⟩ := h η hη
    exact eventually_atTop.mpr ⟨A, hA⟩
  obtain ⟨η, hη, hηF⟩ := hh
  have hs : ∀ k prev : ℕ, ∃ n : ℕ, prev < n ∧ η ≤ F n ∧
      2 * (prev : ℝ) < (η / 4) * n ∧
      (k + 1 : ℝ) * (P n).intervals.card < (η / 4) * n := by
    intro k prev
    have hsmall : ∀ᶠ n : ℕ in atTop,
        ((P n).intervals.card : ℝ) / n < η / (4 * (k + 1)) :=
      (tendsto_order.mp hp).2 _ (by positivity)
    obtain ⟨A, hA⟩ := eventually_atTop.mp hsmall
    obtain ⟨B, hB⟩ := exists_nat_gt (2 * (prev : ℝ) / (η / 4))
    obtain ⟨n, hn, hnF⟩ := hηF (max (prev + 1) (max A B))
    have hpN : prev < n := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hn)
    have hpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le prev).trans_lt hpN
    have hAn : A ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hBn : (B : ℝ) ≤ n := by
      exact_mod_cast (le_max_right A B).trans ((le_max_right prev.succ (max A B)).trans hn)
    refine ⟨n, hpN, hnF, ?_, ?_⟩
    · have he := (div_lt_iff₀ (show 0 < η / 4 by positivity)).mp (hB.trans_le hBn)
      simpa [mul_comm] using he
    · have he := hA n hAn
      have he' := mul_lt_mul_of_pos_right he (show 0 < 4 * (k + 1 : ℝ) by positivity)
      have hh₁ : η / (4 * (k + 1 : ℝ)) * (4 * (k + 1 : ℝ)) = η :=
        div_mul_cancel₀ _ (by positivity)
      rw [hh₁] at he'
      have hh₂ := (div_lt_iff₀ hpos).mp (show
          ((P n).intervals.card : ℝ) * (4 * (k + 1 : ℝ)) / n < η by
            rwa [mul_div_right_comm])
      linarith only [show 4 * ((k + 1 : ℝ) * (P n).intervals.card) < η * n by
        convert hh₂ using 1
        ring]
  choose next hnext using hs
  let N : ℕ → ℕ := Nat.rec 0 next
  exact ⟨η, hη, N, rfl, strictMono_nat_of_lt_succ fun k => (hnext k (N k)).1,
    fun k => (hnext k (N k)).2⟩

private theorem index_bounds {N : ℕ → ℕ} (hm : StrictMono N) (h0 : N 0 = 0)
    {n : ℕ} (hn : 0 < n) :
    ∃! k : ℕ, N k < n ∧ n ≤ N (k + 1) := by
  have hex : ∃ k : ℕ, n ≤ N (k + 1) :=
    ⟨n, (Nat.le_succ n).trans (hm.id_le _)⟩
  let k := Nat.find hex
  have hk : n ≤ N (k + 1) := Nat.find_spec hex
  have hk' : N k < n := by
    cases h : k with
    | zero => simpa [h0] using hn
    | succ j =>
        have hj : j < k := by omega
        have := Nat.find_min hex hj
        omega
  refine ⟨k, ⟨hk', hk⟩, ?_⟩
  intro j hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact (not_lt_of_ge (hj.2.trans (hm.monotone (by omega : j + 1 ≤ k)))) hk'
  · exact (not_lt_of_ge (hk.trans (hm.monotone (by omega : k + 1 ≤ j)))) hj.1

open ShiftClosure ConcatEntropy

/-- The label of a positive index records its cutoff and the interval at that cutoff. -/
private structure BlockLabel where
  stage : ℕ
  interval : IntegerInterval

private def BlockLabel.lower (N : ℕ → ℕ) (B : BlockLabel) : ℕ :=
  max (N B.stage + 1) B.interval.lower

private def BlockLabel.upper (N : ℕ → ℕ) (B : BlockLabel) : ℕ :=
  min (N (B.stage + 1)) B.interval.upper

private theorem BlockLabel.mem_iff {N : ℕ → ℕ} {B : BlockLabel} {n : ℕ} :
    B.lower N ≤ n ∧ n ≤ B.upper N ↔
      (N B.stage < n ∧ n ≤ N (B.stage + 1)) ∧ n ∈ B.interval.indices := by
  simp only [BlockLabel.lower, BlockLabel.upper, max_le_iff, le_min_iff,
    IntegerInterval.indices, Finset.mem_Icc]
  omega

private theorem exists_label {N : ℕ → ℕ} (hm : StrictMono N) (h0 : N 0 = 0)
    (P : (n : ℕ) → IntervalPartition n) (n : ℕ) (hn : 0 < n) :
    ∃ B : BlockLabel, B.interval ∈ (P (N (B.stage + 1))).intervals ∧
      B.lower N ≤ n ∧ n ≤ B.upper N := by
  obtain ⟨k, hk, _⟩ := index_bounds hm h0 hn
  obtain ⟨I, hI, hnI⟩ := exists_interval (P (N (k + 1)))
    (Finset.mem_Icc.mpr ⟨hn, hk.2⟩)
  exact ⟨⟨k, I⟩, hI, BlockLabel.mem_iff.mpr ⟨hk, hnI⟩⟩

private theorem label_unique {N : ℕ → ℕ} (hm : StrictMono N) (h0 : N 0 = 0)
    (P : (n : ℕ) → IntervalPartition n) {n : ℕ} (hn : 0 < n) {A B : BlockLabel}
    (hA : A.interval ∈ (P (N (A.stage + 1))).intervals)
    (hB : B.interval ∈ (P (N (B.stage + 1))).intervals)
    (ha : A.lower N ≤ n ∧ n ≤ A.upper N) (hb : B.lower N ≤ n ∧ n ≤ B.upper N) :
    A = B := by
  obtain ⟨k, _, hk⟩ := index_bounds hm h0 hn
  obtain ⟨ha₁, ha₂⟩ := BlockLabel.mem_iff.mp ha
  obtain ⟨hb₁, hb₂⟩ := BlockLabel.mem_iff.mp hb
  have he := (hk _ ha₁).trans (hk _ hb₁).symm
  cases A with
  | mk a I =>
    cases B with
    | mk b J =>
      change a = b at he
      subst b
      congr 1
      exact interval_unique _ hA hB ha₂ hb₂

/-- Recover consecutive cuts by taking the successor of each block’s upper endpoint. -/
private theorem word_of_blocks {Y : Type*} (T : Y → Y) (a : ArithmeticSequence)
    (f : Y → ℂ) (w : Word) (lo hi : ℕ → ℕ)
    (hmem : ∀ n, lo n ≤ n ∧ n ≤ hi n)
    (hstable : ∀ n t, lo n ≤ t → t ≤ hi n → lo t = lo n ∧ hi t = hi n)
    (hblock : ∀ n, (∀ j < hi n + 1 - lo n, (w (lo n + j) : ℂ) = 0) ∨
      ∃ (u : ℂ) (offset : ℕ) (y : Y), ‖u‖ = 1 ∧
        ∀ j < hi n + 1 - lo n,
          (w (lo n + j) : ℂ) = u * a (offset + j + 1) * f ((T^[j]) y))
    (hlong : ∀ L, ∀ᶠ n : ℕ in atTop,
      L ≤ hi n + 1 - lo n ∨ ∀ j < hi n + 1 - lo n, (w (lo n + j) : ℂ) = 0) :
    IsConcatenation T a f w := by
  let cut : ℕ → ℕ := Nat.rec 0 (fun _ n => hi n + 1)
  have hs (i : ℕ) : cut (i + 1) = hi (cut i) + 1 := rfl
  have hmono : StrictMono cut := strictMono_nat_of_lt_succ fun i => by
    rw [hs]
    exact Nat.lt_succ_of_le (hmem (cut i)).2
  have hlo (i : ℕ) : lo (cut i) = cut i := by
    cases i with
    | zero => exact Nat.le_zero.mp (hmem 0).1
    | succ i =>
      rw [hs]
      have h := (hmem (hi (cut i) + 1)).1
      by_contra hne
      have hl : lo (hi (cut i) + 1) ≤ hi (cut i) := by omega
      have he := (hstable _ (hi (cut i)) hl
        ((Nat.le_succ _).trans (hmem (hi (cut i) + 1)).2)).2
      have he' := (hstable (cut i) (hi (cut i)) ((hmem _).1.trans (hmem _).2) le_rfl).2
      have hh := (hmem (hi (cut i) + 1)).2
      omega
  refine ⟨cut, rfl, hmono, fun i => ?_, fun L => ?_⟩
  · simpa only [hlo, hs] using hblock (cut i)
  · simpa only [hlo, hs] using hmono.tendsto_atTop.eventually (hlong L)

private theorem sum_chosen_row {Y : Type*} (T : Y → Y) (b a : ArithmeticSequence)
    (f : Y → ℂ) (I : IntegerInterval) (y : Y) (u : ℂ)
    (hu : u * row T b a f I y = (‖row T b a f I y‖ : ℂ)) :
    ∑ n ∈ I.indices, (b n * (u * a n * f ((T^[n - I.lower]) y))).re =
      ‖row T b a f I y‖ := by
  have he : (∑ n ∈ I.indices, b n * (u * a n * f ((T^[n - I.lower]) y))) =
      u * row T b a f I y := by
    unfold row
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  simpa only [map_sum, Complex.reCLM_apply, Complex.ofReal_re] using congrArg Complex.reCLM (he.trans hu)

/-- Assemble the phased rows and bound the loss from the prefix and the short blocks. -/
private theorem word_correlation
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {T : Y → Y} (hT : Continuous T) (b a : ArithmeticSequence)
    (hb : OneBounded b) (ha : OneBounded a) {f : Y → ℂ} (hf : Continuous f)
    (hf₁ : ∀ y, ‖f y‖ ≤ 1) (P : (N : ℕ) → IntervalPartition N)
    {N : ℕ → ℕ} (h0 : N 0 = 0) (hm : StrictMono N) :
    ∃ w : Word, IsConcatenation T a f w ∧ ∀ k,
      (∑ I ∈ (P (N (k + 1))).intervals, ⨆ y, ‖row T b a f I y‖) ≤
        (∑ n ∈ LocalUniformity.initialSegment (N (k + 1)), (b n * (w n : ℂ)).re) +
          (2 * (N k : ℝ) + (k + 1 : ℝ) * (P (N (k + 1))).intervals.card) := by
  classical
  choose B hB hBmem using exists_label hm h0 P
  choose y hy using fun I => exists_max (continuous_row hT b a hf I).norm
  choose u hu hu' using fun I => unit_phase (row T b a f I (y I))
  let v (I : IntegerInterval) (n : ℕ) : ℂ :=
    u I * a n * f ((T^[n - I.lower]) (y I))
  have hv (I : IntegerInterval) (n : ℕ) (hn : 0 < n) : ‖v I n‖ ≤ 1 := by
    simp only [v, norm_mul, hu, one_mul]
    exact (mul_le_mul_of_nonneg_right (ha n hn) (norm_nonneg _)).trans
      (by simpa using hf₁ _)
  let lo (n : ℕ) := if hn : 0 < n then (B n hn).lower N else 0
  let hi (n : ℕ) := if hn : 0 < n then (B n hn).upper N else 0
  let len (L : BlockLabel) := L.upper N + 1 - L.lower N
  let w (n : ℕ) : K := if hn : 0 < n then
    if (B n hn).stage + 1 ≤ len (B n hn) then
      ⟨v (B n hn).interval n, hv _ _ hn⟩
    else ⟨0, by simp [K]⟩
    else ⟨0, by simp [K]⟩
  have hlabel {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
      (hl : (B n hn).lower N ≤ t) (hr : t ≤ (B n hn).upper N) :
      B t ht = B n hn :=
    label_unique hm h0 P ht (hB t ht) (hB n hn) (hBmem t ht) ⟨hl, hr⟩
  have hmemb (n : ℕ) : lo n ≤ n ∧ n ≤ hi n := by
    by_cases hn : 0 < n
    · simpa [lo, hi, hn] using hBmem n hn
    · have : n = 0 := by omega
      subst n
      simp [lo, hi]
  have hstab (n t : ℕ) (hl : lo n ≤ t) (hr : t ≤ hi n) :
      lo t = lo n ∧ hi t = hi n := by
    by_cases hn : 0 < n
    · simp only [lo, hi, dite_eq_left hn] at hl hr ⊢
      have ht : 0 < t := by
        have hh := le_max_left (N (B n hn).stage + 1) (B n hn).interval.lower
        change max _ _ ≤ t at hl
        omega
      rw [dite_eq_left ht, dite_eq_left ht, hlabel hn ht hl hr]
      exact ⟨rfl, rfl⟩
    · have hnt : n = 0 ∧ t = 0 := by
        simp [hi, hn] at hr
        omega
      simp [hnt]
  have hwithin {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : j < len (B n hn)) :
      ∃ ht : 0 < (B n hn).lower N + j, B ((B n hn).lower N + j) ht = B n hn := by
    have hh := le_max_left (N (B n hn).stage + 1) (B n hn).interval.lower
    change N (B n hn).stage + 1 ≤ (B n hn).lower N at hh
    have ht : 0 < (B n hn).lower N + j := by omega
    exact ⟨ht, hlabel hn ht (by omega) (by dsimp [len] at hj; omega)⟩
  have hz {n : ℕ} (hn : 0 < n) (hs : ¬ (B n hn).stage + 1 ≤ len (B n hn)) :
      ∀ j < hi n + 1 - lo n, (w (lo n + j) : ℂ) = 0 := by
    intro j hj
    simp only [hi, lo, dite_eq_left hn] at hj ⊢
    obtain ⟨ht, he⟩ := hwithin hn hj
    simp only [w, dite_eq_left ht, he, ite_eq_right hs]
  refine ⟨w, word_of_blocks T a f w lo hi hmemb hstab ?_ ?_, ?_⟩
  · intro n
    by_cases hn : 0 < n
    · by_cases hs : (B n hn).stage + 1 ≤ len (B n hn)
      · right
        let L := B n hn
        have hpos : 0 < L.lower N := (Nat.succ_pos _).trans_le (le_max_left _ _)
        have hle : L.interval.lower ≤ L.lower N := le_max_right _ _
        refine ⟨u L.interval, L.lower N - 1,
          (T^[L.lower N - L.interval.lower]) (y L.interval), hu _, ?_⟩
        intro j hj
        simp only [lo, hi, dite_eq_left hn] at hj ⊢
        obtain ⟨ht, he⟩ := hwithin hn hj
        simp only [w, dite_eq_left ht, he, ite_eq_left hs, v]
        change u L.interval * a (L.lower N + j) * f ((T^[L.lower N + j - L.interval.lower]) _) =
          u L.interval * a (L.lower N - 1 + j + 1) * f ((T^[j]) ((T^[L.lower N - L.interval.lower]) _))
        rw [← Function.iterate_add_apply]
        rw [show j + (L.lower N - L.interval.lower) = L.lower N + j - L.interval.lower by omega,
          show L.lower N - 1 + j + 1 = L.lower N + j by omega]
      · exact Or.inl (hz hn hs)
    · have : n = 0 := by omega
      subst n
      left
      intro j hj
      have : j = 0 := by simpa [lo, hi] using hj
      simp [lo, w, this]
  · intro L
    filter_upwards [eventually_gt_atTop (N L)] with n hnL
    have hn : 0 < n := (Nat.zero_le _).trans_lt hnL
    by_cases hs : (B n hn).stage + 1 ≤ len (B n hn)
    · left
      have hN := (BlockLabel.mem_iff.mp (hBmem n hn)).1.2
      have he : L ≤ (B n hn).stage + 1 := by
        by_contra! h
        exact hnL.not_ge (hN.trans (hm.monotone h.le))
      exact he.trans (by simpa [len, lo, hi, hn] using hs)
    · exact Or.inr (hz hn hs)
  · intro k
    let Q := P (N (k + 1))
    let e (n : ℕ) : ℝ := if n ≤ N k then 2 else 0
    let W (n : ℕ) := (b n * (w n : ℂ)).re
    have hsum (G : ℕ → ℝ) :
        ∑ I ∈ Q.intervals, ∑ n ∈ I.indices, G n =
          ∑ n ∈ LocalUniformity.initialSegment (N (k + 1)), G n := by
      rw [← Q.cover, Finset.sum_biUnion Q.disjoint]
    have hE : (∑ n ∈ LocalUniformity.initialSegment (N (k + 1)), e n) = 2 * (N k : ℝ) := by
      have hfilt :
          (LocalUniformity.initialSegment (N (k + 1))).filter (· ≤ N k) =
            LocalUniformity.initialSegment (N k) := by
        ext n
        simp only [LocalUniformity.initialSegment, Finset.mem_filter, Finset.mem_Icc]
        have : N k ≤ N (k + 1) := hm.monotone (Nat.le_succ k)
        omega
      rw [← Finset.sum_filter, hfilt]
      simp [LocalUniformity.initialSegment, mul_comm]
    have hloc (I : IntegerInterval) (hI : I ∈ Q.intervals) :
        (⨆ y, ‖row T b a f I y‖) ≤
          (∑ n ∈ I.indices, (W n + e n)) + (k + 1 : ℝ) := by
      let L : BlockLabel := ⟨k, I⟩
      let J := Finset.Icc (L.lower N) (L.upper N)
      let bad (n : ℕ) : ℝ := if len L < k + 1 ∧ n ∈ J then 1 else 0
      have hJ : J ⊆ I.indices := by
        intro n hn
        exact (BlockLabel.mem_iff.mp (Finset.mem_Icc.mp hn)).2
      have hbad : (∑ n ∈ I.indices, bad n) ≤ (k + 1 : ℝ) := by
        by_cases hl : len L < k + 1
        · have he : I.indices.filter (· ∈ J) = J := by
            ext n
            exact ⟨fun hn => (Finset.mem_filter.mp hn).2,
              fun hn => Finset.mem_filter.mpr ⟨hJ hn, hn⟩⟩
          simp only [bad, hl, true_and]
          rw [← Finset.sum_filter, he]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, J, Nat.card_Icc]
          exact_mod_cast hl.le
        · simp [bad, hl]; positivity
      rw [iSup_eq_max (hy I), ← sum_chosen_row T b a f I (y I) (u I) (hu' I)]
      change (∑ n ∈ I.indices, (b n * v I n).re) ≤ _
      calc
        _ ≤ ∑ n ∈ I.indices, ((W n + e n) + bad n) := by
          apply Finset.sum_le_sum
          intro n hnI
          have hnP := interval_mem_prefix Q hI hnI
          obtain ⟨hn₁, hnN⟩ := Finset.mem_Icc.mp hnP
          have hn : 0 < n := hn₁
          have hnorm (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖b n * z‖ ≤ 1 := by
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_right (hb n hn) (norm_nonneg z)).trans (by simpa using hz)
          have hv₁ := (Complex.re_le_norm _).trans (hnorm _ (hv I n hn))
          by_cases hprev : n ≤ N k
          · have hW : -1 ≤ W n := by
              have hwa := (Complex.abs_re_le_norm (b n * (w n : ℂ))).trans (hnorm _ (w n).property)
              exact (abs_le.mp hwa).1
            have hbad₀ : 0 ≤ bad n := by dsimp [bad]; split <;> positivity
            dsimp [e]
            rw [ite_eq_left hprev]
            linarith
          · have hLn : L.lower N ≤ n ∧ n ≤ L.upper N :=
              BlockLabel.mem_iff.mpr ⟨⟨Nat.lt_of_not_ge hprev, hnN⟩, hnI⟩
            have he : B n hn = L := label_unique hm h0 P hn (hB n hn) hI (hBmem n hn) hLn
            have hnJ : n ∈ J := Finset.mem_Icc.mpr hLn
            by_cases hl : k + 1 ≤ len L
            · have hw : (w n : ℂ) = v I n := by
                simp only [w]
                rw [dite_eq_left hn, he]
                simp [L, show k < len L from hl]
              simp [W, hw, e, hprev, bad, not_lt_of_ge hl]
            · have hw : (w n : ℂ) = 0 := by
                simp only [w]
                rw [dite_eq_left hn, he]
                simp [L, show ¬ k < len L by omega]
              simpa [W, hw, e, hprev, bad, Nat.lt_of_not_ge hl, hnJ] using hv₁
        _ = (∑ n ∈ I.indices, (W n + e n)) + ∑ n ∈ I.indices, bad n := Finset.sum_add_distrib
        _ ≤ _ := add_le_add_right hbad _
    calc
      _ ≤ ∑ I ∈ Q.intervals, ((∑ n ∈ I.indices, (W n + e n)) + (k + 1 : ℝ)) :=
        Finset.sum_le_sum hloc
      _ = _ := by
        rw [Finset.sum_add_distrib, hsum, Finset.sum_add_distrib, hE]
        simp only [Finset.sum_const, nsmul_eq_mul]
        change _ = (∑ n ∈ LocalUniformity.initialSegment (N (k + 1)), W n) + _
        ring

private theorem ulift_iterate {Z : Type*} (S : Z → Z) (n : ℕ) (x : ULift.{u} Z) :
    ((ULift.map S)^[n] x).down = (S^[n]) x.down := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      simp only [Function.iterate_succ_apply, ih]
      rfl

/-- Orbit nets transport along the isometry from a type to its universe lift. -/
private theorem ulift_zeroEntropy {Z : Type*} [MetricSpace Z] {S : Z → Z}
    (hS : LocalUniformity.HasZeroOrbitBallEntropy S) :
    LocalUniformity.HasZeroOrbitBallEntropy ((ULift.map S : ULift.{u} Z → ULift.{u} Z)) := by
  classical
  intro δ hδ e he
  filter_upwards [hS δ hδ e he] with J hJ
  apply le_trans (ENat.toENNReal_mono ?_) hJ
  unfold LocalUniformity.orbitBallCoverNumber
  refine le_iInf fun C => le_iInf fun hC => ?_
  let up : Z ↪ ULift.{u} Z := ⟨ULift.up, ULift.up_injective⟩
  have hcover : (univ : Set (ULift.{u} Z)) ⊆
      ⋃ x ∈ C.map up, LocalUniformity.orbitBall (ULift.map S) J δ x := by
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hC (Set.mem_univ x.down))
    refine Set.mem_iUnion₂.mpr ⟨up y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    simpa only [LocalUniformity.orbitBall, Set.mem_ofPred_eq,
      LocalUniformity.orbitDistance, ULift.nndist_eq, ulift_iterate, show (up y).down = y from rfl] using hxy
  simpa using iInf₂_le (f := fun C : Finset (ULift.{u} Z) =>
    fun _ : (univ : Set (ULift.{u} Z)) ⊆
      ⋃ x ∈ C, LocalUniformity.orbitBall (ULift.map S) J δ x => (C.card : ℕ∞))
    (C.map up) hcover

private theorem word_tendsto {b : ArithmeticSequence} (h : O.{u} b)
    {Y : Type u} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {T : Y → Y} (hT : Continuous T) (he : LocalUniformity.HasZeroOrbitBallEntropy T)
    {a : ArithmeticSequence} (ha : OneBounded a) (hp : BoundedPeriodic a)
    {f : Y → ℂ} (hf : Continuous f) (hf₁ : ∀ y, ‖f y‖ ≤ 1)
    {w : Word} (hw : IsConcatenation T a f w) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ LocalUniformity.initialSegment N, (b n * (w n : ℂ)).re) / (N : ℝ)) atTop (𝓝 0) := by
  obtain ⟨m, htopWord, _, hZ⟩ := ConcatEntropy.zeroEntropy T hT he a ha hp f hf hf₁ w hw
  letI : MetricSpace Word := m
  let Z := ClosedWords (shifts w)
  obtain ⟨hne, hcomp, S, hshift, hS, hSe, hobs⟩ := hZ
  letI : Nonempty Z := hne
  letI : CompactSpace Z := hcomp
  let z : Z := ⟨w, subset_closure ⟨0, by simp⟩⟩
  have hcoord (n j : ℕ) : ((S^[n]) z).val j = w (n + j) := by
    induction n generalizing j with
    | zero => simp [z]
    | succ n ih =>
        rw [Function.iterate_succ_apply', ← hshift, leftShift, ih]
        congr 1
        omega
  letI : MetricSpace Z := inferInstanceAs (MetricSpace (ClosedWords (shifts w)))
  letI : MetricSpace (ULift.{u} Z) := inferInstance
  have hdown : Isometry (ULift.down : ULift.{u} Z → Z) := Isometry.of_dist_eq fun _ _ => rfl
  have hup : Isometry (ULift.up : Z → ULift.{u} Z) := Isometry.of_dist_eq fun _ _ => rfl
  let U : ULift.{u} Z → ULift.{u} Z := ULift.map S
  have htop : (inferInstance : MetricSpace Z).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace Z) := by
    change TopologicalSpace.induced Subtype.val
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = _
    rw [htopWord]
    rfl
  have hS' : @Continuous Z Z
      (inferInstance : MetricSpace Z).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (inferInstance : MetricSpace Z).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace S := by
    rw [htop]
    exact hS
  have hobs' : @Continuous Z ℂ
      (inferInstance : MetricSpace Z).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      inferInstance (fun x => (x.val 0 : ℂ)) := by
    rw [htop]
    exact hobs
  letI : TopologicalSpace Z :=
    (inferInstance : MetricSpace Z).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  haveI : CompactSpace Z := by
    change @CompactSpace Z (inferInstance : MetricSpace Z).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    rw [htop]
    exact hcomp
  letI : TopologicalSpace (ULift.{u} Z) :=
    (inferInstance : MetricSpace (ULift.{u} Z)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  haveI : CompactSpace (ULift.{u} Z) := ⟨by
    rw [← Set.range_eq_univ.mpr (show Function.Surjective (ULift.up : Z → ULift.{u} Z) from
      fun x => ⟨x.down, by cases x; rfl⟩)]
    exact isCompact_range hup.continuous⟩
  have hU : Continuous U := hup.continuous.comp (hS'.comp hdown.continuous)
  let F : C(ULift.{u} Z, ℂ) := ⟨fun x => (x.down.val 0 : ℂ), hobs'.comp hdown.continuous⟩
  have hh := h (ULift.{u} Z) U hU (ulift_zeroEntropy hSe) F (ULift.up z)
  have hr := (Complex.continuous_re.tendsto 0).comp hh
  simp only [Complex.zero_re] at hr
  refine hr.congr' (Eventually.of_forall fun N => ?_)
  have hterm (n : ℕ) : F ((U^[n]) (ULift.up z)) = (w n : ℂ) := by
    change (((U^[n]) (ULift.up z)).down.val 0 : ℂ) = _
    rw [show U = ULift.map S from rfl, ulift_iterate]
    simpa using congrArg Subtype.val (hcoord n 0)
  change (orbitAverage U b F (ULift.up z) N).re = _
  simp only [orbitAverage, hterm, div_eq_mul_inv, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  congr 1
  simpa only [Complex.reCLM_apply, Complex.mul_re] using
    map_sum Complex.reCLM (fun n => b n * (w n : ℂ)) (LocalUniformity.initialSegment N)

private theorem pointwise_to_piecewise {b : ArithmeticSequence} (hb : OneBounded b)
    (h : O.{u} b) : M.{u} b := by
  intro Y _ _ _ T hT he f a hp P hP
  by_contra hn
  obtain ⟨g, c, hg, hc, hcp, hfail⟩ := normalize hT hp P hn
  let F (N : ℕ) := piecewiseAverage T c (fun n y => b n * g y) (P N)
  have hF (N : ℕ) : 0 ≤ F N := by
    refine div_nonneg (Finset.sum_nonneg fun I _ => ?_) (Nat.cast_nonneg N)
    change 0 ≤ ⨆ y : Y, ‖row T b c g I y‖
    obtain ⟨y, hy⟩ := exists_max (continuous_row hT b c g.continuous I).norm
    rw [iSup_eq_max hy]
    exact norm_nonneg _
  obtain ⟨η, hη, N, h0, hm, hN⟩ := select_cutoffs hF hfail P hP
  obtain ⟨w, hw, hcorr⟩ := word_correlation hT b c hb hc g.continuous hg P h0 hm
  have ht := (word_tendsto h hT he hc hcp g.continuous hg hw).comp
    (hm.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  have hsmall := (tendsto_order.mp ht).2 (η / 2) (by positivity)
  obtain ⟨k, hk⟩ := hsmall.exists
  obtain ⟨hbig, hold, hshort⟩ := hN k
  have hpN : 0 < (N (k + 1) : ℝ) := by
    exact_mod_cast (h0 ▸ hm (show 0 < k + 1 by omega))
  have hsum := (le_div_iff₀ hpN).mp hbig
  change η * (N (k + 1) : ℝ) ≤
    ∑ I ∈ (P (N (k + 1))).intervals, ⨆ y, ‖row T b c g I y‖ at hsum
  have hbad := (div_lt_iff₀ hpN).mp hk
  simp only [Function.comp_apply] at hbad
  linarith only [hcorr k, hsum, hbad, hold, hshort]

/-- The ordinary pointwise and weighted piecewise tests are equivalent. -/
theorem pointwise_iff_piecewise : Spec.pointwiseIffPiecewiseStatement := by
  intro b hb
  exact ⟨pointwise_to_piecewise hb, piecewise_to_pointwise⟩

end

end OrdinaryV89.PointPiece
