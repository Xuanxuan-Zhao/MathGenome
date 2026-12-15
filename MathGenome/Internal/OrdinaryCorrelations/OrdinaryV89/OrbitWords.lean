import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitWords
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.ContinuousMap.Compact
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Entropy
import Mathlib.Topology.Instances.ENat

open Filter
open scoped BigOperators ENat NNReal Topology

namespace OrdinaryV89

namespace OrbitWords

abbrev orbitWordFamily := @OrbitWordsSpec.orbitWordFamily

end OrbitWords

open OrbitWords

private theorem periodic_add_mul {a : ArithmeticSequence} {q : ℕ}
    (ha : ∀ n : ℕ, 0 < n → a (n + q) = a n) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    a (n + q * j) = a n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ha _ (by omega), ih]

private theorem orbitWordFamily_nonempty {Y : Type*} [Nonempty Y]
    (T : Y → Y) (a : ArithmeticSequence) (f : Y → ℂ) (m : ℕ) :
    (orbitWordFamily T a f m).Nonempty :=
  ⟨_, Set.mem_range_self (⟨1, Nat.one_pos⟩, Classical.choice ‹Nonempty Y›)⟩

theorem orbitWordFamily_lowCoveringGrowth : OrbitWordsSpec.orbitWordGrowthStatement := by
  classical
  intro Y _ _ _ T _ hT a ha f δ hδ
  obtain ⟨⟨C, hC, ha⟩, q, hq, hper⟩ := ha
  have hδr : 0 < (δ : ℝ) := hδ
  have hrad : 0 < (δ : ℝ) / (C + 1) := div_pos hδr (by linarith)
  obtain ⟨ρ, hρ, hclose⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
      f.continuous) _ hrad
  choose s hs hs_card using LocalUniformity.exists_min_orbitBallCover T ρ hρ
  let phase (r : Fin q) : {n : ℕ // 0 < n} := ⟨r.val + 1, by omega⟩
  let word (m : ℕ) (p : Fin q × Y) : BlockIndex m → ℂ :=
    fun t => a ((phase p.1).val + t.val) * f ((T^[t.val]) p.2)
  let centers (m : ℕ) := ((Finset.univ : Finset (Fin q)).product (s m)).image (word m)
  let W := orbitWordFamily T a f
  have hcover (m : ℕ) : Metric.coveringNumber δ (W m) ≤ (q * (s m).card : ℕ) := by
    have hsub : (↑(centers m) : Set (BlockIndex m → ℂ)) ⊆ W m := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      exact ⟨(phase p.1, p.2), rfl⟩
    have hcov : Metric.IsCover δ (W m) (↑(centers m) : Set (BlockIndex m → ℂ)) := by
      apply Metric.isCover_iff_subset_iUnion_closedBall.mpr
      rintro w ⟨⟨⟨n, hn⟩, y⟩, rfl⟩
      obtain ⟨z, hz, hy⟩ := Set.mem_iUnion₂.mp (hs m (Set.mem_univ y))
      let r : Fin q := ⟨(n - 1) % q, Nat.mod_lt _ hq⟩
      have hnrep : n = (phase r).val + q * ((n - 1) / q) := by
        have h := Nat.mod_add_div (n - 1) q
        change n = (n - 1) % q + 1 + q * ((n - 1) / q)
        omega
      refine Set.mem_iUnion₂.mpr ⟨word m (r, z), ?_, ?_⟩
      · exact Finset.mem_coe.mpr <|
          Finset.mem_image.mpr ⟨(r, z), Finset.mem_product.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
      · apply Metric.mem_closedBall.mpr
        apply (dist_pi_le_iff hδr.le).mpr
        intro t
        change dist (a (n + t.val) * f ((T^[t.val]) y))
          (a ((phase r).val + t.val) * f ((T^[t.val]) z)) ≤ (δ : ℝ)
        have hweight : a (n + t.val) = a ((phase r).val + t.val) := by
          rw [hnrep, add_right_comm]
          exact periodic_add_mul hper (by have := (phase r).property; omega) _
        rw [hweight, dist_eq_norm, ← mul_sub, norm_mul]
        have hnear := hclose ((LocalUniformity.mem_orbitBall T m hρ z y).mp hy t t.isLt)
        rw [dist_eq_norm] at hnear
        have habs := ha ((phase r).val + t.val) (by have := (phase r).property; omega)
        calc
          _ ≤ (C + 1) * ((δ : ℝ) / (C + 1)) :=
            mul_le_mul (by linarith) hnear.le (norm_nonneg _) (by linarith)
          _ = (δ : ℝ) := by field_simp
    refine (hcov.coveringNumber_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast ((Finset.card_image_le.trans (by simp)) :
      (centers m).card ≤ q * (s m).card)
  have hfin (m : ℕ) : Metric.coveringNumber δ (W m) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hcover m)
  refine ⟨hfin, ?_⟩
  have hpos (m : ℕ) : 0 < (Metric.coveringNumber δ (W m)).toNat := by
    exact ENat.toNat_pos (Metric.coveringNumber_pos_iff.mpr (orbitWordFamily_nonempty T a f m)).ne'
      (hfin m)
  apply tendsto_order.2
  constructor
  · intro ε hε
    exact Eventually.of_forall fun m => hε.trans_le <|
      div_nonneg (Real.log_nonneg (by exact_mod_cast hpos m)) (Nat.cast_nonneg m)
  · intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    have hconst : Tendsto (fun m : ℕ => Real.log q / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hT ρ hρ (ε / 2) hε2, (tendsto_order.1 hconst).2 _ hε2, eventually_gt_atTop 0]
      with m hm hsmall hmpos
    rw [← hs_card m] at hm
    have hsreal : ((s m).card : ℝ) ≤ Real.exp ((ε / 2) * m) := by
      exact ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _ ) |>.mp (by simpa using hm)
    have hcard : ((Metric.coveringNumber δ (W m)).toNat : ℝ) ≤
        (q : ℝ) * (s m).card := by
      exact_mod_cast ENat.toNat_le_toNat (hcover m) (ENat.natCast_ne_top _)
    have hlog : Real.log ((Metric.coveringNumber δ (W m)).toNat : ℝ) ≤
        Real.log (q : ℝ) + (ε / 2) * m := by
      calc
        _ ≤ Real.log ((q : ℝ) * Real.exp ((ε / 2) * m)) :=
          Real.log_le_log (by exact_mod_cast hpos m) (hcard.trans (by gcongr))
        _ = _ := by rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
    have hmreal : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
    apply (div_lt_iff₀ hmreal).2
    have := (div_lt_iff₀ hmreal).1 hsmall
    linarith

private theorem mul_le_one_of_nonneg {x y : ℝ} (hx : x ≤ 1) (hy₀ : 0 ≤ y)
    (hy : y ≤ 1) : x * y ≤ 1 := by
  simpa only [one_mul] using mul_le_mul hx hy hy₀ zero_le_one

private theorem norm_sum_shift_sub_le (g : ℕ → ℂ) (l u : ℕ) (hlu : l ≤ u)
    (hg : ∀ n ≥ l, ‖g n‖ ≤ 1) (t : ℕ) :
    ‖(∑ n ∈ Finset.Icc l u, g n) - ∑ n ∈ Finset.Icc l u, g (n + t)‖ ≤ 2 * (t : ℝ) := by
  have hinterval : Finset.Icc l u = Finset.Ico l (u + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hinterval]
  induction t with
  | zero => simp
  | succ t ih =>
    let S (j : ℕ) := ∑ n ∈ Finset.Ico l (u + 1), g (n + j)
    have hshift : S t - S (t + 1) = g (l + t) - g (u + 1 + t) := by
      unfold S
      rw [Finset.sum_Ico_add', Finset.sum_Ico_add']
      have h1 := Finset.sum_eq_sum_Ico_succ_bot (a := l + t) (b := u + 1 + t) (by omega) g
      have h2 := Finset.sum_Ico_add_eq_sum_Ico_add_one (a := l + t + 1)
        (b := u + 1 + t) (by omega) g
      rw [show l + (t + 1) = l + t + 1 by omega,
        show u + 1 + (t + 1) = u + 1 + t + 1 by omega, ← h2, h1]
      abel
    have hstep : ‖S t - S (t + 1)‖ ≤ 2 := by
      rw [hshift]
      calc
        _ ≤ ‖g (l + t)‖ + ‖g (u + 1 + t)‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith [hg (l + t) (by omega), hg (u + 1 + t) (by omega)]
    change ‖S 0 - S (t + 1)‖ ≤ _
    change ‖S 0 - S t‖ ≤ _ at ih
    calc
      _ = ‖(S 0 - S t) + (S t - S (t + 1))‖ := by congr 1; abel
      _ ≤ ‖S 0 - S t‖ + ‖S t - S (t + 1)‖ := norm_add_le _ _
      _ ≤ _ := by push_cast; linarith

open private norm_wordCorrelation_le_one from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductDefs

theorem piecewiseAverage_le_wordPrefixAverage : OrbitWordsSpec.partitionWordEstimateStatement := by
  classical
  intro Y _ T B a hB ha f hf N P m hm
  let W := orbitWordFamily T a f m
  let D (n : ℕ) := ⨆ w : W, ‖wordCorrelation B n w.val‖
  have hw (w : W) (t : BlockIndex m) : w.val t ∈ K := by
    obtain ⟨⟨⟨j, hj⟩, y⟩, hjy⟩ := w.property
    rw [← hjy]
    change ‖a (j + t.val) * f ((T^[t.val]) y)‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one_of_nonneg (ha _ (by omega)) (norm_nonneg _) (hf _)
  have hD {n : ℕ} (hn : 0 < n) : BddAbove (Set.range fun w : W =>
      ‖wordCorrelation B n w.val‖) :=
    ⟨1, Set.forall_mem_range.mpr fun w => norm_wordCorrelation_le_one B hB (hw w) hn⟩
  have hpositive (I : IntegerInterval) (hI : I ∈ P.intervals) : 0 < I.lower := by
    have h : I.lower ∈ P.intervals.biUnion IntegerInterval.indices :=
      Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_Icc.mpr ⟨le_rfl, I.lower_le_upper⟩⟩
    rw [P.cover] at h
    exact (Finset.mem_Icc.mp h).1
  have hrow (I : IntegerInterval) (hI : I ∈ P.intervals) :
      (⨆ y : Y, ‖∑ n ∈ I.indices, a n * (B n * f ((T^[n - I.lower]) y))‖) ≤
        (∑ n ∈ I.indices, D n) + 2 * (m : ℝ) := by
    apply ciSup_le
    intro y
    let g (n : ℕ) := a n * (B n * f ((T^[n - I.lower]) y))
    let S (t : ℕ) := ∑ n ∈ I.indices, g (n + t)
    let c (n : ℕ) := (∑ t : BlockIndex m, g (n + t.val)) / (m : ℂ)
    have hg (n : ℕ) (hn : I.lower ≤ n) : ‖g n‖ ≤ 1 := by
      have hp := (hpositive I hI).trans_le hn
      simp only [g, norm_mul]
      exact mul_le_one_of_nonneg (ha _ hp) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_le_one_of_nonneg (hB _ hp) (norm_nonneg _) (hf _))
    have hc (n : ℕ) (hn : n ∈ I.indices) : ‖c n‖ ≤ D n := by
      have hnl := (Finset.mem_Icc.mp hn).1
      have hnp := (hpositive I hI).trans_le hnl
      let w : W := ⟨_, Set.mem_range_self (⟨n, hnp⟩, (T^[n - I.lower]) y)⟩
      have heq : c n = wordCorrelation B n w.val := by
        unfold c wordCorrelation
        congr 1
        apply Finset.sum_congr rfl
        intro t _
        change a (n + t.val) * (B (n + t.val) * f ((T^[n + t.val - I.lower]) y)) =
          B (n + t.val) * (a (n + t.val) * f ((T^[t.val]) ((T^[n - I.lower]) y)))
        rw [← Function.iterate_add_apply, show n + t.val - I.lower = t.val + (n - I.lower) by omega]
        ring
      rw [heq]
      exact le_ciSup (hD hnp) w
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hmean : (∑ n ∈ I.indices, c n) = (∑ t : BlockIndex m, S t.val) / (m : ℂ) := by
      simp only [c, S, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm]
    have he : S 0 - (∑ n ∈ I.indices, c n) =
        (∑ t : BlockIndex m, (S 0 - S t.val)) / (m : ℂ) := by
      rw [hmean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    have herr : ‖S 0 - ∑ n ∈ I.indices, c n‖ ≤ 2 * (m : ℝ) := by
      rw [he, norm_div, Complex.norm_natCast]
      apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).2
      calc
        _ ≤ ∑ t : BlockIndex m, ‖S 0 - S t.val‖ := norm_sum_le _ _
        _ ≤ ∑ _t : BlockIndex m, (2 * (m : ℝ)) := by
          apply Finset.sum_le_sum
          intro t _
          have hshift := norm_sum_shift_sub_le g I.lower I.upper I.lower_le_upper hg t.val
          have ht : (t.val : ℝ) ≤ m := Nat.cast_le.mpr t.isLt.le
          simp only [S, Nat.add_zero, IntegerInterval.indices]
          linarith
        _ = _ := by simp [mul_comm]
    have hmain : ‖∑ n ∈ I.indices, c n‖ ≤ ∑ n ∈ I.indices, D n :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hc)
    change ‖S 0‖ ≤ _
    calc
      _ = ‖(∑ n ∈ I.indices, c n) + (S 0 - ∑ n ∈ I.indices, c n)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hmain herr)
  unfold piecewiseAverage wordPrefixAverage
  change _ ≤ (∑ n ∈ LocalUniformity.initialSegment N, D n) / (N : ℝ) + _
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  calc
    _ ≤ ∑ I ∈ P.intervals, ((∑ n ∈ I.indices, D n) + 2 * (m : ℝ)) :=
      Finset.sum_le_sum hrow
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_biUnion P.disjoint, P.cover]
                simp [mul_comm]

private theorem orbitRow_bddAbove {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (T : Y → Y) (hT : Continuous T) (B a : ArithmeticSequence) (f : C(Y, ℂ))
    (I : IntegerInterval) :
    BddAbove (Set.range fun y : Y =>
      ‖∑ n ∈ I.indices, a n * (B n * f ((T^[n - I.lower]) y))‖) := by
  apply IsCompact.bddAbove
  apply isCompact_range
  apply Continuous.norm
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_const.mul (f.continuous.comp (hT.iterate _)))

private theorem piecewiseAverage_nonneg {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] (T : Y → Y) (hT : Continuous T) (B a : ArithmeticSequence) (f : C(Y, ℂ))
    {N : ℕ} (P : IntervalPartition N) :
    0 ≤ piecewiseAverage T a (fun n y => B n * f y) P := by
  inhabit Y
  exact div_nonneg (Finset.sum_nonneg fun I _ =>
    (norm_nonneg _).trans (le_ciSup (orbitRow_bddAbove T hT B a f I) default)) (Nat.cast_nonneg _)

private theorem piecewise_tendsto_of_oneBounded {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [Nonempty Y] (T : Y → Y) (hT : Continuous T) (hzero : LocalUniformity.HasZeroOrbitBallEntropy T)
    (B : ArithmeticSequence) (hB : OneBounded B) (hword : WordCancellation B)
    (a : ArithmeticSequence) (ha : BoundedPeriodic a) (ha1 : OneBounded a)
    (f : C(Y, ℂ)) (hf : ∀ y, ‖f y‖ ≤ 1)
    (P : (N : ℕ) → IntervalPartition N) (hP : SublinearPartitionCount P) :
    Tendsto (fun N => piecewiseAverage T a (fun n y => B n * f y) (P N)) atTop (𝓝 0) := by
  let W := orbitWordFamily T a f
  have hw (m : ℕ) (w : BlockIndex m → ℂ) (hw : w ∈ W m) (t : BlockIndex m) : w t ∈ K := by
    obtain ⟨⟨⟨n, hn⟩, y⟩, rfl⟩ := hw
    change ‖a (n + t.val) * f ((T^[t.val]) y)‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one_of_nonneg (ha1 _ (by omega)) (norm_nonneg _) (hf _)
  have hlim := hword W (orbitWordFamily_nonempty T a f) hw
    (orbitWordFamily_lowCoveringGrowth T hT hzero a ha f)
  apply tendsto_order.2
  constructor
  · intro ε hε
    exact Eventually.of_forall fun N => hε.trans_le (piecewiseAverage_nonneg T hT B a f (P N))
  · intro ε hε
    have hh : 0 < ε / 2 := by positivity
    obtain ⟨m, hlimm, hm⟩ := (((tendsto_order.1 hlim).2 (ε / 2) hh).and
      (eventually_gt_atTop (0 : ℕ))).exists
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (wordPrefixAverage B (W m)) :=
      ⟨1, show ∀ᶠ N : ℕ in atTop, wordPrefixAverage B (W m) N ≤ 1 from
        Eventually.of_forall fun N => (wordPrefixAverage_mem_Icc B hB (W m) (hw m) N).2⟩
    have hevent := eventually_lt_of_limsup_lt hlimm hbdd
    have herr : Tendsto (fun N : ℕ => (2 * (m : ℝ)) * ((P N).intervals.card / (N : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hP.const_mul (2 * (m : ℝ))
    filter_upwards [hevent, (tendsto_order.1 herr).2 _ hh] with N hN herror
    have hle := piecewiseAverage_le_wordPrefixAverage T B a hB ha1 f hf (P N) hm
    linarith

theorem piecewise_of_wordCancellation : OrbitWordsSpec.piecewiseOfWordCancellationStatement := by
  intro B hB hword Y _ _ _ T hT hzero f a ha P hP
  obtain ⟨⟨C, _, hC⟩, hperiod⟩ := ha
  let A := max 1 C
  let F := max 1 ‖f‖
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hF : 0 < F := zero_lt_one.trans_le (le_max_left _ _)
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hFc : (F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF.ne'
  let a' : ArithmeticSequence := fun n => a n / (A : ℂ)
  let f' : C(Y, ℂ) := ((F : ℂ)⁻¹) • f
  have ha' : OneBounded a' := by
    intro n hn
    simp only [a', norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le]
    exact (div_le_one hA).mpr ((hC n hn).trans (le_max_right _ _))
  have hf' (y : Y) : ‖f' y‖ ≤ 1 := by
    simp only [f', ContinuousMap.smul_apply, smul_eq_mul, ← div_eq_inv_mul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hF.le]
    exact (div_le_one hF).mpr ((f.norm_coe_le_norm y).trans (le_max_right _ _))
  have hperiod' : BoundedPeriodic a' := by
    obtain ⟨q, hq, hqper⟩ := hperiod
    exact ⟨⟨1, zero_le_one, ha'⟩, q, hq, fun n hn => congrArg (· / (A : ℂ)) (hqper n hn)⟩
  have hnorm := piecewise_tendsto_of_oneBounded T hT hzero B hB hword a' hperiod' ha' f' hf' P hP
  have hbound (N : ℕ) :
      piecewiseAverage T a (fun n y => B n * f y) (P N) ≤
        (A * F) * piecewiseAverage T a' (fun n y => B n * f' y) (P N) := by
    unfold piecewiseAverage
    rw [← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro I _
    apply ciSup_le
    intro y
    have heq : (∑ n ∈ I.indices, a n * (B n * f ((T^[n - I.lower]) y))) =
        ((A : ℂ) * (F : ℂ)) * ∑ n ∈ I.indices, a' n * (B n * f' ((T^[n - I.lower]) y)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      simp only [a', f', ContinuousMap.smul_apply, smul_eq_mul]
      field_simp
    rw [heq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hA.le, Real.norm_of_nonneg hF.le]
    exact mul_le_mul_of_nonneg_left (le_ciSup (orbitRow_bddAbove T hT B a' f' I) y)
      (mul_nonneg hA.le hF.le)
  have hupper := hnorm.const_mul (A * F)
  simp only [mul_zero] at hupper
  exact tendsto_const_nhds.squeeze hupper (fun N => piecewiseAverage_nonneg T hT B a f (P N)) hbound

private noncomputable def singleIntervalPartition (N : ℕ) : IntervalPartition N := by
  cases N with
  | zero => exact ⟨∅, by simp, by simp [LocalUniformity.initialSegment]⟩
  | succ N =>
    let I : IntegerInterval := ⟨1, N + 1, by omega⟩
    exact ⟨{I}, by simp,
      by simp [I, IntegerInterval.indices, LocalUniformity.initialSegment]⟩

theorem uniformOrbit_of_piecewise : OrbitWordsSpec.uniformOrbitOfPiecewiseStatement := by
  intro B hM Y _ _ _ T hT hzero f
  let a : ArithmeticSequence := fun _ => 1
  have ha : BoundedPeriodic a := ⟨⟨1, zero_le_one, by simp [a]⟩, 1, Nat.one_pos, by simp [a]⟩
  have hP : SublinearPartitionCount singleIntervalPartition := by
    change Tendsto (fun N : ℕ => (((singleIntervalPartition N).intervals.card : ℕ) : ℝ) / N)
      atTop (𝓝 0)
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    cases N with
    | zero => omega
    | succ N => simp [singleIntervalPartition]
  have hlim := hM Y T hT hzero f a ha singleIntervalPartition hP
  have hcont (N : ℕ) : Continuous fun y : Y => orbitAverage T B f y N := by
    unfold orbitAverage
    exact (continuous_finsetSum _ fun n _ => continuous_const.mul
      (f.continuous.comp (hT.iterate n))).div_const _
  have hlow (N : ℕ) : 0 ≤ ⨆ y : Y, ‖orbitAverage T B f y N‖ := by
    inhabit Y
    exact (norm_nonneg _).trans (le_ciSup (isCompact_range (hcont N).norm).bddAbove default)
  refine tendsto_const_nhds.squeeze' hlim (Eventually.of_forall hlow) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  apply ciSup_le
  intro y
  cases N with
  | zero => omega
  | succ N =>
    let I : IntegerInterval := ⟨1, N + 1, by omega⟩
    have heq : (∑ n ∈ LocalUniformity.initialSegment (N + 1), B n * f ((T^[n]) y)) =
        ∑ n ∈ I.indices, a n * (B n * f ((T^[n - I.lower]) (T y))) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hp : 0 < n := (Finset.mem_Icc.mp hn).1
      simp only [a, one_mul, I]
      rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega]
    rw [orbitAverage, norm_div, Complex.norm_natCast, heq]
    change _ ≤ (∑ J ∈ ({I} : Finset IntegerInterval), ⨆ z : Y,
      ‖∑ n ∈ J.indices, a n * (B n * f ((T^[n - J.lower]) z))‖) / (↑(N + 1) : ℝ)
    rw [Finset.sum_singleton]
    exact div_le_div_of_nonneg_right (le_ciSup (orbitRow_bddAbove T hT B a f I) (T y))
      (Nat.cast_nonneg _)

end OrdinaryV89
