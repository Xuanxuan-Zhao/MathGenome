import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.DyadicWindows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeNorm
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.DyadicWindows

open DyadicWindowsSpec
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (cornerProduct conjugateAt position)
open private norm_conjugateAt from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeNorm

private theorem A_nonneg {s : ℕ} (hs : 2 ≤ s) (m : ℕ) (b : ArithmeticSequence)
    (n : ℕ) : 0 ≤ A s m b n :=
  (AffineCubeNorm.intervalSeminorm (blockInterval m) (by omega : 0 < s)).1.1 _

private theorem A_le_one {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) (hb : OneBounded b) (n : ℕ) : A s m b n ≤ 1 := by
  let f : IntegerSequence := fun i => zeroExtend b ((n : ℤ) + i)
  change blockGowers s m f ≤ 1
  rw [blockGowers_formula]
  apply Real.rpow_le_one _ _ (by positivity)
  · simpa only [LocalUniformity.CubeSpec.intervalCubeMean, LocalUniformity.finiteAverage,
      Finset.expect_eq_sum_div_card, cubes] using
      (AffineCubeCs.intervalCube_power (blockInterval m) f (s := s) (by omega)).2.1
  · let S := cubes s m
    let g : CubeTuple s → ℂ := fun c => cornerProduct (fun _ => f) c.1 c.2
    change ((∑ c ∈ S, g c) / (S.card : ℂ)).re ≤ 1
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, Complex.norm_natCast]
    have hg (c : CubeTuple s) : ‖g c‖ ≤ 1 := by
      change ‖∏ ω : CubeVertex s, conjugateAt ω (f (position c.1 c.2 ω))‖ ≤ 1
      rw [norm_prod]
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro ω _
      have hf (i : ℤ) : ‖f i‖ ≤ 1 := zeroExtend_mem_K b hb _
      rw [norm_conjugateAt]
      exact hf _
    have hsum : ‖∑ c ∈ S, g c‖ ≤ (S.card : ℝ) :=
      (norm_sum_le S g).trans (by simpa using Finset.sum_le_sum (fun c (_ : c ∈ S) => hg c))
    rcases (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card).eq_or_lt with h | h
    · simp [← h]
    · exact (div_le_iff₀ h).2 (by simpa using hsum)

private theorem log_two_pos : 0 < log 2 := Real.log_pos (by norm_num)

private theorem sum_A_le {s m : ℕ} {b : ArithmeticSequence} (hb : OneBounded b)
    {x y : ℝ} (hs : 2 ≤ s) (hy : 0 ≤ y) :
    ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, A s m b n ≤ y := by
  calc
    _ ≤ ∑ _n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (1 : ℝ) :=
      Finset.sum_le_sum (fun n _ => A_le_one hs hb n)
    _ ≤ (⌊y⌋₊ : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
      exact_mod_cast Nat.sub_le _ _
    _ ≤ y := Nat.floor_le hy

private theorem weightedPiece_le {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) {x y : ℝ} (hx : 0 < x) :
    ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, A s m b n / (n : ℝ) ≤
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, A s m b n) / x := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro n hn
  exact div_le_div_of_nonneg_left (A_nonneg hs m b n) hx
    (Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hn).1).le

private theorem dyadic_nonneg {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ dyadicCubeAverage s m b x :=
  div_nonneg (Finset.sum_nonneg (fun n _ => A_nonneg hs m b n)) hx

private theorem dyadic_bounded {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) (hb : OneBounded b) :
    ∀ᶠ x in atTop, dyadicCubeAverage s m b x ≤ 2 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (div_le_iff₀ hx).2 (by
    simpa [dyadicCubeAverage] using sum_A_le (s := s) (m := m) (x := x) hb hs
      (show 0 ≤ 2 * x by positivity))

private theorem dyadic_cobounded {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) :
    IsCoboundedUnder (· ≤ ·) atTop (dyadicCubeAverage s m b) :=
  isCoboundedUnder_le_of_eventually_le atTop <|
    (eventually_ge_atTop (0 : ℝ)).mono fun _ hx => dyadic_nonneg hs hx

private theorem logAverage_nonneg {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) {R : ℝ} (hR : 2 ≤ R) (x : ℝ) :
    0 ≤ logCubeAverage s m b x R :=
  div_nonneg (Finset.sum_nonneg fun n _ => div_nonneg (A_nonneg hs m b n) (by positivity))
    (Real.log_nonneg (by linarith))

private theorem Q_nonneg {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) (hb : OneBounded b) {R : ℝ} (hR : 2 ≤ R) :
    0 ≤ Q s m b R := by
  have hlog : 0 < log R := Real.log_pos (by linarith)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun x => logCubeAverage s m b x R) := by
    refine ⟨R / log R, eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    apply div_le_div_of_nonneg_right _ hlog.le
    refine (weightedPiece_le hs hx).trans ((div_le_iff₀ hx).2 ?_)
    exact sum_A_le hb hs (by positivity)
  apply le_limsup_of_le hbdd
  intro c hc
  obtain ⟨x, hx⟩ := hc.exists
  exact (logAverage_nonneg hs hR x).trans hx

private theorem Q_boundedBelow {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) (hb : OneBounded b) :
    IsBoundedUnder (· ≥ ·) atTop (Q s m b) :=
  ⟨0, eventually_map.mpr <| (eventually_ge_atTop (2 : ℝ)).mono fun _ hR => Q_nonneg hs hb hR⟩

/-- An eventual bound for single dyadic means adds over consecutive dyadic pieces. -/
private theorem weightedDyadic_eventually_le {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) {c : ℝ} (hc : ∀ᶠ x in atTop, dyadicCubeAverage s m b x ≤ c) (J : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊(2 : ℝ) ^ J * x⌋₊, A s m b n / (n : ℝ)) ≤ (J : ℝ) * c := by
  induction J with
  | zero => simp
  | succ J ih =>
      have hpow : 0 < (2 : ℝ) ^ J := by positivity
      have hscale : Tendsto (fun x : ℝ => (2 : ℝ) ^ J * x) atTop atTop :=
        tendsto_id.const_mul_atTop hpow
      filter_upwards [ih, hscale.eventually hc, eventually_gt_atTop (0 : ℝ)]
        with x hfirst hlast hx
      let y := (2 : ℝ) ^ J * x
      have hy : 0 < y := mul_pos hpow hx
      have hxy : x ≤ y :=
        le_mul_of_one_le_left hx.le (one_le_pow₀ (by norm_num) : 1 ≤ (2 : ℝ) ^ J)
      have hyy : y ≤ 2 * y := by linarith
      have hsplit : (2 : ℝ) ^ (J + 1) * x = 2 * y := by
        rw [pow_succ]
        dsimp [y]
        ring
      rw [hsplit, ← Finset.sum_Ioc_consecutive (fun n => A s m b n / (n : ℝ))
        (Nat.floor_mono hxy) (Nat.floor_mono hyy)]
      have hsecond := (weightedPiece_le (s := s) (m := m) (b := b)
        (y := 2 * y) hs hy).trans hlast
      rw [Nat.cast_succ, add_mul, one_mul]
      exact add_le_add hfirst hsecond

theorem dyadicWindowBound : dyadicWindowBoundStatement := by
  intro b hb s m J hs hJ
  let L := limsup (dyadicCubeAverage s m b) atTop
  change Q s m b ((2 : ℝ) ^ J) ≤ L / log 2
  by_contra! h
  obtain ⟨c, hLc, hc⟩ := exists_between ((div_lt_iff₀ log_two_pos).mp h)
  have hevent := eventually_lt_of_limsup_lt hLc (show IsBoundedUnder (· ≤ ·) atTop _ from ⟨2, dyadic_bounded hs hb⟩)
  have hweighted := weightedDyadic_eventually_le hs
    (hevent.mono fun _ hx => hx.le) J
  have hR : 2 ≤ (2 : ℝ) ^ J := by
    simpa using (pow_le_pow_right₀ (show 1 ≤ (2 : ℝ) by norm_num) hJ)
  have hlog : 0 < log ((2 : ℝ) ^ J) := Real.log_pos (by linarith)
  have hQ : Q s m b ((2 : ℝ) ^ J) ≤ c / log 2 := by
    apply limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop (logAverage_nonneg hs hR))
    filter_upwards [hweighted] with x hx
    apply (div_le_iff₀ hlog).2
    calc
      _ ≤ (J : ℝ) * c := hx
      _ = c / log 2 * log ((2 : ℝ) ^ J) := by
        change (J : ℝ) * c = c / Real.log 2 * Real.log ((2 : ℝ) ^ J)
        rw [Real.log_pow]
        field_simp [log_two_pos.ne']
  exact (not_le_of_gt ((div_lt_iff₀ log_two_pos).2 hc)) hQ

private theorem frequently_Q_le {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) (hb : OneBounded b) :
    ∃ᶠ R in atTop, Q s m b R ≤ limsup (dyadicCubeAverage s m b) atTop / log 2 := by
  apply frequently_atTop.2
  intro R
  have hpow : Tendsto (fun J : ℕ => (2 : ℝ) ^ J) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨J, hRJ, hJ⟩ := ((hpow.eventually (eventually_ge_atTop R)).and
    (eventually_ge_atTop (1 : ℕ))).exists
  exact ⟨2 ^ J, hRJ, dyadicWindowBound b hb s m J hs hJ⟩

theorem windowLiminfBound : windowLiminfBoundStatement := by
  intro b hb s m hs
  exact liminf_le_of_frequently_le (frequently_Q_le hs hb) (Q_boundedBelow hs hb)

private theorem u_nonneg {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) (hb : OneBounded b) : 0 ≤ u s m b := by
  refine le_liminf_of_le ?_
    ((eventually_ge_atTop (2 : ℝ)).mono fun _ hR => Q_nonneg hs hb hR)
  refine ⟨limsup (dyadicCubeAverage s m b) atTop / log 2, ?_⟩
  intro c hc
  obtain ⟨_, hlower, hupper⟩ := ((frequently_Q_le (m := m) hs hb).and_eventually
    (eventually_map.mp hc)).exists
  exact hupper.trans hlower

private theorem dyadic_limsup_nonneg {s m : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) (hb : OneBounded b) :
    0 ≤ limsup (dyadicCubeAverage s m b) atTop :=
  le_limsup_of_frequently_le
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx => dyadic_nonneg hs hx).frequently
    (show IsBoundedUnder (· ≤ ·) atTop _ from ⟨2, dyadic_bounded hs hb⟩)

theorem dyadicLimsupTendsto : dyadicLimsupTendstoStatement := by
  intro b hb hU s hs
  apply tendsto_order.2
  constructor
  · intro c hc
    exact Eventually.of_forall fun _ => hc.trans_le (dyadic_limsup_nonneg hs hb)
  · intro c hc
    have hε : 0 < c / 2 := by positivity
    obtain ⟨X₀, m₀, _, h⟩ := (ordinaryLocalUniformity_iff b).mp hU s hs (c / 2) hε
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hbound : limsup (dyadicCubeAverage s m b) atTop ≤ c / 2 := by
      apply limsup_le_of_le (dyadic_cobounded hs)
      filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (m : ℝ)] with X hX hmX
      exact ((le_abs_self _).trans_lt (h X m hX hm hmX)).le
    linarith

private theorem u_boundedBelow {s : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) (hb : OneBounded b) :
    IsBoundedUnder (· ≥ ·) atTop (fun m : ℕ => u s m b) :=
  ⟨0, eventually_map.mpr <| Eventually.of_forall fun m => u_nonneg (m := m) hs hb⟩

private theorem u_boundedAbove {s : ℕ} {b : ArithmeticSequence}
    (hs : 2 ≤ s) (hb : OneBounded b) :
    IsBoundedUnder (· ≤ ·) atTop (fun m : ℕ => u s m b) := by
  refine ⟨2 / log 2, eventually_map.mpr <| Eventually.of_forall fun m =>
    (windowLiminfBound b hb s m hs).trans ?_⟩
  exact div_le_div_of_nonneg_right
    (limsup_le_of_le (dyadic_cobounded hs) (dyadic_bounded hs hb)) log_two_pos.le

theorem ordinaryImpliesLogarithmic : ordinaryImpliesLogarithmicStatement := by
  intro b hb hU s hs
  let v := fun m : ℕ => u s m b
  change liminf v atTop = 0
  apply le_antisymm _ (le_liminf_of_le (u_boundedAbove hs hb).isCoboundedUnder_ge
    (Eventually.of_forall fun m => u_nonneg (m := m) hs hb))
  by_contra! h
  obtain ⟨ε, hε, hε'⟩ := exists_between h
  have hevent := (tendsto_order.1 (dyadicLimsupTendsto b hb hU s hs)).2
    (ε * log 2) (mul_pos hε log_two_pos)
  have hlim : liminf v atTop ≤ ε := by
    apply liminf_le_of_frequently_le _ (u_boundedBelow hs hb)
    exact (hevent.mono fun m hm =>
      (windowLiminfBound b hb s m hs).trans ((div_le_iff₀ log_two_pos).2 hm.le)).frequently
  exact hε'.not_ge hlim

theorem dyadicDeviationsOfNotC : dyadicDeviationsOfNotCStatement := by
  intro b hb s hs hC
  have hlim := le_liminf_of_le (u_boundedAbove hs hb).isCoboundedUnder_ge
    (Eventually.of_forall fun m => u_nonneg (m := m) hs hb)
  have hpos : 0 < liminf (fun m => u s m b) atTop :=
    lt_of_le_of_ne hlim (Ne.symm hC)
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hpos
  refine ⟨δ * log 2, mul_pos hδ log_two_pos, ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf hδ' (u_boundedBelow hs hb)] with m hm
  have hlt : δ * log 2 < limsup (dyadicCubeAverage s m b) atTop :=
    (lt_div_iff₀ log_two_pos).mp (hm.trans_le (windowLiminfBound b hb s m hs))
  have hfreq := frequently_atTop.1 (frequently_lt_of_lt_limsup (dyadic_cobounded hs) hlt)
  intro Y
  obtain ⟨X, hX, hη⟩ := hfreq (max Y (Real.exp (m : ℝ)))
  exact ⟨X, (le_max_left _ _).trans hX, (le_max_right _ _).trans hX, hη⟩

end OrdinaryV89.DyadicWindows
