import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Iter
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ChangeOfScale
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.BinStep
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Geometry.Manifold.Diffeomorph

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChangeOfScale
open Filter MeasureTheory
open scoped BigOperators Topology

namespace LocalUniformity.Iter

open BinStepSpec DownSpec IterSpec

noncomputable section

open private scheduleGrowth from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sched

private theorem width_bound {x : ℝ} (hx : Real.exp 2 ≤ x) :
    x ^ (1 / 8 : ℝ) * bandWidth x ≤ (Real.sqrt x)⁻¹ := by
  have hx₀ : 0 < x := (Real.exp_pos _).trans_le hx
  have hlog : 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx₀).2 hx
  rw [bandWidth, Real.sqrt_eq_rpow, ← Real.rpow_neg hx₀.le,
    Real.rpow_def_of_pos hx₀, Real.rpow_def_of_pos hx₀, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (show 0 ≤ Real.log x by linarith) (sq_nonneg (Real.log x)),
    mul_nonneg (show 0 ≤ Real.log x - 2 by linarith)
      (show 0 ≤ Real.log x ^ 2 by positivity),
    sq_nonneg (Real.log x - 1)]

theorem supportSum_conditional : supportSumStatement := by
  intro X H m t hs
  have hinv : Tendsto (fun j => 2 * (Real.sqrt (t j 0))⁻¹) atTop (𝓝 (2 * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hs.2.1))
  rw [mul_zero] at hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
  · filter_upwards [hs.2.2] with j hj
    exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (Real.rpow_nonneg (hj.2.2.1 i (Finset.mem_Icc.mp hi).2).le _) (Real.exp_nonneg _)
  · filter_upwards [scheduleGrowth hs (Real.exp 2)] with j hj
    rw [← Finset.Ico_add_one_right_eq_Icc]
    calc
      _ ≤ ∑ i ∈ Finset.Ico 1 (m j + 1), (Real.sqrt (t j i))⁻¹ :=
        Finset.sum_le_sum fun i hi => width_bound ((le_max_right _ _).trans
          (hj.1 i (by have := (Finset.mem_Ico.mp hi).2; omega)))
      _ ≤ 2 * (Real.sqrt (t j 0))⁻¹ := by
        have invStep (i : ℕ) (hi : i < m j) :
            (Real.sqrt (t j (i + 1)))⁻¹ ≤ (Real.sqrt (t j i))⁻¹ / 2 := by
          have ht : 0 < t j i := zero_lt_one.trans_le ((le_max_left _ _).trans (hj.1 i hi.le))
          have hs := Real.sqrt_le_sqrt (hj.2 i hi)
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]] at hs
          calc
            _ ≤ (2 * Real.sqrt (t j i))⁻¹ := inv_anti₀ (by positivity) hs
            _ = _ := by ring
        have hpartial (k : ℕ) (hk : k ≤ m j) :
            (∑ i ∈ Finset.Ico 1 (k + 1), (Real.sqrt (t j i))⁻¹) +
              (Real.sqrt (t j k))⁻¹ ≤ (Real.sqrt (t j 0))⁻¹ := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
            linarith [ih (by omega), invStep k (by omega)]
        linarith [hpartial (m j) le_rfl, inv_nonneg.mpr (Real.sqrt_nonneg (t j (m j))),
          inv_nonneg.mpr (Real.sqrt_nonneg (t j 0))]

private theorem next_bias {x y : ℝ} (hx : 200 ^ (4 : ℕ) ≤ x)
    (hy : y = Real.exp (Real.sqrt x)) :
    2 * y ^ (-1 / 100 : ℝ) ≤ Real.exp (-(x ^ (1 / 4 : ℝ))) := by
  have hx₀ : 0 < x := (by norm_num : (0 : ℝ) < 200 ^ (4 : ℕ)).trans_le hx
  have hb : (200 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    calc
      200 = ((200 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 200)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have he := Real.add_one_le_exp (1 : ℝ)
  rw [hy, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  refine (mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Real.exp 1) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, Real.sqrt_eq_rpow,
    show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.rpow_add hx₀]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (Real.rpow_nonneg hx₀.le (1 / 4 : ℝ))]

private theorem bandWidth_nonneg (x : ℝ) : 0 ≤ bandWidth x := Real.exp_nonneg _

private def budget (x : ℝ) : ℝ := x ^ (1 / 8 : ℝ) * bandWidth x

private theorem budget_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ budget x :=
  mul_nonneg (Real.rpow_nonneg hx _) (bandWidth_nonneg x)

private theorem allowance_succ (C : ℝ) (e : Stage) (i : ℕ) (hi : 1 ≤ i) :
    supportAllowance C e (i + 1) = supportAllowance C e i + C * budget (e.t i) := by
  unfold supportAllowance budget
  rw [Finset.sum_Ico_succ_top hi, mul_add]

private theorem range_subset {Z A B A' B' : ℝ} (hZ : 0 ≤ Z) (hA : A' ≤ A) (hB : B ≤ B') :
    QuantSpec.locationRange Z A B ⊆ QuantSpec.locationRange Z A' B' :=
  Set.Icc_subset_Icc (mul_le_mul_of_nonneg_right hA hZ) (mul_le_mul_of_nonneg_right hB hZ)

private theorem unit_widen {N : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold N k} {F : M.Quotient → ℂ} {θ Y P A B A' B' : ℝ}
    {l : ℕ} {f : Representative} (hZ : 0 ≤ levelScale Y P l) (hA : A' ≤ A)
    (hB : B ≤ B') (hf : isUnitTest F θ Y P l A B f) :
    isUnitTest F θ Y P l A' B' f :=
  ⟨hf.1, fun y hy => hf.2.1 y (fun h => hy (range_subset hZ hA hB h)), hf.2.2⟩

private theorem positive_level {Y P : ℝ} (hY : 0 < Y) (hP : 0 < P) (l : ℕ) :
    0 < levelScale Y P l := by
  cases l with
  | zero => exact div_pos hY hP
  | succ l => exact mul_pos hY (pow_pos hP _)

private theorem sampled_nonneg {θ y : ℝ} {n : ℤ} (hy : 0 < y)
    (hn : n ∈ (window θ y).integers) : 0 ≤ n := by
  exact (Int.floor_nonneg.mpr hy.le).trans (Finset.mem_Ioc.mp hn).1.le

private theorem pairing_congr_samples {θ : ℝ} {W V : ℤ → ℝ}
    {f g a b : Representative}
    (h : ∀ y > 0, ∀ n ∈ (window θ y).integers,
      (W n : ℂ) * (f y n * conjugate (a y n)) =
        (V n : ℂ) * (g y n * conjugate (b y n))) :
    pairing θ W f a = pairing θ V g b := by
  unfold pairing
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  unfold pairingIntegrand ShortInterval.average
  rw [Finset.sum_congr rfl (h y hy)]

private theorem replace_grid_weight (old : Option (Finset ℕ × (ℕ → ℝ))) (θ : ℝ)
    (f a : Representative) :
    pairing θ (PairingSpec.previousGridWeight old) f a =
      pairing θ (fun n => QuantSpec.previousWeight old n.toNat) f a := by
  apply pairing_congr_samples
  intro y hy n hn
  have h : n.natAbs = n.toNat := by have := sampled_nonneg hy hn; omega
  rw [PairingSpec.previousGridWeight, h]

private theorem same_grid_sample {θ : ℝ} (old : Option (Finset ℕ × (ℕ → ℝ)))
    (f : Representative) :
    weightedSample θ (PairingSpec.previousGridWeight old) f =
      weightedSample θ (fun n => QuantSpec.previousWeight old n.toNat) f := by
  funext x
  by_cases hx : 0 < x.1 ∧ x.2 ∈ (window θ x.1).integers
  · have h : x.2.natAbs = x.2.toNat := by have := sampled_nonneg hx.1 hx.2; omega
    simp [weightedSample, hx, PairingSpec.previousGridWeight, h]
  · simp [weightedSample, hx]

private def cut (S : Set ℝ) (a : Representative) : Representative := S.indicator a

private theorem cut_measurable {S : Set ℝ} (hS : MeasurableSet S) {a : Representative}
    (ha : measurableRepresentative a) : measurableRepresentative (cut S a) := by
  intro n
  convert (ha n).indicator hS using 1
  funext y
  by_cases hy : y ∈ S <;> simp [cut, hy]

/-- Split the location range into two tests, each supported in a range of ratio two. -/
private theorem cut_split {N : NilpotentLieGroup.{0,0}} {k : ℕ} {M : FilteredNilmanifold N k}
    {F : M.Quotient → ℂ} {θ Y P A B : ℝ} {b : Representative}
    (hY : 0 < Y) (hAB : B ≤ 4 * A)
    (hb : isUnitTest F θ Y P 1 A B b) :
    let b₁ := cut (Set.Iic (2 * A * Y)) b
    let b₂ := cut (Set.Ioi (2 * A * Y)) b
    isUnitTest F θ Y P 1 A (2 * A) b₁ ∧
      isUnitTest F θ Y P 1 (B / 2) B b₂ ∧ b₁ + b₂ = b := by
  dsimp only
  have hscale : levelScale Y P 1 = Y := by simp [levelScale]
  have closedCut (S : Set ℝ) (y : ℝ) (hy : 0 < y) :
      sampleOn (window θ y) (cut S b y) ∈ AtomSpec.closedAtomHull F (window θ y) := by
    by_cases h : y ∈ S
    · rw [cut, Set.indicator_of_mem h]
      exact hb.2.2 y hy
    · rw [cut, Set.indicator_of_notMem h]
      exact subset_closure (subset_convexHull ℝ _ (Atoms.zeroAtom F _))
  refine ⟨⟨cut_measurable measurableSet_Iic hb.1, ?_, closedCut _⟩,
    ⟨cut_measurable measurableSet_Ioi hb.1, ?_, closedCut _⟩, ?_⟩
  · intro y hy n hn
    by_cases h : y ≤ 2 * A * Y
    · rw [cut, Set.indicator_of_mem (show y ∈ Set.Iic _ from h)]
      apply hb.2.1 y _ n hn
      rw [hscale] at hy ⊢
      exact fun hy' => hy ⟨hy'.1, h⟩
    · rw [cut, Set.indicator_of_notMem (show y ∉ Set.Iic _ from h)]
      rfl
  · intro y hy n hn
    by_cases h : 2 * A * Y < y
    · rw [cut, Set.indicator_of_mem (show y ∈ Set.Ioi _ from h)]
      apply hb.2.1 y _ n hn
      rw [hscale] at hy ⊢
      exact fun hy' => hy ⟨(mul_le_mul_of_nonneg_right (by linarith) hY.le).trans h.le, hy'.2⟩
    · rw [cut, Set.indicator_of_notMem (show y ∉ Set.Ioi _ from h)]
      rfl
  · funext y n
    change cut _ b y n + cut _ b y n = b y n
    by_cases h : y ≤ 2 * A * Y
    · have h' : y ∉ Set.Ioi (2 * A * Y) := not_lt_of_ge h
      rw [cut, Set.indicator_of_mem (show y ∈ Set.Iic _ from h), cut, Set.indicator_of_notMem h']
      exact add_zero _
    · have h' : y ∈ Set.Ioi (2 * A * Y) := lt_of_not_ge h
      rw [cut, Set.indicator_of_notMem (show y ∉ Set.Iic _ from h), cut, Set.indicator_of_mem h']
      exact zero_add _

private theorem heat_log_ratio {L : Filter ℕ} {T h P c : ℕ → ℝ}
    (hg : QuantSpec.GrowthRegime L T h P)
    (hc : ∀ᶠ j in L, (1 / 2 : ℝ) ≤ c j ∧ c j ≤ 2) :
    Tendsto (fun j => Real.log (c j * h j) / Real.log (h j)) L (𝓝 1) ∧
    Tendsto (fun j => Real.log (h j)) L atTop := by
  have ht := ((Real.tendsto_log_atTop.comp hg.1).atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hg.1))
  have hr := hg.2.2.1.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hh : Tendsto (fun j => Real.log (Real.log (h j))) L atTop := by
    apply tendsto_atTop_mono' L _ (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hr, hg.1.eventually_gt_atTop 1] with j hj htj
    simpa only [pow_two, Function.comp_apply] using (le_div_iff₀ (pow_pos (Real.log_pos htj) 2)).mp hj
  have hh' : Tendsto (fun j => Real.log (h j)) L atTop :=
    (Real.tendsto_exp_atTop.comp hh).congr' (hg.2.1.mono fun j hj =>
      Real.exp_log (Real.log_pos hj.1))
  have hz : Tendsto (fun j => Real.log (c j) / Real.log (h j)) L (𝓝 0) := by
    have hb : Tendsto (fun j => Real.log 2 * (Real.log (h j))⁻¹) L (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hh'.inv_tendsto_atTop
    apply squeeze_zero_norm' _ hb
    filter_upwards [hc, hh'.eventually_gt_atTop 0] with j hj hhj
    have hcj : 0 < c j := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hj.1
    have hloglo := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hj.1
    have hloghi := Real.log_le_log hcj hj.2
    have hlog : |Real.log (c j)| ≤ Real.log 2 := by
      rw [← inv_eq_one_div, Real.log_inv] at hloglo
      exact abs_le.mpr ⟨hloglo, hloghi⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hhj, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hhj.le)
  refine ⟨?_, hh'⟩
  have hh'' := hz.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at hh''
  apply hh''.congr'
  filter_upwards [hc, hg.2.1] with j hj hj'
  have hcj : 0 < c j := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hj.1
  simp only [Real.log_mul hcj.ne' (by linarith [hj'.1] : h j ≠ 0), add_div,
    div_self (Real.log_pos hj'.1).ne']

private theorem rescale_local {L : Filter ℕ} {T h P X c : ℕ → ℝ}
    {S : ℕ → Finset ℕ} {ν : ℕ → ℕ → ℝ}
    (hg : QuantSpec.LocalScale L T h P X S ν)
    (hc : ∀ᶠ j in L, (1 / 2 : ℝ) ≤ c j ∧ c j ≤ 2) :
    QuantSpec.LocalScale L T (fun j => c j * h j) P X S ν := by
  obtain ⟨hr, hh⟩ := heat_log_ratio hg.1 hc
  have hp : ∀ᶠ j in L, 1 < c j * h j ∧ 1 < P j := by
    filter_upwards [hc, hg.1.2.1, hh.eventually_gt_atTop (Real.log 2)] with j hj hj' hj''
    have hh₂ : 2 < h j := (Real.log_lt_log_iff (by norm_num) (by linarith [hj'.1])).mp hj''
    refine ⟨lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hj.1 (by linarith)), hj'.2⟩
    linarith
  have hd := (Real.continuousAt_log (x := 1) one_ne_zero).tendsto.comp hr
  simp only [Real.log_one, Function.comp_def] at hd
  have hd' := hd.div_atTop (by simpa only [pow_two] using (Real.tendsto_log_atTop.comp hg.1.1).atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hg.1.1))
  refine ⟨⟨hg.1.1, hp, ?_, hg.1.2.2.2⟩, hg.2⟩
  have hh' := hd'.add hg.1.2.2.1
  rw [zero_add] at hh'
  apply hh'.congr'
  filter_upwards [hp, hg.1.2.1] with j hj hj'
  simp only [Function.comp_apply]
  rw [Real.log_div (Real.log_pos hj.1).ne' (Real.log_pos hj'.1).ne']
  ring

private theorem rescale_old {L : Filter ℕ} {T h P R c : ℕ → ℝ}
    {O : ℕ → Finset ℕ} {μ : ℕ → ℕ → ℝ}
    (hg : QuantSpec.GrowthRegime L T h P)
    (ho : QuantSpec.PreviousPrimeBand L T h R O μ)
    (hc : ∀ᶠ j in L, (1 / 2 : ℝ) ≤ c j ∧ c j ≤ 2)
    (hp : ∀ᶠ j in L, 1 < c j * h j) :
    QuantSpec.PreviousPrimeBand L T (fun j => c j * h j) R O μ := by
  refine ⟨(ho.1.and hp).mono fun _ hj => ⟨hj.2, hj.1.2⟩, ?_, ho.2.2⟩
  have hd := ho.2.1.div (heat_log_ratio hg hc).1 one_ne_zero
  rw [div_self one_ne_zero] at hd
  apply hd.congr'
  filter_upwards [hp, hg.2.1] with j hj hj'
  change (Real.log (R j) / Real.log (h j)) / (Real.log (c j * h j) / Real.log (h j)) = _
  field_simp [ne_of_gt (Real.log_pos hj), ne_of_gt (Real.log_pos hj'.1)]

private def inputWeight (e : Stage) (i : ℕ) (history : ℕ → ℕ) (n : ℕ) : ℝ :=
  e.past i history n * bandWeight (e.band (i + 1)) n * e.future i n

private def binInputWeight (e : Stage) (i k : ℕ) (history : ℕ → ℕ) (n : ℕ) : ℝ :=
  e.past i history n * primeDrawWeight (e.primes i k) (harmonicLaw (e.primes i k)) 1 n *
    e.future i n

private def StageOutput {N : NilpotentLieGroup.{0,0}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (C : ℝ) (e : Stage) (i k' : ℕ) (history : ℕ → ℕ)
    (r : ArithmeticSequence) (b : Representative) : Prop :=
  isUnitTest F e.heat (e.scale i history) (e.left i k') (e.degree i)
    (lower C e (i + 1)) (upper C e (i + 1)) b ∧
  Real.exp (-(e.t i ^ (1 / 4 : ℝ))) ≤
    ‖correlation e.heat (outputWeight e i k' history) r b‖

private theorem support_bounds {X H : ℕ → ℝ} {m : ℕ → ℕ} {t : ℕ → ℕ → ℝ}
    (hs : SchedSpec.scheduledAlong X H m t) (b₁ B₁ b₂ B a : ℝ) (s₀ : ℕ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ j in atTop, ∀ i ≤ m j + 1,
      let e := sequenceStage b₁ B₁ b₂ B a s₀ X m t j
      0 ≤ supportAllowance C e i ∧
      (1 / 2 : ℝ) ≤ lower C e i ∧ upper C e i ≤ 4 ∧ upper C e i ≤ 4 * lower C e i := by
  let sum := fun j => ∑ i ∈ Finset.Icc 1 (m j), budget (t j i)
  have ht : Tendsto (fun j => C * sum j) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul (supportSum_conditional X H m t hs)
  rw [mul_zero] at ht
  let δ := Real.log (4 / 3) / 2
  have hδ : 0 < δ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  filter_upwards [ht.eventually (eventually_le_nhds hδ), hs.2.2] with j hj hsch
  intro i hi
  let e := sequenceStage b₁ B₁ b₂ B a s₀ X m t j
  have hsum : supportAllowance C e i ≤ δ := by
    apply le_trans (mul_le_mul_of_nonneg_left _ hC) hj
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => by
      have := Finset.mem_Ico.mp hl
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩)
      fun l hl _ => budget_nonneg (hsch.2.2.1 l (Finset.mem_Icc.mp hl).2).le
  have hδ' : δ ≤ Real.log (4 / 3) := by dsimp [δ] at hδ ⊢; linarith
  have he : Real.exp (supportAllowance C e i) ≤ 4 / 3 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
    exact Real.exp_le_exp.mpr (hsum.trans hδ')
  refine ⟨mul_nonneg hC (Finset.sum_nonneg fun l hl =>
    budget_nonneg (hsch.2.2.1 l (by have := (Finset.mem_Ico.mp hl).2; omega)).le), ?_, ?_, ?_⟩
  · unfold lower
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact he.trans (by norm_num)
  · change 3 * Real.exp (supportAllowance C e i) ≤ 4
    linarith
  · change 3 * Real.exp (supportAllowance C e i) ≤ 4 * Real.exp (-supportAllowance C e i)
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add]
    have hh : Real.exp (supportAllowance C e i + supportAllowance C e i) ≤ 4 / 3 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
      exact Real.exp_le_exp.mpr (by dsimp [δ] at hsum; linarith)
    linarith

private def cost (amp : ChangeOfScaleSpec.oneChangeOfScaleStatement.{0}) (s : ℕ)
    (hs : 2 ≤ s) : ℝ := (amp s hs).choose

private def commonCost (amp : ChangeOfScaleSpec.oneChangeOfScaleStatement.{0})
    (s : ℕ) (hs : 2 ≤ s) : ℝ := max (cost amp 2 le_rfl) (cost amp s hs)

private theorem level_rescale (c Y P : ℝ) (l : ℕ) :
    levelScale (c * Y) P l = c * levelScale Y P l := by
  cases l <;> simp [levelScale, mul_div_assoc, mul_assoc]

private theorem unit_rescale {N : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold N k} {F : M.Quotient → ℂ} {θ c Y P A B : ℝ}
    {l : ℕ} {b : Representative} :
    isUnitTest F θ (c * Y) P l A B b ↔ isUnitTest F θ Y P l (c * A) (c * B) b := by
  simp only [isUnitTest, level_rescale, QuantSpec.locationRange]
  rw [show A * (c * levelScale Y P l) = c * A * levelScale Y P l by ring,
    show B * (c * levelScale Y P l) = c * B * levelScale Y P l by ring]

private theorem widen_output {C C' c : ℝ} {e : Stage} {i : ℕ}
    (hi : 1 ≤ i) (ht : 0 ≤ e.t i) (hC : 0 ≤ C') (hCC : C' ≤ C)
    (hlo : lower C e i ≤ c) (hup : c * 2 ≤ upper C e i) :
    let Δ := C' * wordBudget (e.t i) * bandWidth (e.t i)
    lower C e (i + 1) ≤ c * Real.exp (-Δ) ∧
      c * (2 * Real.exp Δ) ≤ upper C e (i + 1) := by
  let Δ := C' * wordBudget (e.t i) * bandWidth (e.t i)
  have hΔ : Δ ≤ C * budget (e.t i) := by
    unfold Δ budget
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul hCC ?_ (Nat.cast_nonneg _) (hC.trans hCC))
      (bandWidth_nonneg _)
    exact Nat.floor_le (Real.rpow_nonneg ht _)
  change _ ≤ c * Real.exp (-Δ) ∧ c * (2 * Real.exp Δ) ≤ _
  unfold lower upper
  rw [allowance_succ C e i hi, neg_add, Real.exp_add, Real.exp_add]
  exact ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hΔ)) (Real.exp_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hlo (Real.exp_nonneg _)),
    by rw [← mul_assoc, ← mul_assoc]; exact
      (mul_le_mul_of_nonneg_right hup (Real.exp_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hΔ) (mul_nonneg (by norm_num) (Real.exp_nonneg _)))⟩

private theorem selectedStages
    (amp : ChangeOfScaleSpec.oneChangeOfScaleStatement.{0})
    {b₁ B₁ b₂ B a : ℝ} (hE : SchedSpec.fixedExponents b₁ B₁ b₂ B a)
    {s₀ : ℕ} (hs₀ : 2 ≤ s₀)
    {N : NilpotentLieGroup.{0,0}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable basis F)
    {X H : ℕ → ℝ} {m : ℕ → ℕ} {t : ℕ → ℕ → ℝ}
    (hSchedule : SchedSpec.scheduledAlong X H m t)
    (i k' : ℕ → ℕ) (history : ℕ → ℕ → ℕ) (r α : ℕ → ArithmeticSequence)
    (test : ℕ → Representative) (center : ℕ → ℝ)
    (ha : let e := sequenceStage b₁ B₁ b₂ B a s₀ X m t
      ∀ᶠ j in atTop, 1 ≤ i j ∧ i j ≤ m j ∧ (e j).good (i j) (k' j) ∧
        (∀ l ∈ Finset.Ico 1 (i j), (e j).good l (history j l)) ∧
        DilSpec.DilationHypotheses B (X j) (r j) (α j) ∧
        lower (commonCost amp s₀ hs₀) (e j) (i j) ≤ center j ∧
        center j * 2 ≤ upper (commonCost amp s₀ hs₀) (e j) (i j) ∧
        isUnitTest F (e j).heat ((e j).scale (i j) (history j)) ((e j).left (i j) (k' j))
          1 (center j) (center j * 2) (test j) ∧
        (t j (i j)) ^ (-1 / 100 : ℝ) / 2 ≤
          ‖correlation (e j).heat (binInputWeight (e j) (i j) (k' j) (history j)) (r j) (test j)‖) :
    let e := sequenceStage b₁ B₁ b₂ B a s₀ X m t
    ∀ᶠ j in atTop, ∃ b, StageOutput F (commonCost amp s₀ hs₀) (e j) (i j) (k' j) (history j) (r j) b := by
  classical
  let C := commonCost amp s₀ hs₀
  have hC : 0 ≤ C := ((amp 2 le_rfl).choose_spec.1).trans (le_max_left _ _)
  let e := sequenceStage b₁ B₁ b₂ B a s₀ X m t
  let T := fun j => t j (i j)
  let Y := fun j => (e j).scale (i j) (history j)
  let P := fun j => (e j).left (i j) (k' j)
  let S := fun j => (e j).primes (i j) (k' j)
  let R := fun j => (e j).left (i j - 1) (history j (i j - 1))
  let O := fun j => (e j).primes (i j - 1) (history j (i j - 1))
  let θ := fun j => (e j).heat
  let h := fun j => θ j * Y j
  let W := fun j => (e j).old (i j) (history j)
  let f := fun j => (e j).vector (i j) (k' j) (history j) (r j)
  obtain ⟨hScale, hLaw, ⟨K, hK, hBounds⟩, hPrev⟩ :=
    BinStep.scale b₁ B₁ b₂ B a hE X H m t hSchedule i k' history
      (ha.mono fun j hj => ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1⟩)
  have hLog : ∀ᶠ j in atTop, 2 ≤ Real.log (X j) :=
    (Real.tendsto_log_atTop.comp hSchedule.1.1).eventually_ge_atTop 2
  have hCoef : ∀ᶠ j in atTop, bandLaw (T j) (P j) (S j) (harmonicLaw (S j)) ∧
      ∀ p ∈ S j, ‖α j p‖ ≤ 1 := by
    filter_upwards [ha, hLog, hLaw] with j hj hL hLw
    refine ⟨hLw.2.2.2, fun p hp => ?_⟩
    have hp' := hLw.2.2.2.1.2 p hp
    refine (hj.2.2.2.2.1.2 p hp'.1 (?_)).1
    calc
      (p : ℝ) ≤ 2 * P j := hp'.2.2.1
      _ ≤ Real.log (X j) * Real.log (X j) ^ (1 / 10 : ℝ) :=
        mul_le_mul hL hLw.2.2.1 (show 0 ≤ P j by have hpp : (p : ℝ) ≤ 2 * P j := hp'.2.2.1; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]) (by linarith)
      _ = Real.log (X j) ^ (1 + 1 / 10 : ℝ) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by linarith [hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1])
  have hnorm := BinStep.norm b₁ B₁ b₂ B a hE X H m t hSchedule
  have hexact := BinStep.exactStage b₁ B₁ b₂ B a hE s₀ hs₀ basis F hF X H m t hSchedule
  have hsupp := support_bounds hSchedule b₁ B₁ b₂ B a s₀ hC
  let Y' := fun j => center j * Y j
  let h' := fun j => center j * h j
  have hc : ∀ᶠ j in atTop, 1 / 2 ≤ center j ∧ center j ≤ 2 := by
    filter_upwards [ha, hsupp] with j hj hsu
    have hsu' := hsu (i j) (by have := hj.2.1; omega)
    exact ⟨hsu'.2.1.trans hj.2.2.2.2.2.1, by linarith [hsu'.2.2.1, hj.2.2.2.2.2.2.1]⟩
  have hB' : ∀ᶠ j in atTop, 0 < Y' j ∧
      X j * Real.log (X j) ^ (-(K + 1)) ≤ Y' j ∧
      Y' j ≤ X j * Real.log (X j) ^ (K + 1) := by
    filter_upwards [hBounds, hc, hLog, hScale.2.choose_spec.2] with j hj hc' hL hX
    have hL₀ : 0 < Real.log (X j) := by linarith
    have hX₀ : 0 < X j := zero_lt_one.trans hX.1
    refine ⟨mul_pos (by linarith [hc'.1]) hj.1, ?_, ?_⟩
    · rw [neg_add, Real.rpow_add hL₀, ← mul_assoc, Real.rpow_neg_one]
      have hi : (Real.log (X j))⁻¹ ≤ (1 / 2 : ℝ) := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hL
      rw [mul_comm (X j * _)]
      exact mul_le_mul (hi.trans hc'.1) hj.2.1 (mul_nonneg hX₀.le (Real.rpow_nonneg hL₀.le _)) (by linarith [hc'.1])
    · rw [Real.rpow_add hL₀, ← mul_assoc, Real.rpow_one, mul_comm (X j * _)]
      exact mul_le_mul (hc'.2.trans hL) hj.2.2 hj.1.le hL₀.le
  have hFix (s : ℕ) (hs : 2 ≤ s) (hCC : cost amp s hs ≤ C) (useOld : Bool) :
      ∀ᶠ j in atTop, (e j).degree (i j) = s → decide (1 < i j) = useOld →
        ∃ b, StageOutput F C (e j) (i j) (k' j) (history j) (r j) b := by
    let U : Set ℕ := {j | (e j).degree (i j) = s ∧ decide (1 < i j) = useOld}
    let L : Filter ℕ := atTop ⊓ 𝓟 U
    have hle : L ≤ atTop := inf_le_left
    have hg : QuantSpec.LocalScale L T h P X S (fun j => harmonicLaw (S j)) :=
      ⟨⟨hScale.1.1.mono_left hle, hle hScale.1.2.1, hScale.1.2.2.1.mono_left hle,
        let ⟨C, hC, hb⟩ := hScale.1.2.2.2; ⟨C, hC, hle hb⟩⟩,
        let ⟨C, hC, hb⟩ := hScale.2; ⟨C, hC, hle hb⟩⟩
    have hg' := rescale_local hg (hle hc)
    have hprev : useOld = true → QuantSpec.PreviousPrimeBand L T h' R O (fun j => harmonicLaw (O j)) := by
      intro hb
      have hle' : L ≤ atTop ⊓ 𝓟 {j | 1 < i j} :=
        inf_le_inf_left _ (Filter.principal_mono.mpr fun j hj => by
          have hu : decide (1 < i j) = useOld := hj.2
          rw [hb] at hu
          exact of_decide_eq_true hu)
      exact rescale_old hg.1 ⟨hle' hPrev.1, hPrev.2.1.mono_left hle',
        let ⟨C, hC, hb⟩ := hPrev.2.2; ⟨C, hC, hle' hb⟩⟩ (hle hc)
        (hg'.1.2.1.mono fun _ hj => hj.1)
    have hAmp := (amp s hs).choose_spec.2 (ι := ℕ)
    have hApplied := hAmp L T h' P X Y' R S O (fun j => harmonicLaw (S j))
      (fun j => harmonicLaw (O j)) useOld α 1 2 basis F hF hg'
      hprev (hle hCoef) (by norm_num) (by norm_num) (hle (hB'.mono fun _ h => h.1))
      ⟨K + 1, by linarith, hle (hB'.mono fun _ h => h.2)⟩
    have hevent := eventually_inf_principal.mp hApplied
    filter_upwards [hevent, ha, hc, hBounds, hScale.1.2.1, hnorm, hexact, hsupp,
      hSchedule.2.2] with j happ hj hc' hY hP hn hx hsu hsch
    intro hdegree hold
    rcases hj with ⟨hi, him, hk, hhist, hr, hlow, hupp, ht, hbias⟩
    have hθ : θ j = h' j / Y' j := by
      change θ j = center j * (θ j * Y j) / (center j * Y j)
      have hnY : Y j ≠ 0 := hY.1.ne'
      apply (eq_div_iff (mul_ne_zero (by linarith [hc'.1]) hnY)).2
      ring
    have heq : WeightMomSpec.oldLaw useOld O (fun j => harmonicLaw (O j)) j = W j := by
      rw [← hold]
      by_cases hh : 1 < i j <;> simp [WeightMomSpec.oldLaw, W, Stage.old, hh, O, e, sequenceStage]
    have hAmp' := happ (show j ∈ U from ⟨hdegree, hold⟩)
    dsimp only at hAmp'
    rw [← hθ, heq] at hAmp'
    let V := PairingSpec.previousGridWeight (W j)
    let D : Representative → Representative := down (S j) (harmonicLaw (S j)) (α j)
    have hn' := hn (i j) hi him (k' j) (history j) hk hhist (r j) hr.1
    have hfinite : finiteNorm (θ j) V (f j) := by
      refine ⟨hn'.1.1, ?_⟩
      rw [show V = PairingSpec.previousGridWeight (W j) from rfl, same_grid_sample]
      exact hn'.1.2
    have hfn : sampleNorm (θ j) V (f j) ≤ (T j) ^ (1 / 100 : ℝ) := by
      unfold sampleNorm
      rw [replace_grid_weight]
      exact hn'.2
    have hpos (l : ℕ) : 0 < levelScale (Y j) (P j) l :=
      positive_level hY.1 (zero_lt_one.trans hP.2) l
    have hwide := unit_widen (hpos 1).le ((hsu _ (by omega)).2.1.trans hlow)
      (hupp.trans (hsu _ (by omega)).2.2.1) ht
    have hIn := hx (i j) hi him (k' j) (history j) hk hhist (r j) (α j) hr
      1 (.inl rfl) (test j) hwide
    simp only [Function.iterate_one] at hIn
    have hin : (1 / 2 : ℝ) * (T j) ^ (-1 / 100 : ℝ) ≤ ‖pairing (θ j) V (f j) (D (test j))‖ := by
      rw [replace_grid_weight, hIn, one_div_mul_eq_div]
      exact hbias
    have ht' : isUnitTest F (θ j) (Y' j) (P j) 1 1 2 (test j) :=
      unit_rescale.mpr (by simpa using ht)
    obtain ⟨b, hbu, hbi⟩ := hAmp' (f j) (test j) hfinite hfn ht' hin
    let Δ := cost amp s hs * wordBudget (T j) * bandWidth (T j)
    change isUnitTest F (θ j) (Y' j) (P j) s (1 * Real.exp (-Δ))
      (2 * Real.exp Δ) b at hbu
    rw [← hdegree] at hbu hbi
    have hout : lower C (e j) (i j + 1) ≤ center j * Real.exp (-Δ) ∧
        center j * (2 * Real.exp Δ) ≤ upper C (e j) (i j + 1) :=
      widen_output hi (hsch.2.2.1 _ him).le (amp s hs).choose_spec.1 hCC hlow hupp
    have hbt := unit_widen (hpos _).le hout.1 hout.2
      (by simpa only [one_mul] using (unit_rescale.mp hbu))
    have hsup := hsu (i j + 1) (Nat.succ_le_succ him)
    have hbw := unit_widen (hpos _).le hsup.2.1 hsup.2.2.1 hbt
    have hOut := hx (i j) hi him (k' j) (history j) hk hhist (r j) (α j) hr
      ((e j).degree (i j)) (.inr rfl) b hbw
    have hEq : pairing (θ j) (fun n => QuantSpec.previousWeight (W j) n.toNat)
        (f j) (D^[(e j).degree (i j)] b) =
        correlation (θ j) (outputWeight (e j) (i j) (k' j) (history j)) (r j) b := hOut
    exact ⟨b, hbt, hbi.trans_eq (congrArg norm ((replace_grid_weight (W j) _ _ _).trans hEq))⟩
  have h₂ : cost amp 2 le_rfl ≤ C := le_max_left _ _
  have hₛ : cost amp s₀ hs₀ ≤ C := le_max_right _ _
  filter_upwards [hFix 2 le_rfl h₂ false, hFix 2 le_rfl h₂ true,
    hFix s₀ hs₀ hₛ false, hFix s₀ hs₀ hₛ true] with j h2f h2t hsf hst
  by_cases hi : i j < m j <;> by_cases ho : 1 < i j
  · exact h2t (by simp [e, Stage.degree, sequenceStage, hi]) (by simp [ho])
  · exact h2f (by simp [e, Stage.degree, sequenceStage, hi]) (by simp [ho])
  · exact hst (by simp [e, Stage.degree, sequenceStage, hi]) (by simp [ho])
  · exact hsf (by simp [e, Stage.degree, sequenceStage, hi]) (by simp [ho])

/-- Any sequence of failures would yield an admissible sequence of selected stages. -/
private theorem uniformStages
    (amp : ChangeOfScaleSpec.oneChangeOfScaleStatement.{0})
    {b₁ B₁ b₂ B a : ℝ} (hE : SchedSpec.fixedExponents b₁ B₁ b₂ B a)
    {s₀ : ℕ} (hs₀ : 2 ≤ s₀)
    {N : NilpotentLieGroup.{0,0}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable basis F)
    {X H : ℕ → ℝ} {m : ℕ → ℕ} {t : ℕ → ℕ → ℝ}
    (hs : SchedSpec.scheduledAlong X H m t) (r α : ℕ → ArithmeticSequence) :
    let C := commonCost amp s₀ hs₀
    let e := sequenceStage b₁ B₁ b₂ B a s₀ X m t
    ∀ᶠ j in atTop, ∀ i k' history (test : Representative) (c : ℝ),
      (1 ≤ i ∧ i ≤ m j ∧ (e j).good i k' ∧
        (∀ l ∈ Finset.Ico 1 i, (e j).good l (history l)) ∧
        DilSpec.DilationHypotheses B (X j) (r j) (α j) ∧
        lower C (e j) i ≤ c ∧ c * 2 ≤ upper C (e j) i ∧
        isUnitTest F (e j).heat ((e j).scale i history) ((e j).left i k') 1 c (c * 2) test ∧
        (t j i) ^ (-1 / 100 : ℝ) / 2 ≤
          ‖correlation (e j).heat (binInputWeight (e j) i k' history) (r j) test‖) →
      ∃ b, StageOutput F C (e j) i k' history (r j) b := by
  classical
  dsimp only
  by_contra hf
  rw [not_eventually] at hf
  obtain ⟨n, hn, hbad⟩ := exists_seq_forall_of_frequently hf
  simp only [not_forall] at hbad
  choose i k' history test c had hbad' using hbad
  have hs' : SchedSpec.scheduledAlong (X ∘ n) (H ∘ n) (m ∘ n) (t ∘ n) :=
    ⟨⟨hs.1.1.comp hn, hs.1.2.1.comp hn, hn.eventually hs.1.2.2⟩,
      hs.2.1.comp hn, hn.eventually hs.2.2⟩
  have h := selectedStages amp hE hs₀ basis F hF hs' i k' history (r ∘ n) (α ∘ n) test c
    (Eventually.of_forall had)
  exact (h.and (Eventually.of_forall hbad')).exists.elim fun j hj => hj.2 hj.1

open private pairing_integrand_integrable from MathGenome.Internal.LocalUniformity.LocalUniformity2026.BinStep

private theorem correlation_add {N : NilpotentLieGroup.{0,0}} {k d : ℕ}
    {M : FilteredNilmanifold N k} {F : M.Quotient → ℂ} (basis : AdaptedIntegralBasis M d)
    (hF : AtomSpec.IsFixedObservable basis F)
    {θ Y P A₁ B₁ A₂ B₂ : ℝ} {b₁ b₂ : Representative} (hθ : 0 < θ) (hY : 0 < Y)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hb₁ : isUnitTest F θ Y P 1 A₁ B₁ b₁) (hb₂ : isUnitTest F θ Y P 1 A₂ B₂ b₂)
    (D : ℕ → ℝ) (r : ArithmeticSequence) :
    correlation θ D r (b₁ + b₂) = correlation θ D r b₁ + correlation θ D r b₂ := by
  let g (b : Representative) := pairingIntegrand θ (fun n => D n.toNat) (fun _ => zeroExtend r) b
  have hg (A B : ℝ) (b : Representative) (hA : 0 < A) (hb : isUnitTest F θ Y P 1 A B b) :
      IntegrableOn (g b) (Set.Ioi 0) QuantSpec.locationMeasure := by
    apply pairing_integrand_integrable θ _ _ hθ (mul_pos hA (show 0 < levelScale Y P 1 by simpa [levelScale] using hY))
      _ _ _ hb.1 hb.2.1
    intro y hy n hn
    exact Atoms.closedAtomHullUnitBound basis F _ hF _ (hb.2.2 y hy) ⟨n, hn⟩
  have he : g (b₁ + b₂) = g b₁ + g b₂ := by
    funext y
    simp only [g, pairingIntegrand, ShortInterval.average, Pi.add_apply, conjugate, star_add,
      mul_add, Finset.sum_add_distrib, add_div]
  simp only [correlation, pairing]
  change (∫ y in Set.Ioi 0, g (b₁ + b₂) y ∂QuantSpec.locationMeasure) = _
  rw [he]
  exact integral_add (hg _ _ _ hA₁ hb₁) (hg _ _ _ hA₂ hb₂)

private theorem scale_succ (e : Stage) (h : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    e.scale (i + 1) h = e.scale i h * e.left i (h i) := by
  unfold Stage.scale
  rw [Finset.prod_Ico_succ_top hi, mul_assoc]

private theorem inputWeight_succ (e : Stage) (h : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) (him : i < e.m) :
    inputWeight e (i + 1) h = outputWeight e i (h i) h := by
  funext n
  unfold inputWeight outputWeight Stage.past Stage.future Stage.degree SchedSpec.productWeight
  rw [ite_eq_left him, Finset.prod_Ico_succ_top hi, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.Ico_add_one_right_eq_Icc]
  rw [Finset.prod_eq_prod_Ico_succ_bot (show i + 2 < e.m + 1 + 1 by omega)]
  ring

private theorem firstWeight (e : Stage) (h : ℕ → ℕ) (hm : 0 < e.m) :
    inputWeight e 1 h = SchedSpec.productWeight e.band (Finset.range (e.m + 2)) := by
  funext n
  unfold inputWeight Stage.past Stage.future SchedSpec.productWeight
  rw [Finset.Ico_self, Finset.prod_empty, one_mul, ← Finset.Ico_add_one_right_eq_Icc]
  have hh := Finset.prod_range_mul_prod_Ico (fun i => bandWeight (e.band i) n)
    (show 3 ≤ e.m + 2 by omega)
  rw [← hh, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
  simp only [Finset.range_zero, Finset.prod_empty, one_mul]
  simp only [show e.m + 1 + 1 = e.m + 2 by omega]
  ring

private theorem finalWeight (e : Stage) (h : ℕ → ℕ) :
    outputWeight e e.m (h e.m) h = fun n => e.past e.m h n *
      primeDrawWeight (e.primes e.m (h e.m)) (harmonicLaw (e.primes e.m (h e.m))) e.s₀ n *
      bandWeight (e.band 0) n * bandWeight (e.band 1) n := by
  funext n
  unfold outputWeight Stage.degree Stage.future SchedSpec.productWeight
  rw [ite_eq_right (Nat.lt_irrefl _), Finset.Icc_eq_empty_of_lt (by omega), Finset.prod_empty, mul_one]
  ring

private theorem pos_left (e : Stage) (hX : 1 < e.X) (i k : ℕ) : 0 < e.left i k := by
  have hb : 0 < (e.ends i).1 := by
    unfold Stage.ends SchedSpec.endpoints
    have hL : 0 < Real.log e.X := Real.log_pos hX
    split
    · exact Real.rpow_pos_of_pos hL _
    split
    · exact Real.rpow_pos_of_pos hL _
    split
    · exact Real.rpow_pos_of_pos hL _
    · exact Real.exp_pos _
  unfold Stage.left binLeft
  exact mul_pos hb (pow_pos (add_pos_of_pos_of_nonneg one_pos (bandWidth_nonneg _)) _)

private theorem scale_agree (e : Stage) {h g : ℕ → ℕ} {i : ℕ}
    (hEq : ∀ j ∈ Finset.Ico 1 i, h j = g j) : e.scale i h = e.scale i g := by
  exact congrArg (e.X * ·) (Finset.prod_congr rfl fun j hj => by rw [hEq j hj])

private theorem past_agree (e : Stage) {h g : ℕ → ℕ} {i : ℕ}
    (hEq : ∀ j ∈ Finset.Ico 1 i, h j = g j) : e.past i h = e.past i g := by
  funext n
  exact Finset.prod_congr rfl fun j hj => by rw [hEq j hj]

private theorem output_agree {N : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold N k} {F : M.Quotient → ℂ} {C : ℝ}
    {e : Stage} {i k' : ℕ} {h g : ℕ → ℕ} {r : ArithmeticSequence} {b : Representative}
    (hEq : ∀ j ∈ Finset.Ico 1 i, h j = g j)
    (hb : StageOutput F C e i k' h r b) : StageOutput F C e i k' g r b := by
  unfold StageOutput outputWeight at *
  rw [← scale_agree e hEq, ← past_agree e hEq]
  exact hb

private theorem iteration_small (amp : ChangeOfScaleSpec.oneChangeOfScaleStatement.{0}) :
    iterationStatement.{0,0} := by
  classical
  intro b₁ B₁ b₂ B a hE s₀ hs₀
  let C := commonCost amp s₀ hs₀
  have hC : 0 ≤ C := ((amp 2 le_rfl).choose_spec.1).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro N k d M basis F hF X H m t hs η hη r α
  have huni := uniformStages amp hE hs₀ basis F hF hs r α
  have hsel := BinStep.select b₁ B₁ b₂ B a hE basis F hF X H m t hs
  have hsu := support_bounds hs b₁ B₁ b₂ B a s₀ hC
  have hX := hs.1.1.eventually_gt_atTop 1
  have htη : ∀ᶠ x : ℝ in atTop, 2 * x ^ (-1 / 100 : ℝ) ≤ η := by
    have hl : Tendsto (fun x : ℝ => 2 * x ^ (-1 / 100 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, neg_div] using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 100))
    exact hl.eventually (eventually_le_nhds hη)
  obtain ⟨R, hR⟩ := eventually_atTop.mp htη
  filter_upwards [huni, hsel, hsu, hX, hs.2.2, scheduleGrowth hs (max R (200 ^ 4))] with
    j huni hsel hsu hX hsch hg
  let e := sequenceStage b₁ B₁ b₂ B a s₀ X m t j
  have hmEq : e.m = m j := rfl
  have hm : 0 < e.m := hsch.1
  have hscale (i : ℕ) (h : ℕ → ℕ) : 0 < e.scale i h :=
    mul_pos (zero_lt_one.trans hX) (Finset.prod_pos fun l _ => pos_left e hX l (h l))
  have hθ : 0 < e.heat := div_pos (Real.exp_pos _) (zero_lt_one.trans hX)
  intro a₀
  dsimp only
  intro hr ha₀ hb₀
  have hstep (i : ℕ) (hi : 1 ≤ i) (him : i ≤ e.m) (h : ℕ → ℕ) (b : Representative)
      (hh : ∀ v ∈ Finset.Ico 1 i, e.good v (h v))
      (hb : isUnitTest F e.heat (e.scale i h) 1 1 (lower C e i) (upper C e i) b)
      (hBias : 2 * (e.t i) ^ (-1 / 100 : ℝ) ≤ ‖correlation e.heat (inputWeight e i h) (r j) b‖) :
      ∃ K b', e.good i K ∧ StageOutput F C e i K h (r j) b' := by
    obtain ⟨hn, hlo, hup, hrange⟩ := hsu i (by omega)
    have hlow : lower C e i ≤ upper C e i / 2 := by
      have he₁ : lower C e i ≤ 1 := by
        unfold lower
        simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hn)
      have he₂ : 3 ≤ upper C e i := by
        unfold upper
        simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hn) (by norm_num : (0 : ℝ) ≤ 3)
      linarith
    obtain ⟨hb₁, hb₂, hbadd⟩ := cut_split (hscale i h) hrange hb
    let b₁ := cut (Set.Iic (2 * lower C e i * e.scale i h)) b
    let b₂ := cut (Set.Ioi (2 * lower C e i * e.scale i h)) b
    have he := correlation_add basis hF hθ (hscale i h) (Real.exp_pos _)
      (by unfold upper; positivity) hb₁ hb₂ (inputWeight e i h) (r j)
    rw [hbadd] at he
    have hchoose : ∃ c b', lower C e i ≤ c ∧ c * 2 ≤ upper C e i ∧
        isUnitTest F e.heat (e.scale i h) 1 1 c (c * 2) b' ∧
        (e.t i) ^ (-1 / 100 : ℝ) ≤ ‖correlation e.heat (inputWeight e i h) (r j) b'‖ := by
      have hle : ‖correlation e.heat (inputWeight e i h) (r j) b‖ ≤
          ‖correlation e.heat (inputWeight e i h) (r j) b₁‖ +
          ‖correlation e.heat (inputWeight e i h) (r j) b₂‖ := by
        rw [he]; apply norm_add_le
      by_cases hbias : (e.t i) ^ (-1 / 100 : ℝ) ≤
          ‖correlation e.heat (inputWeight e i h) (r j) b₁‖
      · refine ⟨lower C e i, b₁, le_rfl, by linarith, ?_, hbias⟩
        simpa [mul_comm] using hb₁
      · refine ⟨upper C e i / 2, b₂, hlow, by rw [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)], ?_, by linarith⟩
        simpa [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hb₂
    obtain ⟨c, ba, hcl, hcu, hba, hba_bias⟩ := hchoose
    have hwide := unit_widen (positive_level (hscale i h) one_pos 1).le
      (hlo.trans hcl) (hcu.trans hup) hba
    obtain ⟨K, hK, hKbias⟩ := hsel i hi him h hh (r j) ba hr.1 hwide hba_bias
    have htest : isUnitTest F e.heat (e.scale i h) (e.left i K) 1 c (c * 2) ba := by
      simpa [isUnitTest, levelScale] using hba
    obtain ⟨b', hb'⟩ := huni i K h ba c ⟨hi, him, hK, hh, hr, hcl, hcu, htest, hKbias⟩
    exact ⟨K, b', hK, hb'⟩
  have hind (l : ℕ) (hl : l ≤ e.m) :
      ∃ (history : ℕ → ℕ) (tests : ℕ → Representative), tests 0 = a₀ ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ l → e.good i (history i) ∧
          StageOutput F C e i (history i) history (r j) (tests i) := by
    induction l with
    | zero => exact ⟨fun _ => 0, fun _ => a₀, rfl, fun _ hi hle => by omega⟩
    | succ l ih =>
      obtain ⟨h, b, hzero, hh⟩ := ih (by omega)
      have hi : 1 ≤ l + 1 := by omega
      have hh' : ∀ v ∈ Finset.Ico 1 (l + 1), e.good v (h v) := by
        intro v hv
        have hv' := Finset.mem_Ico.mp hv
        exact (hh v hv'.1 (by omega)).1
      have hb : isUnitTest F e.heat (e.scale (l + 1) h) 1 1
            (lower C e (l + 1)) (upper C e (l + 1)) (b l) ∧
          2 * (e.t (l + 1)) ^ (-1 / 100 : ℝ) ≤
            ‖correlation e.heat (inputWeight e (l + 1) h) (r j) (b l)‖ := by
        by_cases hl₀ : l = 0
        · subst l
          rw [hzero, firstWeight e h hm]
          have hh0 : R ≤ e.t 1 := (le_max_left _ _).trans ((le_max_right _ _).trans (hg.1 1 hl))
          exact ⟨by simpa [Stage.scale, lower, upper, supportAllowance] using ha₀,
            (hR _ hh0).trans hb₀⟩
        · have hl₁ : 1 ≤ l := by omega
          have hlm : l < e.m := by omega
          obtain ⟨_, ht, hBias⟩ := hh l hl₁ (le_refl _)
          have hdegree : e.degree l = 2 := ite_eq_left hlm
          rw [inputWeight_succ e h hl₁ hlm]
          refine ⟨?_, (next_bias ((le_max_right _ _).trans ((le_max_right _ _).trans
            (hg.1 l (by omega)))) (hsch.2.2.2.1 l hlm).2).trans hBias⟩
          rw [hdegree] at ht
          rw [scale_succ e h hl₁]
          simpa [isUnitTest, levelScale] using ht
      obtain ⟨K, test, hK, hout⟩ := hstep (l + 1) hi hl h (b l) hh' hb.1 hb.2
      let h' := Function.update h (l + 1) K
      let b' := Function.update b (l + 1) test
      refine ⟨h', b', (Function.update_of_ne (by omega : 0 ≠ l + 1) _ _).trans hzero, ?_⟩
      intro i hi' hil
      have hEq : ∀ v ∈ Finset.Ico 1 i, h v = h' v := by
        intro v hv
        exact (Function.update_of_ne (by have := (Finset.mem_Ico.mp hv).2; omega) _ _).symm
      by_cases hie : i = l + 1
      · subst i
        simp only [h', b', Function.update_self]
        exact ⟨hK, output_agree hEq hout⟩
      · have hh'' := hh i hi' (by omega)
        have hne : i ≠ l + 1 := hie
        simp only [h', b', Function.update_of_ne hne]
        exact ⟨hh''.1, output_agree hEq hh''.2⟩
  obtain ⟨history, tests, hzero, hall⟩ := hind e.m le_rfl
  refine ⟨history, tests, hzero, ?_, ?_⟩
  · intro i hi him
    obtain ⟨hgood, htest, hbias⟩ := hall i hi him
    have hb := hsu (i + 1) (Nat.succ_le_succ (show i ≤ m j from him))
    exact ⟨hgood, hb.2.1, hb.2.2.1, htest, hbias⟩
  · obtain ⟨_, htest, hbias⟩ := hall e.m hm le_rfl
    have hd : e.degree e.m = s₀ := ite_eq_right (Nat.lt_irrefl _)
    rw [finalWeight e history] at hbias
    refine ⟨?_, hbias⟩
    rw [hd] at htest
    have heq : levelScale (e.scale e.m history) (e.left e.m (history e.m)) s₀ =
        e.scale e.m history * e.left e.m (history e.m) ^ (s₀ - 1) := by
      cases s₀ with
      | zero => omega
      | succ n => rfl
    simpa [isUnitTest, levelScale, Stage.scale] using
      (show measurableRepresentative (tests e.m) ∧
        supportedOn e.heat (tests e.m) (QuantSpec.locationRange
          (e.scale e.m history * e.left e.m (history e.m) ^ (s₀ - 1))
          (lower C e (e.m + 1)) (upper C e (e.m + 1))) ∧ _ from
        ⟨htest.1, heq ▸ htest.2.1, htest.2.2⟩)

section GeometryTransport

open Function Set
open scoped Manifold ContDiff

universe u v u' v'

private abbrev Coordinates (N : NilpotentLieGroup.{u,v}) :=
  Fin (Module.finrank ℝ N.Model) → ℝ

private def SmallPoints (N : NilpotentLieGroup.{u,v}) := Coordinates N

private instance (N : NilpotentLieGroup.{u,v}) : NormedAddCommGroup (SmallPoints N) :=
  inferInstanceAs (NormedAddCommGroup (Coordinates N))

private instance (N : NilpotentLieGroup.{u,v}) : NormedSpace ℝ (SmallPoints N) :=
  inferInstanceAs (NormedSpace ℝ (Coordinates N))

private instance (N : NilpotentLieGroup.{u,v}) : FiniteDimensional ℝ (SmallPoints N) :=
  inferInstanceAs (FiniteDimensional ℝ (Coordinates N))

private def modelEquiv (N : NilpotentLieGroup.{u,v}) : SmallPoints N ≃L[ℝ] N.Model :=
  (Module.finBasis ℝ N.Model).equivFunL.symm

private def coordinateDiffeomorph (N : NilpotentLieGroup.{u,v}) :
    SmallPoints N ≃ₘ^∞⟮𝓘(ℝ, SmallPoints N), 𝓘(ℝ, N.Model)⟯ N.G := by
  obtain ⟨hl, hr, he, hg⟩ := Bch.diffeomorphism N
  let e : N.Model ≃ₘ^∞⟮𝓘(ℝ, N.Model), 𝓘(ℝ, N.Model)⟯ N.G :=
    { toEquiv := ⟨N.exp, N.log, hl, hr⟩
      contMDiff_toFun := he
      contMDiff_invFun := hg }
  exact (modelEquiv N).toDiffeomorph.trans e

private instance (N : NilpotentLieGroup.{u,v}) : Group (SmallPoints N) :=
  (coordinateDiffeomorph N).toEquiv.group

/-- Express the group law in finite real exponential coordinates. -/
private def smallGroup (N : NilpotentLieGroup.{u,v}) : NilpotentLieGroup.{0,0} := by
  let f := coordinateDiffeomorph N
  let e : SmallPoints N ≃* N.G := f.toEquiv.mulEquiv
  letI : ContMDiffMul (𝓘(ℝ, SmallPoints N)) ∞ (SmallPoints N) :=
    ⟨f.symm.contMDiff.comp ((f.contMDiff.comp contMDiff_fst).mul
      (f.contMDiff.comp contMDiff_snd))⟩
  letI : LieGroup (𝓘(ℝ, SmallPoints N)) ∞ (SmallPoints N) :=
    { contMDiff_inv := f.symm.contMDiff.comp f.contMDiff.inv }
  exact
    { Model := SmallPoints N
      G := SmallPoints N
      simplyConnected := f.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
      nilpotent := Group.nilpotent_of_mulEquiv e.symm }

private def smallDiffeomorph (N : NilpotentLieGroup.{u,v}) :
    (smallGroup N).G ≃ₘ^∞⟮𝓘(ℝ, (smallGroup N).Model), 𝓘(ℝ, N.Model)⟯ N.G :=
  coordinateDiffeomorph N

private def smallMulEquiv (N : NilpotentLieGroup.{u,v}) :
    (smallGroup N).G ≃* N.G := (coordinateDiffeomorph N).toEquiv.mulEquiv

private structure GroupTransport (S : NilpotentLieGroup.{u',v'}) (N : NilpotentLieGroup.{u,v}) where
  diffeo : S.G ≃ₘ^∞⟮𝓘(ℝ, S.Model), 𝓘(ℝ, N.Model)⟯ N.G
  mulEquiv : S.G ≃* N.G
  eq_apply : ∀ x, diffeo x = mulEquiv x

private def smallTransport (N : NilpotentLieGroup.{u,v}) : GroupTransport (smallGroup N) N :=
  ⟨smallDiffeomorph N, smallMulEquiv N, fun _ => rfl⟩

namespace GroupTransport

variable {S : NilpotentLieGroup.{u',v'}} {N : NilpotentLieGroup.{u,v}}
variable (e : GroupTransport S N)
local notation "𝑰" => 𝓘(ℝ, S.Model)
local notation "𝑱" => 𝓘(ℝ, N.Model)

private theorem symm_apply (x : N.G) : e.diffeo.symm x = e.mulEquiv.symm x := by
  apply e.mulEquiv.injective
  rw [← e.eq_apply, Diffeomorph.apply_symm_apply, MulEquiv.apply_symm_apply]

private def symm : GroupTransport N S := ⟨e.diffeo.symm, e.mulEquiv.symm, e.symm_apply⟩

private theorem map_one : e.diffeo 1 = 1 := (e.eq_apply 1).trans e.mulEquiv.map_one

private theorem map_mul (x y : S.G) : e.diffeo (x * y) = e.diffeo x * e.diffeo y := by
  simp only [e.eq_apply]
  exact e.mulEquiv.map_mul x y

private theorem mdiff (x : S.G) : MDifferentiableAt 𝑰 𝑱 e.diffeo x :=
  e.diffeo.contMDiff.contMDiffAt.mdifferentiableAt (by simp)

private theorem deriv_inverse_apply (x : S.G) (X : S.Model) :
    mfderiv 𝑱 𝑰 e.diffeo.symm (e.diffeo x) (mfderiv 𝑰 𝑱 e.diffeo x X) = X := by
  have h := mfderiv_comp (I' := 𝑱) x (e.symm.mdiff (e.diffeo x)) (e.mdiff x)
  have he : (⇑e.diffeo.symm ∘ ⇑e.diffeo) = id := by ext y; simp
  change mfderiv 𝑰 𝑰 (⇑e.diffeo.symm ∘ ⇑e.diffeo) x = _ at h
  rw [he, mfderiv_id] at h
  exact DFunLike.congr_fun h.symm X

private theorem deriv_apply_inverse_apply (x : S.G) (X : N.Model) :
    mfderiv 𝑰 𝑱 e.diffeo x (mfderiv 𝑱 𝑰 e.diffeo.symm (e.diffeo x) X) = X := by
  have h := e.symm.deriv_inverse_apply (e.diffeo x) X
  change mfderiv 𝑰 𝑱 e.diffeo (e.diffeo.symm (e.diffeo x))
    (mfderiv 𝑱 𝑰 e.diffeo.symm (e.diffeo x) X) = X at h
  rwa [Diffeomorph.symm_apply_apply] at h

private def tangentEquiv (x : S.G) : TangentSpace 𝑰 x ≃L[ℝ] TangentSpace 𝑱 (e.diffeo x) :=
  { toLinearEquiv :=
      { toLinearMap := (mfderiv 𝑰 𝑱 e.diffeo x).toLinearMap
        invFun := mfderiv 𝑱 𝑰 e.diffeo.symm (e.diffeo x)
        left_inv := e.deriv_inverse_apply x
        right_inv := e.deriv_apply_inverse_apply x }
    continuous_toFun := (mfderiv 𝑰 𝑱 e.diffeo x).continuous
    continuous_invFun := (mfderiv 𝑱 𝑰 e.diffeo.symm (e.diffeo x)).continuous }

/-- Left invariant fields are carried to the corresponding left invariant fields. -/
private theorem invariant (X : S.Algebra) (x : S.G) :
    mfderiv 𝑰 𝑱 e.diffeo x (mulInvariantVectorField X x) =
      mulInvariantVectorField (I := 𝑱) (e.tangentEquiv 1 X) (e.diffeo x) := by
  have he : (⇑e.diffeo ∘ (x * ·)) = ((e.diffeo x * ·) ∘ ⇑e.diffeo) := by
    funext y
    exact e.map_mul x y
  have hx : MDifferentiableAt 𝑰 𝑰 (x * ·) (1 : S.G) :=
    contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hy : MDifferentiableAt 𝑱 𝑱 (e.diffeo x * ·) (e.diffeo 1) :=
    contMDiff_mul_left.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h := congrArg (fun f : S.G → N.G => (show S.Model →L[ℝ] N.Model from mfderiv 𝑰 𝑱 f (1 : S.G))) he
  rw [mfderiv_comp (I' := 𝑰) _ (e.mdiff _) hx,
    mfderiv_comp (I' := 𝑱) _ hy (e.mdiff _), mul_one, e.map_one] at h
  exact DFunLike.congr_fun h X

private theorem inverse_deriv (x : S.G) :
    (mfderiv 𝑰 𝑱 e.diffeo x).inverse = mfderiv 𝑱 𝑰 e.diffeo.symm (e.diffeo x) := by
  apply ContinuousLinearMap.inverse_eq
  · ext1 Z
    exact e.deriv_apply_inverse_apply x Z
  · ext1 Z
    exact e.deriv_inverse_apply x Z

private theorem pullback_invariant (X : S.Algebra) :
    VectorField.mpullback 𝑰 𝑱 e.diffeo (mulInvariantVectorField (e.tangentEquiv 1 X)) =
      mulInvariantVectorField X := by
  funext x
  rw [VectorField.mpullback_apply, e.inverse_deriv, ← e.invariant]
  exact e.deriv_inverse_apply x _

set_option backward.isDefEq.respectTransparency false in
private def algebraEquiv : S.Algebra ≃ₗ⁅ℝ⁆ N.Algebra :=
  { (e.tangentEquiv 1).toLinearEquiv with
    map_lie' := by
      intro X Y
      let A : S.Algebra ≃L[ℝ] N.Algebra := e.tangentEquiv 1
      apply A.symm.injective
      change A.symm (A ⁅X, Y⁆) = A.symm ⁅A X, A Y⁆
      rw [A.symm_apply_apply]
      have h := VectorField.mpullback_mlieBracket (x₀ := (1 : S.G))
        ((contMDiff_mulInvariantVectorField (I := 𝑱) (A X)).contMDiffAt.mdifferentiableAt (by simp))
        ((contMDiff_mulInvariantVectorField (I := 𝑱) (A Y)).contMDiffAt.mdifferentiableAt (by simp))
        e.diffeo.contMDiff.contMDiffAt (by simp : minSmoothness ℝ 2 ≤ ∞)
      have hX : VectorField.mpullback 𝑰 𝑱 e.diffeo (mulInvariantVectorField (A X)) =
          mulInvariantVectorField X := e.pullback_invariant X
      have hY : VectorField.mpullback 𝑰 𝑱 e.diffeo (mulInvariantVectorField (A Y)) =
          mulInvariantVectorField Y := e.pullback_invariant Y
      rw [hX, hY, VectorField.mpullback_apply, e.inverse_deriv] at h
      change _ = ⁅X, Y⁆ at h
      let V := VectorField.mlieBracket 𝑱 (mulInvariantVectorField (A X)) (mulInvariantVectorField (A Y))
      have hv : (show N.Model from V (e.diffeo 1)) = (⁅A X, A Y⁆ : N.Algebra) :=
        congrArg (fun x => (show N.Model from V x)) e.map_one
      exact h.symm.trans (congrArg (fun Z : N.Model => (show S.Model from A.symm Z)) hv) }

private theorem exp (X : S.Algebra) : e.diffeo (S.exp X) = N.exp (e.algebraEquiv X) := by
  let A := e.algebraEquiv
  let g : N.Algebra → N.G := fun Y => e.diffeo (S.exp (A.symm Y))
  have hg : N.IsExponential g := by
    refine ⟨by simp [g, (ExpDerivative.exponential S).1.1, e.map_one], ?_⟩
    intro Y
    have hs := (ExpDerivative.exponential S).1.2 (A.symm Y)
    have hform : (fun t : ℝ => g (t • Y)) =
        (⇑e.diffeo ∘ fun t : ℝ => S.exp (t • A.symm Y)) := by
      funext t
      simp [g]
    rw [hform]
    refine ⟨(e.diffeo.contMDiff.of_le (by simp)).comp hs.1, fun t => ?_⟩
    rw [mfderiv_comp (I' := 𝑰) _ (e.mdiff _) (hs.1.contMDiffAt.mdifferentiableAt (by norm_num))]
    change mfderiv 𝑰 𝑱 e.diffeo (S.exp (t • A.symm Y))
      (mfderiv 𝓘(ℝ, ℝ) 𝑰 (fun s : ℝ => S.exp (s • A.symm Y)) t
        ((NormedSpace.fromTangentSpace t).symm 1)) = _
    rw [hs.2, e.invariant]
    change mulInvariantVectorField (I := 𝑱) (A (A.symm Y)) _ = _
    rw [A.apply_symm_apply]
    exact (congrArg (fun Z : S.Algebra =>
      (show N.Model from mulInvariantVectorField Y (e.diffeo (S.exp Z))))
      (A.symm.map_smul t Y)).symm
  have h := congrFun ((ExpDerivative.exponential N).2 g hg) (A X)
  change e.diffeo (S.exp (A.symm (A X))) = N.exp (A X) at h
  rwa [A.symm_apply_apply] at h


private def quotientHomeo {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃* B) (f : A ≃ₜ B) (h : ∀ x, f x = e x)
    (Γ : Subgroup B) : A ⧸ Γ.comap e.toMonoidHom ≃ₜ B ⧸ Γ := by
  have he : ∀ x, f.symm x = e.symm x := by
    intro x
    apply e.injective
    rw [← h, Homeomorph.apply_symm_apply, MulEquiv.apply_symm_apply]
  let q : A ⧸ Γ.comap e.toMonoidHom ≃ B ⧸ Γ :=
    Quotient.congr e.toEquiv (fun a b => by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
      change e (a⁻¹ * b) ∈ Γ ↔ (e a)⁻¹ * e b ∈ Γ
      rw [e.map_mul, map_inv])
  refine ⟨q, ?_, ?_⟩
  · apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    change Continuous (fun x => (QuotientGroup.mk (e x) : B ⧸ Γ))
    exact QuotientGroup.continuous_mk.comp (show Continuous (fun x => e x) by simpa only [← h] using f.continuous)
  · apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    change Continuous (fun x => (QuotientGroup.mk (e.symm x) : A ⧸ Γ.comap e.toMonoidHom))
    exact QuotientGroup.continuous_mk.comp (show Continuous (fun x => e.symm x) by simpa only [← he] using f.symm.continuous)

private def subgroupMulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (H : Subgroup B) : H.comap e.toMonoidHom ≃* H where
  toFun x := ⟨e x, x.property⟩
  invFun x := ⟨e.symm x, by simp⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv x := Subtype.ext (e.apply_symm_apply x)
  map_mul' x y := Subtype.ext (e.map_mul x y)

private def subgroupHomeo {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃* B) (f : A ≃ₜ B) (h : ∀ x, f x = e x)
    (H : Subgroup B) : H.comap e.toMonoidHom ≃ₜ H := by
  have he : ∀ x, f.symm x = e.symm x := by
    intro x
    apply e.injective
    rw [← h, Homeomorph.apply_symm_apply, MulEquiv.apply_symm_apply]
  refine ⟨(subgroupMulEquiv e H).toEquiv, ?_, ?_⟩
  · apply Continuous.subtype_mk
    simp only [← h]
    exact f.continuous.comp continuous_subtype_val
  · apply Continuous.subtype_mk
    simp only [← he]
    exact f.symm.continuous.comp continuous_subtype_val

private theorem comap_lattice {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃* B) (f : A ≃ₜ B) (h : ∀ x, f x = e x)
    (Γ : Subgroup B) (hΓ : IsLattice Γ) : IsLattice (Γ.comap e.toMonoidHom) := by
  have := hΓ.1
  have := hΓ.2
  exact ⟨(subgroupHomeo e f h Γ).isEmbedding.discreteTopology,
    (quotientHomeo e f h Γ).symm.compactSpace⟩

private def pullNilmanifold (M : FilteredNilmanifold N k) : FilteredNilmanifold S k where
  lattice := M.lattice.comap e.mulEquiv.toMonoidHom
  isLattice := comap_lattice e.mulEquiv e.diffeo.toHomeomorph e.eq_apply _ M.isLattice
  layer i := (M.layer i).comap e.mulEquiv.toMonoidHom
  layer_zero := by simp [M.layer_zero]
  layer_one := by simp [M.layer_one]
  decreasing _ _ h := Subgroup.comap_mono (M.decreasing h)
  trivial i hi := by
    rw [M.trivial i hi]
    exact e.mulEquiv.toMonoidHom.ker_eq_bot e.mulEquiv.injective
  commutator_le i j := by
    rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator,
      Subgroup.map_comap_eq_self_of_surjective e.mulEquiv.surjective,
      Subgroup.map_comap_eq_self_of_surjective e.mulEquiv.surjective]
    exact M.commutator_le i j
  closed i := by
    change IsClosed (e.mulEquiv ⁻¹' (M.layer i : Set N.G))
    have he : (⇑e.mulEquiv : S.G → N.G) = e.diffeo := funext fun x => (e.eq_apply x).symm
    rw [he]
    exact (M.closed i).preimage e.diffeo.continuous
  connected i := by
    change IsConnected (e.mulEquiv ⁻¹' (M.layer i : Set N.G))
    have he : (⇑e.mulEquiv : S.G → N.G) = e.diffeo := funext fun x => (e.eq_apply x).symm
    rw [he]
    change IsConnected (e.diffeo.toEquiv ⁻¹' (M.layer i : Set N.G))
    rw [← e.diffeo.toEquiv.image_symm_eq_preimage]
    exact (M.connected i).image e.diffeo.symm e.diffeo.symm.continuous.continuousOn
  rational i := by
    let f := subgroupMulEquiv e.mulEquiv (M.layer i)
    let g := subgroupHomeo e.mulEquiv e.diffeo.toHomeomorph e.eq_apply (M.layer i)
    exact comap_lattice f g (fun _ => rfl) _ (M.rational i)


private theorem ordered_eq {d : ℕ} (Y : Fin d → S.Algebra) (t : Fin d → ℝ) :
    e.mulEquiv (orderedExponential Y t) =
      orderedExponential (fun j => e.algebraEquiv (Y j)) t := by
  simp only [orderedExponential, map_list_prod, List.map_ofFn]
  apply congrArg (fun f : Fin d → N.G => (List.ofFn f).prod)
  funext j
  simp only [Function.comp_apply]
  rw [← e.eq_apply, e.exp, map_smul]

private theorem lieLayer_iff (M : FilteredNilmanifold N k) (i : ℕ) (x : S.Algebra) :
    x ∈ (e.pullNilmanifold M).lieLayer i ↔ e.algebraEquiv x ∈ M.lieLayer i := by
  change e.mulEquiv (S.exp x) ∈ M.layer i ↔ N.exp (e.algebraEquiv x) ∈ M.layer i
  rw [← e.eq_apply, e.exp]

private theorem tail_iff {d : ℕ} (Y : Fin d → S.Algebra) (i : ℕ) (x : S.Algebra) :
    x ∈ basisTail Y i ↔ e.algebraEquiv x ∈ basisTail (fun j => e.algebraEquiv (Y j)) i := by
  have he : Submodule.map e.algebraEquiv.toLinearMap (basisTail Y i) =
      basisTail (fun j => e.algebraEquiv (Y j)) i := by
    unfold basisTail
    rw [Submodule.map_span, Set.image_image]
    rfl
  rw [← he]
  change _ ↔ ∃ y ∈ basisTail Y i, e.algebraEquiv y = e.algebraEquiv x
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, heq⟩ => e.algebraEquiv.injective heq ▸ hy⟩

private def pullBasis {M : FilteredNilmanifold N k} {d : ℕ} (B : AdaptedIntegralBasis M d) :
    AdaptedIntegralBasis (e.pullNilmanifold M) d := by
  let A := e.algebraEquiv
  let Y := B.basis.map A.symm.toLinearEquiv
  have hY (j : Fin d) : e.algebraEquiv (Y j) = B.basis j := by change A (Y j) = _; simp [Y]
  have htail (i : ℕ) (x : S.Algebra) : x ∈ basisTail (fun j => Y j) i ↔
      A x ∈ basisTail (fun j => B.basis j) i := by
    simpa only [hY] using e.tail_iff (fun j => Y j) i x
  have hord (x : Fin d → ℝ) : e.mulEquiv (orderedExponential (fun j => Y j) x) =
      orderedExponential (fun j => B.basis j) x := by
    simpa only [hY] using e.ordered_eq (fun j => Y j) x
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · intro i X Z hZ
    apply (htail i _).mpr
    rw [A.map_lie]
    exact B.ideal_tail i (A X) (A Z) ((htail i _).mp hZ)
  · intro i
    obtain ⟨j, hj, he⟩ := B.adapted_tail i
    refine ⟨j, hj, Set.ext fun x => ?_⟩
    rw [e.lieLayer_iff, he]
    exact (htail _ _).symm
  · have hf : orderedExponential (fun j => Y j) =
        e.mulEquiv.symm ∘ orderedExponential (fun j => B.basis j) := by
      funext x
      simp only [comp_apply, ← hord, MulEquiv.symm_apply_apply]
    rw [hf]
    exact e.mulEquiv.symm.bijective.comp B.bijective
  · ext x
    change (∃ z : Fin d → ℤ, orderedExponential (fun j => Y j) (fun j => (z j : ℝ)) = x) ↔
      e.mulEquiv x ∈ (M.lattice : Set N.G)
    rw [← B.integral]
    constructor <;> rintro ⟨z, hz⟩ <;> refine ⟨z, ?_⟩
    · exact (hord (fun j => (z j : ℝ))).symm.trans (congrArg e.mulEquiv hz)
    · exact e.mulEquiv.injective ((hord _).trans hz)

private def quotientModel (M : FilteredNilmanifold N k) :
    (e.pullNilmanifold M).Quotient ≃ₜ M.Quotient :=
  quotientHomeo e.mulEquiv e.diffeo.toHomeomorph e.eq_apply M.lattice

private theorem quotientModel_mk (M : FilteredNilmanifold N k) (x : S.G) :
    e.quotientModel M (QuotientGroup.mk x) = QuotientGroup.mk (e.mulEquiv x) := rfl

private theorem orderedChart_eq {M : FilteredNilmanifold N k} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (x : S.G) :
    (e.pullBasis B).orderedChart x = B.orderedChart (e.mulEquiv x) := by
  apply (B.orderedChart).symm.injective
  rw [Equiv.symm_apply_apply]
  have h := e.ordered_eq (fun j => (e.pullBasis B).basis j) ((e.pullBasis B).orderedChart x)
  change e.mulEquiv ((e.pullBasis B).orderedChart.symm ((e.pullBasis B).orderedChart x)) =
    orderedExponential (fun j => e.algebraEquiv ((e.pullBasis B).basis j))
      ((e.pullBasis B).orderedChart x) at h
  rw [Equiv.symm_apply_apply] at h
  have hh (j : Fin d) : e.algebraEquiv ((e.pullBasis B).basis j) = B.basis j := by
    change e.algebraEquiv ((B.basis.map e.algebraEquiv.symm.toLinearEquiv) j) = _
    simp
  change orderedExponential (fun j => B.basis j) ((e.pullBasis B).orderedChart x) = _
  simpa only [hh] using h.symm

private theorem stepCost_eq {M : FilteredNilmanifold N k} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (x y : S.G) :
    (e.pullBasis B).stepCost x y = B.stepCost (e.mulEquiv x) (e.mulEquiv y) := by
  simp only [AdaptedIntegralBasis.stepCost, e.orderedChart_eq, e.mulEquiv.map_mul, map_inv]

private theorem chainCost_eq {M : FilteredNilmanifold N k} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (x : S.G) (xs : List S.G) (y : S.G) :
    (e.pullBasis B).chainCost x xs y =
      B.chainCost (e.mulEquiv x) (xs.map e.mulEquiv) (e.mulEquiv y) := by
  induction xs generalizing x with
  | nil => exact e.stepCost_eq B x y
  | cons z xs ih => simp only [AdaptedIntegralBasis.chainCost, List.map_cons, e.stepCost_eq, ih]

private theorem chainDistance_eq {M : FilteredNilmanifold N k} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (x y : S.G) :
    (e.pullBasis B).chainDistance x y = B.chainDistance (e.mulEquiv x) (e.mulEquiv y) := by
  unfold AdaptedIntegralBasis.chainDistance
  simp only [e.chainCost_eq]
  exact e.mulEquiv.surjective.list_map.iInf_comp
    (fun ys : List N.G => B.chainCost (e.mulEquiv x) ys (e.mulEquiv y))

private theorem quotientDistance_eq {M : FilteredNilmanifold N k} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (a b : (e.pullNilmanifold M).Quotient) :
    (e.pullBasis B).quotientDistance a b =
      B.quotientDistance (e.quotientModel M a) (e.quotientModel M b) := by
  unfold AdaptedIntegralBasis.quotientDistance
  congr 1
  ext z
  constructor
  · rintro ⟨x, y, hx, hy, hz⟩
    exact ⟨e.mulEquiv x, e.mulEquiv y, e.quotientModel_mk M x ▸ congrArg (e.quotientModel M) hx,
      e.quotientModel_mk M y ▸ congrArg (e.quotientModel M) hy, hz.trans (e.chainDistance_eq B x y)⟩
  · rintro ⟨x, y, hx, hy, hz⟩
    obtain ⟨x', rfl⟩ := e.mulEquiv.surjective x
    obtain ⟨y', rfl⟩ := e.mulEquiv.surjective y
    refine ⟨x', y', (e.quotientModel M).injective ?_, (e.quotientModel M).injective ?_,
      hz.trans (e.chainDistance_eq B x' y').symm⟩
    · exact (e.quotientModel_mk M x').trans hx
    · exact (e.quotientModel_mk M y').trans hy

private theorem fixedObservable {M : FilteredNilmanifold N k} {d : ℕ}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (hF : AtomSpec.IsFixedObservable B F) :
    AtomSpec.IsFixedObservable (e.pullBasis B) (F ∘ e.quotientModel M) := by
  obtain ⟨C, hC, hLip⟩ := hF.2.1
  refine ⟨hF.1, ⟨C, hC, fun x y => ?_⟩, fun x => hF.2.2 _⟩
  rw [e.quotientDistance_eq]
  exact hLip _ _

private def polynomialEquiv (M : FilteredNilmanifold N k) :
    (e.pullNilmanifold M).AdaptedPolynomial ≃ M.AdaptedPolynomial where
  toFun p := ⟨fun i => e.algebraEquiv (p.coefficient i),
    fun i => (e.lieLayer_iff M _ _).mp (p.mem_layer i)⟩
  invFun p := ⟨fun i => e.algebraEquiv.symm (p.coefficient i), fun i =>
    (e.lieLayer_iff M _ _).mpr (by simpa using p.mem_layer i)⟩
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

private theorem nilsequence_eq {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ)
    (p : (e.pullNilmanifold M).AdaptedPolynomial) :
    AtomSpec.nilsequence (F ∘ e.quotientModel M) p =
      AtomSpec.nilsequence F (e.polynomialEquiv M p) := by
  funext n
  simp only [AtomSpec.nilsequence, Function.comp_apply, e.quotientModel_mk,
    FilteredLieGroup.AdaptedPolynomial.eval]
  rw [← e.eq_apply, e.exp, map_sum]
  simp only [map_smul, polynomialEquiv, Equiv.coe_fn_mk]

private theorem atomSet_eq {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ)
    (I : ShortInterval) :
    AtomSpec.atomSet (F ∘ e.quotientModel M) I = AtomSpec.atomSet F I := by
  ext a
  simp only [AtomSpec.atomSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  apply or_congr_right
  constructor <;> rintro ⟨c, p, hc, he⟩
  · exact ⟨c, e.polynomialEquiv M p, hc, by rwa [e.nilsequence_eq] at he⟩
  · obtain ⟨p', rfl⟩ := (e.polynomialEquiv M).surjective p
    exact ⟨c, p', hc, by rwa [e.nilsequence_eq]⟩

/-- Transport preserves the entire atom hull in the same sample space. -/
private theorem hull_eq {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ)
    (I : ShortInterval) :
    AtomSpec.closedAtomHull (F ∘ e.quotientModel M) I = AtomSpec.closedAtomHull F I := by
  simp only [AtomSpec.closedAtomHull, AtomSpec.atomConvexHull, e.atomSet_eq]

end GroupTransport


end GeometryTransport

/-- Iteration with the original geometry in arbitrary universes. The small
coordinate group is used only to apply the frozen amplification premise. -/
theorem iteration_conditional.{u,v} (amp : ChangeOfScaleSpec.oneChangeOfScaleStatement.{0}) :
    iterationStatement.{u,v} := by
  intro b₁ B₁ b₂ B a hE s₀ hs₀
  obtain ⟨C, hC, hIter⟩ := iteration_small amp b₁ B₁ b₂ B a hE s₀ hs₀
  refine ⟨C, hC, ?_⟩
  intro N k d M basis F hF
  let e := smallTransport N
  have ht (θ Y P : ℝ) (l : ℕ) (A B : ℝ) (b : Representative) :
      isUnitTest (F ∘ e.quotientModel M) θ Y P l A B b ↔
        isUnitTest F θ Y P l A B b := by
    simp only [isUnitTest, e.hull_eq]
  simpa only [ht] using
    hIter (e.pullBasis basis) (F ∘ e.quotientModel M) (e.fixedObservable basis F hF)

end
end LocalUniformity.Iter

universe v8_closure_1acad9fdc919ee6d_u0 v8_closure_1acad9fdc919ee6d_u1
theorem _root_.«LocalUniformity».«Iter».«iteration» : _root_.«LocalUniformity».«IterSpec».«iterationStatement».{v8_closure_1acad9fdc919ee6d_u0, v8_closure_1acad9fdc919ee6d_u1} :=
  @_root_.«LocalUniformity».«Iter».«iteration_conditional».{v8_closure_1acad9fdc919ee6d_u0, v8_closure_1acad9fdc919ee6d_u1} (@_root_.«LocalUniformity».«ChangeOfScale».«oneChangeOfScale».{0})
theorem _root_.«LocalUniformity».«Iter».«supportSum» : _root_.«LocalUniformity».«IterSpec».«supportSumStatement» :=
  @_root_.«LocalUniformity».«Iter».«supportSum_conditional»
