import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ops
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Down

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.AtomExchange
open Filter MeasureTheory
open scoped BigOperators Topology

namespace LocalUniformity.Ops

open OpsSpec DownSpec AtomExchangeSpec QuantSpec PairingSpec WeightMomSpec

noncomputable section

def upRows_conditional : upRowsType := @OpsSpec.upRows
def up_conditional : upType := @OpsSpec.up
def evaluate_conditional : evaluateType := @OpsSpec.evaluate
def cost_conditional : costType := @OpsSpec.cost
def applyTermwise_conditional : applyTermwiseType := @OpsSpec.applyTermwise
def applyWord_conditional : applyWordType := @OpsSpec.applyWord

theorem exchangeAtLevel_conditional.{w} (exchange : exchangeStatement.{w}) :
    exchangeAtLevelStatement.{w} := by
  intro ι l t h P X Y R band old ν μ useOld A B s j G k d M basis F
    hF hlocal hold hA hAB hs hj hjs hY hscale
  obtain ⟨ht, hpos, hgrowth⟩ := hlocal.1
  obtain ⟨C, hC, hadm⟩ := hlocal.2
  have hd : ∀ᶠ i in l, 0 < h i ∧ 0 < Y i ∧ 1 ≤ P i ∧ 1 < X i ∧
      P i ≤ Real.log (X i) ^ (1 / 5 : ℝ) := by
    filter_upwards [hpos, hY, hadm] with i hi hy hz
    exact ⟨zero_lt_one.trans hi.1, hy, hi.2.le, hz.1, hz.2.1⟩
  let Z i := levelScale (Y i) (P i) (j + 1)
  let V i := comparisonLength (h i) (P i) (Z i)
  obtain ⟨hregime, _⟩ :=
    Down.fullWindowRegime l h Y P X A B s j hA hAB hs hj hjs hd hscale
  obtain ⟨e, U, hsel, herr⟩ :=
    exchange l t h P X R Z band old ν μ useOld A B (s + 1) V basis F
      hF hlocal hold hregime
  have hs' : ∀ᶠ i in l, IsExchangeSelection F (locationRange (Z i) A B)
      (window (h i / Y i)) (band i) (ν i) (previousGridWeight (oldLaw useOld old μ i))
      (e i j) (U i j) := by
    filter_upwards [hsel, hd] with i hi hd'
    have hI : (fun z => (⟨z, V i j z⟩ : ShortInterval)) = window (h i / Y i) := by
      funext z
      have hcoef : h i * P i ^ j / (Y i * P i ^ j) = h i / Y i := by
        field_simp [hd'.2.1.ne', (zero_lt_one.trans_le hd'.2.2.1).ne']
      change (⟨z, (h i * P i ^ j / (Y i * P i ^ j)) * z⟩ : ShortInterval) =
        ⟨z, (h i / Y i) * z⟩
      rw [hcoef]
    rw [← hI]
    exact hi j hj hjs
  refine ⟨fun i => e i j, fun i => U i j, hs', ?_⟩
  intro q hq
  obtain ⟨K, hK, hbound⟩ := herr q hq
  refine ⟨K, hK, ?_⟩
  filter_upwards [hs', hbound] with i hi hbi
  rw [abs_of_nonneg (integral_nonneg (fun z => hi.1 z))]
  exact hbi j hj hjs

theorem exchangeAtLevels_conditional.{w} (exchange : exchangeStatement.{w}) :
    exchangeAtLevelsStatement.{w} := by
  classical
  intro ι l t h P X Y R band old ν μ useOld A B s G k d M basis F
    hF hlocal hold hA hAB hs hY hscale
  let L := Finset.Icc 1 (s + 1)
  have select (j : L) := by
    have hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ s + 1 := Finset.mem_Icc.mp j.property
    exact exchangeAtLevel_conditional exchange l t h P X Y R band old ν μ useOld
      A B s j basis F hF hlocal hold hA hAB hs hj.1 hj.2 hY hscale
  choose e U hsel herr using select
  refine ⟨fun i j => if hj : j ∈ L then e ⟨j, hj⟩ i else 0,
    fun i j => if hj : j ∈ L then U ⟨j, hj⟩ i else 0, ?_, ?_⟩
  · filter_upwards [eventually_all.mpr hsel] with i hi j hj hjs
    have hjL : j ∈ L := Finset.mem_Icc.mpr ⟨hj, hjs⟩
    simpa [hjL] using hi ⟨j, hjL⟩
  · intro q hq
    choose C hC hbound using fun j => herr j q hq
    let K := 1 + ∑ j : L, C j
    have hK : 0 < K := by
      have hsum : 0 ≤ ∑ j : L, C j := Finset.sum_nonneg (fun j _ => (hC j).le)
      exact add_pos_of_pos_of_nonneg zero_lt_one hsum
    refine ⟨K, hK, ?_⟩
    filter_upwards [eventually_all.mpr hbound] with i hi j hj hjs
    have hjL : j ∈ L := Finset.mem_Icc.mpr ⟨hj, hjs⟩
    let j' : L := ⟨j, hjL⟩
    have hCK : C j' ≤ K := by
      have hsum : C j' ≤ ∑ r : L, C r :=
        Finset.single_le_sum (fun r _ => (hC r).le) (Finset.mem_univ j')
      exact hsum.trans (le_add_of_nonneg_left zero_le_one)
    simp only [dite_eq_left hjL]
    exact (le_of_abs_le (hi j')).trans (mul_le_mul_of_nonneg_right hCK (Real.exp_pos _).le)

private theorem scale_pos {Y P : ℝ} (hY : 0 < Y) (hP : 0 < P) (j : ℕ) :
    0 < levelScale Y P j := by
  cases j with
  | zero => exact div_pos hY hP
  | succ j => exact mul_pos hY (pow_pos hP _)

private theorem width_pos (t : ℝ) : 0 < bandWidth t := Real.exp_pos _

private theorem mem_rows {G : NilpotentLieGroup.{0,0}} {k : ℕ} {M : FilteredNilmanifold G k}
    (F : M.Quotient → ℂ) {t θ Y P A B : ℝ} {j : ℕ}
    {primes : Finset ℕ} {ν : ℕ → ℝ} {α : ℕ → ℂ} {a : Representative}
    (hb : bandLaw t P primes ν) (hα : ∀ p ∈ primes, ‖α p‖ ≤ 1)
    (ha : isUnitTest F θ Y P j A B a) {z : ℝ} (hz : 0 < z) :
    IsAtomArray F (window θ z) primes (upRows α a z) := by
  intro p hp
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (hb.1.2 p hp).1.pos
  rw [← Down.windowDivide]
  let I := window θ (z / (p : ℝ))
  let L : IntervalSample I →ₗ[ℝ] IntervalSample I :=
    { toFun := fun x n => α p * x n
      map_add' := by intro x y; ext n; simp [mul_add]
      map_smul' := by intro r x; ext n; simp [Complex.real_smul, mul_left_comm] }
  have hcont : Continuous L := continuous_pi (fun n => continuous_const.mul (continuous_apply n))
  have hconv : Convex ℝ (L ⁻¹' AtomSpec.closedAtomHull F I) :=
    ((convex_convexHull ℝ _).closure).linear_preimage L
  have hclosed : IsClosed (L ⁻¹' AtomSpec.closedAtomHull F I) :=
    isClosed_closure.preimage hcont
  have hatoms : AtomSpec.atomSet F I ⊆ L ⁻¹' AtomSpec.closedAtomHull F I :=
    fun x hx => subset_closure (subset_convexHull ℝ _ (Atoms.rotateAtom F I x _ (hα p hp) hx))
  exact (closure_minimal (convexHull_min hatoms hconv) hclosed) (ha.2.2 _ (div_pos hz hp0))

theorem unitUp_conditional : unitUpStatement := by
  classical
  intro G k M F t θ Y P A B j E primes ν α W e U a hY hP hA hj hb hα hE hEpos hsel ha
  have hrows : ∀ z : E, IsAtomArray F (window θ z) primes (upRows α a z) :=
    fun z => mem_rows F hb hα ha (hEpos z.property)
  have hm : Measurable (fun z : E => upRows α a z) := by
    apply Measurable.of_eval
    intro p
    apply Measurable.of_eval
    intro n
    exact measurable_const.mul ((ha.1 n).comp
      (measurable_subtype_coe.div_const (p : ℝ)))
  have hU := hsel.2.2.2.2 _ hm hrows
  refine ⟨?_, ?_, ?_⟩
  · intro n
    apply measurable_of_restrict_of_restrict_compl hE
    · convert (measurable_pi_apply n).comp hU using 1
      funext z
      simp [Set.domRestrict, OpsSpec.up, z.property]
    · convert (measurable_const (a := (0 : ℂ)) : Measurable (fun _ : ↑Eᶜ => (0 : ℂ))) using 1
      funext z
      have hz : (z : ℝ) ∉ E := z.property
      simp [Set.domRestrict, OpsSpec.up, hz]
  · intro z hz n _
    by_cases hzE : z ∈ E
    · have hz0 := hEpos hzE
      have hz0' : 0 < z := hz0
      have hzero : IsZeroArray (window θ z) primes (upRows α a z) := by
        intro p hp
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast (hb.1.2 p hp).1.pos
        have hpL := (hb.1.2 p hp).2.1
        have hpR := hb.2 p hp
        have hy0 : 0 < z / (p : ℝ) := div_pos hz0' hp0
        have hnot : z / (p : ℝ) ∉ locationRange (levelScale Y P j) A B := by
          intro hy
          apply hz
          rw [Down.scaleLevel Y P j hP.ne']
          have hZ := scale_pos hY hP j
          change A * (P * levelScale Y P j) ≤ z ∧
            z ≤ (B * (1 + bandWidth t)) * (P * levelScale Y P j)
          have hB : 0 ≤ B := by
            have hh : 0 < B * levelScale Y P j := hy0.trans_le hy.2
            exact (pos_of_mul_pos_left hh hZ.le).le
          have hleft := (le_div_iff₀ hp0).mp hy.1
          have hright := (div_le_iff₀ hp0).mp hy.2
          constructor
          · calc
              _ = (A * levelScale Y P j) * P := by ring
              _ ≤ (A * levelScale Y P j) * (p : ℝ) :=
                mul_le_mul_of_nonneg_left hpL (by positivity)
              _ ≤ z := hleft
          · calc
              z ≤ (B * levelScale Y P j) * (p : ℝ) := hright
              _ ≤ (B * levelScale Y P j) * ((1 + bandWidth t) * P) :=
                mul_le_mul_of_nonneg_left hpR (by positivity)
              _ = _ := by ring
        rw [← Down.windowDivide]
        funext q
        change α p * a (z / (p : ℝ)) q = 0
        rw [ha.2.1 _ hnot _ q.property, mul_zero]
      simp [OpsSpec.up, hzE, (hsel.2.2.2.1 z hzE _ (hrows ⟨z, hzE⟩)).2.1 hzero]
    · simp [OpsSpec.up, hzE]
  · intro z hz
    by_cases hzE : z ∈ E
    · simpa [OpsSpec.up, hzE] using (hsel.2.2.2.1 z hzE _ (hrows ⟨z, hzE⟩)).1
    · have hzero : (0 : IntervalSample (window θ z)) ∈ AtomSpec.closedAtomHull F _ :=
        subset_closure (subset_convexHull ℝ _ (Atoms.zeroAtom F (window θ z)))
      simp only [OpsSpec.up, ite_eq_right hzE]
      exact hzero

theorem costTermwise_conditional : costTermwiseStatement := by
  intro T a
  simp [cost, applyTermwise, List.map_map, Function.comp_def]

theorem evaluateSupport_conditional : evaluateSupportStatement := by
  intro θ S a
  induction a with
  | nil =>
    intro _
    exact ⟨fun _ => measurable_const, fun _ _ _ _ => rfl⟩
  | cons x xs ih =>
    intro h
    have hx := h x (by simp)
    have htail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    constructor
    · intro n
      exact (measurable_const.mul (hx.1 n)).add (htail.1 n)
    · intro y hy n hn
      change x.1 * x.2 y n + evaluate xs y n = 0
      rw [hx.2 y hy n hn, htail.2 y hy n hn, mul_zero, add_zero]

private theorem unit_mono {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold G k} {F : M.Quotient → ℂ}
    {θ Y P : ℝ} {j : ℕ} {A B A' B' : ℝ} {a : Representative}
    (hY : 0 < Y) (hP : 0 < P) (hA : A' ≤ A) (hB : B ≤ B')
    (ha : isUnitTest F θ Y P j A B a) : isUnitTest F θ Y P j A' B' a := by
  refine ⟨ha.1, ?_, ha.2.2⟩
  intro y hy n hn
  exact ha.2.1 y (fun hy' => hy ⟨
    (mul_le_mul_of_nonneg_right hA (scale_pos hY hP j).le).trans hy'.1,
    hy'.2.trans (mul_le_mul_of_nonneg_right hB (scale_pos hY hP j).le)⟩) n hn

/-- The same hull calculation in unitDown also applies at level zero:
shift both level labels up by one and set the base scale to Y/P. -/
private theorem unit_down_all {G : NilpotentLieGroup.{0,0}} {k : ℕ}
    {M : FilteredNilmanifold G k} (F : M.Quotient → ℂ)
    {t θ Y P A B : ℝ} {j : ℕ} {primes : Finset ℕ} {ν : ℕ → ℝ}
    {α : ℕ → ℂ} {a : Representative}
    (hY : 0 < Y) (hP : 0 < P) (hA : 0 < A)
    (hb : bandLaw t P primes ν) (hα : ∀ p ∈ primes, ‖α p‖ ≤ 1)
    (ha : isUnitTest F θ Y P (j + 1) A B a) :
    isUnitTest F θ Y P j (A / (1 + bandWidth t)) B (down primes ν α a) := by
  have hshift (i : ℕ) : levelScale (Y / P) P (i + 1) = levelScale Y P i := by
    cases i with
    | zero => simp [levelScale]
    | succ i =>
      change (Y / P) * P ^ (i + 1) = Y * P ^ i
      rw [pow_succ]
      field_simp
  have ha' : isUnitTest F θ (Y / P) P (j + 1 + 1) A B a := by
    simpa only [isUnitTest, hshift] using ha
  have h := Down.unitDown F t θ (Y / P) P A B (j + 1) primes ν α a
    (div_pos hY hP) hP hA (by omega) hb hα ha'
  simpa only [isUnitTest, hshift] using h

theorem word_conditional : wordStatement := by
  intro G k M F t θ Y P A B J j k' w E primes ν α W e U a hY hP hA hAB hb hα hsel hw ha
  change cost (applyTermwise _ a) = cost a ∧ _
  refine ⟨costTermwise_conditional _ _, ?_⟩
  have hr : 0 < 1 + bandWidth t := by linarith [width_pos t]
  have hle : 1 ≤ 1 + bandWidth t := by linarith [width_pos t]
  have run {j k' : ℕ} {w : List Bool} (hw : FollowsLevels J j w k')
      {A B : ℝ} {x : Representative} (hA : 0 < A) (hB : 0 ≤ B)
      (hx : isUnitTest F θ Y P j A B x) :
      isUnitTest F θ Y P k' (A / (1 + bandWidth t) ^ w.length)
        (B * (1 + bandWidth t) ^ w.length)
        (applyWord (down primes ν α) (fun i => up (E i) (U i) α) j w x) := by
    induction hw generalizing A B x with
    | nil j => simpa [applyWord] using hx
    | @up j k' w hj hjJ _ ih =>
      obtain ⟨hm, hp, hu⟩ := hsel j hj hjJ
      have hs := unitUp_conditional F t θ Y P A B j (E j) primes ν α W (e j) (U j) x
        hY hP hA hj hb hα hm hp hu hx
      have hs' := unit_mono hY hP (div_le_self hA.le hle) le_rfl hs
      have h := ih (div_pos hA hr) (mul_nonneg hB hr.le) hs'
      simpa [applyWord, pow_succ, div_div, mul_assoc, mul_comm (1 + bandWidth t)] using h
    | @down j k' w hjJ _ ih =>
      have hs := unit_down_all F hY hP hA hb hα hx
      have hs' := unit_mono hY hP le_rfl (le_mul_of_one_le_right hB hle) hs
      have h := ih (div_pos hA hr) (mul_nonneg hB hr.le) hs'
      simpa [applyWord, pow_succ, div_div, mul_assoc, mul_comm (1 + bandWidth t)] using h
  intro term ht
  obtain ⟨⟨c, x⟩, hxa, rfl⟩ := List.mem_map.mp ht
  have hx := run hw hA (hA.le.trans hAB) (ha (c, x) hxa)
  exact ⟨hx.1, hx.2.1, fun _ => hx⟩

theorem logarithmicRange_conditional : logarithmicRangeStatement := by
  intro t Y P A B y j m hY hP hA hy
  have hr : 0 < 1 + bandWidth t := by linarith [width_pos t]
  have hpow := pow_pos hr m
  have hZ := scale_pos hY hP j
  have hl := (le_div_iff₀ hZ).mpr hy.1
  have hu := (div_le_iff₀ hZ).mpr hy.2
  have hmin := div_pos hA hpow
  have hB : 0 < B := pos_of_mul_pos_left (hmin.trans_le (hl.trans hu)) hpow.le
  constructor
  · simpa [Real.log_div hA.ne' hpow.ne', Real.log_pow] using Real.log_le_log hmin hl
  · simpa [Real.log_mul hB.ne' hpow.ne', Real.log_pow] using Real.log_le_log (hmin.trans_le hl) hu

private theorem wordBudget_le_rpow (t : ℝ) (ht : 0 < t) :
    (wordBudget t : ℝ) ≤ t ^ (1 / 8 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg ht.le _)

theorem supportGrowth_conditional.{w} : supportGrowthStatement.{w} := by
  intro ι l t m C ht hC hm
  have hl (x : ℝ) : 0 ≤ Real.log (1 + bandWidth x) :=
    Real.log_nonneg (by linarith [width_pos x])
  have hbound : ∀ᶠ i in l, (m i : ℝ) * Real.log (1 + bandWidth (t i)) ≤
      C * wordBudget (t i) * bandWidth (t i) := by
    filter_upwards [hm] with i hi
    have hr : 0 < 1 + bandWidth (t i) := by linarith [width_pos (t i)]
    have hlog : Real.log (1 + bandWidth (t i)) ≤ bandWidth (t i) := by
      linarith [Real.log_le_sub_one_of_pos hr]
    exact mul_le_mul hi hlog (hl _) (by positivity)
  refine ⟨hbound, ?_⟩
  have hlimit : Tendsto (fun i => C * t i ^ (-(7 / 8 : ℝ))) l (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 8)).comp ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
  · exact Eventually.of_forall (fun i => mul_nonneg (Nat.cast_nonneg _) (hl _))
  · filter_upwards [hbound, ht.eventually_ge_atTop (Real.exp 1)] with i hi ht'
    have ht0 : 0 < t i := (Real.exp_pos _).trans_le ht'
    have hlog : 1 ≤ Real.log (t i) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ht'
    have hu : bandWidth (t i) ≤ (t i)⁻¹ := by
      rw [bandWidth, ← Real.exp_log ht0, ← Real.exp_neg, Real.log_exp]
      exact Real.exp_le_exp.mpr (neg_le_neg (le_self_pow₀ hlog (by decide)))
    calc
      _ ≤ C * wordBudget (t i) * bandWidth (t i) := hi
      _ ≤ C * (t i ^ (1 / 8 : ℝ)) * (t i)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (wordBudget_le_rpow _ ht0) hC)
          hu (width_pos _).le (by positivity)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ht0]
        norm_num

theorem sumErrors_conditional.{w} : sumErrorsStatement.{w} := by
  intro ι l t δ C N c err ht hC hδ hsum A hA
  let B : ℝ := max A 2 + 1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right A (2 : ℝ)]
  obtain ⟨K, hK, hbound⟩ := hδ B hB
  refine ⟨K, hK, ?_⟩
  filter_upwards [hsum, hbound, ht.eventually_ge_atTop (max C 2)] with i hi hδi ht'
  have hC' : C ≤ t i := (le_max_left C (2 : ℝ)).trans ht'
  have htwo : 2 ≤ t i := (le_max_right C (2 : ℝ)).trans ht'
  have hone : 1 ≤ t i := by linarith
  have hpos : 0 < t i := by linarith
  have hbudget : (wordBudget (t i) : ℝ) ≤ t i := by
    refine (wordBudget_le_rpow _ hpos).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le hone (by norm_num : (1 / 8 : ℝ) ≤ 1)
  have hCbudget : C * wordBudget (t i) ≤ t i ^ (2 : ℝ) := by
    rw [Real.rpow_two, pow_two]
    exact mul_le_mul hC' hbudget (Nat.cast_nonneg _) hpos.le
  have hpow : t i ^ A + t i ^ (2 : ℝ) ≤ t i ^ B := calc
    _ ≤ t i ^ max A 2 + t i ^ max A 2 := add_le_add
      (Real.rpow_le_rpow_of_exponent_le hone (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hone (le_max_right _ _))
    _ = t i ^ max A 2 * 2 := by ring
    _ ≤ t i ^ max A 2 * t i := mul_le_mul_of_nonneg_left htwo (by positivity)
    _ = _ := by
      change _ = t i ^ (max A 2 + 1)
      rw [Real.rpow_add hpos, Real.rpow_one]
  have hexp : Real.exp (C * wordBudget (t i)) * Real.exp (-(t i ^ B)) ≤
      Real.exp (-(t i ^ A)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  rw [abs_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ ∑ r ∈ Finset.range (N i), ‖c i r * err i r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range (N i), ‖c i r‖ * |δ i| := by
      apply Finset.sum_le_sum
      intro r hr
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hi.2 r (Finset.mem_range.mp hr)) (norm_nonneg _)
    _ = (∑ r ∈ Finset.range (N i), ‖c i r‖) * |δ i| := (Finset.sum_mul ..).symm
    _ ≤ Real.exp (C * wordBudget (t i)) * (K * Real.exp (-(t i ^ B))) :=
      mul_le_mul hi.1 hδi (abs_nonneg _) (Real.exp_pos _).le
    _ = K * (Real.exp (C * wordBudget (t i)) * Real.exp (-(t i ^ B))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp hK.le

end
end LocalUniformity.Ops

universe v8_closure_ea8ab98383ba8887_u0
noncomputable def _root_.«LocalUniformity».«Ops».«applyTermwise» : _root_.«LocalUniformity».«OpsSpec».«applyTermwiseType» :=
  @_root_.«LocalUniformity».«Ops».«applyTermwise_conditional»
noncomputable def _root_.«LocalUniformity».«Ops».«applyWord» : _root_.«LocalUniformity».«OpsSpec».«applyWordType» :=
  @_root_.«LocalUniformity».«Ops».«applyWord_conditional»
noncomputable def _root_.«LocalUniformity».«Ops».«cost» : _root_.«LocalUniformity».«OpsSpec».«costType» :=
  @_root_.«LocalUniformity».«Ops».«cost_conditional»
theorem _root_.«LocalUniformity».«Ops».«costTermwise» : _root_.«LocalUniformity».«OpsSpec».«costTermwiseStatement» :=
  @_root_.«LocalUniformity».«Ops».«costTermwise_conditional»
noncomputable def _root_.«LocalUniformity».«Ops».«evaluate» : _root_.«LocalUniformity».«OpsSpec».«evaluateType» :=
  @_root_.«LocalUniformity».«Ops».«evaluate_conditional»
theorem _root_.«LocalUniformity».«Ops».«evaluateSupport» : _root_.«LocalUniformity».«OpsSpec».«evaluateSupportStatement» :=
  @_root_.«LocalUniformity».«Ops».«evaluateSupport_conditional»
theorem _root_.«LocalUniformity».«Ops».«exchangeAtLevel» : _root_.«LocalUniformity».«OpsSpec».«exchangeAtLevelStatement».{v8_closure_ea8ab98383ba8887_u0} :=
  @_root_.«LocalUniformity».«Ops».«exchangeAtLevel_conditional».{v8_closure_ea8ab98383ba8887_u0} (@_root_.«LocalUniformity».«AtomExchange».«exchange».{v8_closure_ea8ab98383ba8887_u0})
theorem _root_.«LocalUniformity».«Ops».«exchangeAtLevels» : _root_.«LocalUniformity».«OpsSpec».«exchangeAtLevelsStatement».{v8_closure_ea8ab98383ba8887_u0} :=
  @_root_.«LocalUniformity».«Ops».«exchangeAtLevels_conditional».{v8_closure_ea8ab98383ba8887_u0} (@_root_.«LocalUniformity».«AtomExchange».«exchange».{v8_closure_ea8ab98383ba8887_u0})
theorem _root_.«LocalUniformity».«Ops».«logarithmicRange» : _root_.«LocalUniformity».«OpsSpec».«logarithmicRangeStatement» :=
  @_root_.«LocalUniformity».«Ops».«logarithmicRange_conditional»
theorem _root_.«LocalUniformity».«Ops».«sumErrors» : _root_.«LocalUniformity».«OpsSpec».«sumErrorsStatement».{v8_closure_ea8ab98383ba8887_u0} :=
  @_root_.«LocalUniformity».«Ops».«sumErrors_conditional».{v8_closure_ea8ab98383ba8887_u0}
theorem _root_.«LocalUniformity».«Ops».«supportGrowth» : _root_.«LocalUniformity».«OpsSpec».«supportGrowthStatement».{v8_closure_ea8ab98383ba8887_u0} :=
  @_root_.«LocalUniformity».«Ops».«supportGrowth_conditional».{v8_closure_ea8ab98383ba8887_u0}
theorem _root_.«LocalUniformity».«Ops».«unitUp» : _root_.«LocalUniformity».«OpsSpec».«unitUpStatement» :=
  @_root_.«LocalUniformity».«Ops».«unitUp_conditional»
noncomputable def _root_.«LocalUniformity».«Ops».«up» : _root_.«LocalUniformity».«OpsSpec».«upType» :=
  @_root_.«LocalUniformity».«Ops».«up_conditional»
noncomputable def _root_.«LocalUniformity».«Ops».«upRows» : _root_.«LocalUniformity».«OpsSpec».«upRowsType» :=
  @_root_.«LocalUniformity».«Ops».«upRows_conditional»
theorem _root_.«LocalUniformity».«Ops».«word» : _root_.«LocalUniformity».«OpsSpec».«wordStatement» :=
  @_root_.«LocalUniformity».«Ops».«word_conditional»
