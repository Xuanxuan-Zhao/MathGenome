import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Budget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeEstimates
open Filter Asymptotics LocalUniformity.SpScaleSpec
open scoped Topology Asymptotics

namespace LocalUniformity.Budget

universe u

private theorem logScale {ι : Type u} {l : Filter ι} {X Y h : ι → ℝ}
    (hX : Tendsto X l atTop) (hY : IsLogarithmicScale l X Y)
    (hh : HasFixedLogPowerSize l X h) :
    Tendsto (fun i => N (Y i) (h i)) l atTop ∧
    (fun i => S (Y i) (h i)) ~[l] (fun i => L (X i)) := by
  obtain ⟨CY, hCY, hY⟩ := hY
  obtain ⟨Ch, hCh, hh⟩ := hh
  have hL : Tendsto (fun i => L (X i)) l atTop := Real.tendsto_log_atTop.comp hX
  have hx := hX.eventually_gt_atTop 0
  have hl := hL.eventually_ge_atTop 1
  have hpos : ∀ᶠ i in l, 0 < N (Y i) (h i) := by
    filter_upwards [hx, hl, hY, hh] with i hxi hli hyi hhi
    have hy : 0 < Y i / X i :=
      (Real.rpow_pos_of_pos (by linarith : 0 < L (X i)) _).trans_le hyi.1
    have hp : 0 < h i :=
      (Real.rpow_pos_of_pos (by linarith : 0 < L (X i)) _).trans_le hhi.1
    have hypos : 0 < Y i := by simpa using (lt_div_iff₀ hxi).mp hy
    exact div_pos hypos hp
  have hdiff : (fun i => S (Y i) (h i) - L (X i)) =O[l]
      (fun i => Real.log (L (X i))) := by
    refine IsBigO.of_bound (CY + Ch) ?_
    filter_upwards [hx, hl, hY, hh] with i hxi hli hyi hhi
    have hli' : 0 < L (X i) := by linarith
    have hy : 0 < Y i / X i := (Real.rpow_pos_of_pos hli' _).trans_le hyi.1
    have hp : 0 < h i := (Real.rpow_pos_of_pos hli' _).trans_le hhi.1
    have hylo := Real.log_le_log (Real.rpow_pos_of_pos hli' _) hyi.1
    have hyhi := Real.log_le_log hy hyi.2
    have hhlo := Real.log_le_log (Real.rpow_pos_of_pos hli' _) hhi.1
    have hhhi := Real.log_le_log hp hhi.2
    rw [Real.log_rpow hli'] at hylo hyhi hhlo hhhi
    have hypos : 0 < Y i := by simpa using (lt_div_iff₀ hxi).mp hy
    rw [Real.log_div hypos.ne' hxi.ne'] at hylo hyhi
    have hlog := Real.log_nonneg hli
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg hlog]
    change |Real.log (Y i / h i) - Real.log (X i)| ≤ _
    rw [Real.log_div hypos.ne' hp.ne', abs_le]
    constructor <;> linarith only [hylo, hyhi, hhlo, hhhi]
  have he : (fun i => S (Y i) (h i)) ~[l] (fun i => L (X i)) :=
    hdiff.trans_isLittleO (Real.isLittleO_log_id_atTop.comp_tendsto hL)
  have hs := he.symm.tendsto_atTop hL
  have heq : (fun i => Real.exp (S (Y i) (h i))) =ᶠ[l] (fun i => N (Y i) (h i)) :=
    hpos.mono fun i hi => Real.exp_log hi
  exact ⟨(Real.tendsto_exp_atTop.comp hs).congr' heq, he⟩

private theorem compareScales {ι : Type u} {l : Filter ι} {X Y h : ι → ℝ}
    (hX : Tendsto X l atTop)
    (he : (fun i => S (Y i) (h i)) ~[l] (fun i => L (X i))) :
    ∀ᶠ i in l, 2 ≤ S (Y i) (h i) ∧ 1 ≤ L (X i) ∧
      L (X i) ≤ 2 * S (Y i) (h i) ∧ S (Y i) (h i) ≤ 2 * L (X i) := by
  have hL : Tendsto (fun i => L (X i)) l atTop := Real.tendsto_log_atTop.comp hX
  have hS := he.symm.tendsto_atTop hL
  filter_upwards [hL.eventually_ge_atTop 1, hS.eventually_ge_atTop 2,
    he.isLittleO.bound (show 0 < (1 / 2 : ℝ) by norm_num)] with i hLi hSi hdiff
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ L (X i) by linarith),
    abs_le] at hdiff
  exact ⟨hSi, hLi, by linarith [hdiff.1], by linarith [hdiff.2]⟩

private theorem tStarPow {ι : Type u} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) (A c : ℝ) (hc : 0 < c) :
    ∀ᶠ i in l, tStar (X i) ^ A ≤ c * Real.log (L (X i)) := by
  have hL : Tendsto (fun i => L (X i)) l atTop := Real.tendsto_log_atTop.comp hX
  have hlog := Real.tendsto_log_atTop.comp hL
  have hpow := (isLittleO_log_rpow_rpow_atTop A (show 0 < (1 : ℝ) by norm_num)).comp_tendsto hlog
  filter_upwards [hpow.bound hc, hlog.eventually_ge_atTop 0] with i hi hp
  simp only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_one] at hi
  rw [abs_of_nonneg (show 0 ≤ Real.log (L (X i)) from hp)] at hi
  exact (le_abs_self _).trans hi

theorem logarithmicBudget_conditional : BudgetSpec.logarithmicBudgetStatement.{u} := by
  intro ι l X Y h hX hY hh
  obtain ⟨hN, he⟩ := logScale hX hY hh
  have hcmp := compareScales hX he
  have hlog : ∀ᶠ i in l, Real.log (L (X i)) ≤ 2 * Real.log (S (Y i) (h i)) := by
    filter_upwards [hcmp] with i ⟨hs, hl, hle, _⟩
    have ha := Real.log_le_log (show 0 < L (X i) by linarith) hle
    rw [Real.log_mul (by norm_num) (by linarith : S (Y i) (h i) ≠ 0)] at ha
    have hb := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hs
    linarith
  refine ⟨hN, he, ?_, ?_⟩
  · rintro v ⟨A, _, hv⟩ ε hε
    filter_upwards [hv, hlog, hcmp, tStarPow hX A (ε / 2) (by positivity)] with i hv hl hs ht
    refine hv.trans ?_
    rw [spectralEnvelope, Real.rpow_def_of_pos (show 0 < S (Y i) (h i) by linarith [hs.1])]
    exact Real.exp_le_exp.mpr (ht.trans (by nlinarith))
  · intro c hc A _
    refine IsBigO.of_bound' ?_
    filter_upwards [hlog, hcmp, tStarPow hX A (c / 2) (by positivity)] with i hl hs ht
    have hpos : 0 < S (Y i) (h i) := by linarith [hs.1]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_def_of_pos hpos]
    exact Real.exp_le_exp.mpr (by nlinarith)


private theorem rpowLittleO {ι : Type u} {l : Filter ι} {s : ι → ℝ}
    (hs : Tendsto s l atTop) {a b : ℝ} (hab : a < b) :
    (fun i => s i ^ a) =o[l] (fun i => s i ^ b) := by
  apply IsLittleO.of_tendsto_div_atTop
  apply ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp hs).congr'
  filter_upwards [hs.eventually_gt_atTop 0] with i hi
  exact Real.rpow_sub hi b a

private theorem bandCardBounds (t : ℝ) (left right : Bool) :
    let closed := (primesUpTo (2 * t)).filter (fun p : ℕ => t ≤ (p : ℝ))
    let band := GramSpec.primeBand t left right
    band.card ≤ closed.card ∧ closed.card ≤ band.card + 2 := by
  classical
  dsimp
  let closed := (primesUpTo (2 * t)).filter (fun p : ℕ => t ≤ (p : ℝ))
  let ends : Finset ℕ := {⌊t⌋₊, ⌊2 * t⌋₊}
  let band := GramSpec.primeBand t left right
  have hUpper (p : ℕ) (hp : p ∈ primesUpTo (2 * t)) : (p : ℝ) ≤ 2 * t := by
    have hm := (Finset.mem_filter.mp hp).1
    have hn := (Finset.mem_Icc.mp hm).2
    have ht : 0 ≤ 2 * t := by
      by_contra! ht
      rw [Nat.floor_of_nonpos ht.le] at hm
      simp at hm
    exact (Nat.cast_le.mpr hn).trans (Nat.floor_le ht)
  have hsub : band ⊆ closed := by
    intro p hp
    change p ∈ GramSpec.primeBand t left right at hp
    simp only [GramSpec.primeBand, Finset.mem_filter] at hp
    refine Finset.mem_filter.mpr ⟨hp.1, ?_⟩
    have hleft := hp.2.1
    cases left
    · exact (show t < (p : ℝ) from hleft).le
    · exact hleft
  have hcover : closed ⊆ band ∪ ends := by
    intro p hp
    obtain ⟨hp, hl⟩ := Finset.mem_filter.mp hp
    have hu := hUpper p hp
    by_cases hleft : t = (p : ℝ)
    · apply Finset.mem_union_right
      simp [ends, hleft]
    by_cases hright : 2 * t = (p : ℝ)
    · apply Finset.mem_union_right
      simp [ends, hright]
    have hl' := lt_of_le_of_ne hl hleft
    have hu' := lt_of_le_of_ne hu (Ne.symm hright)
    apply Finset.mem_union_left
    change p ∈ GramSpec.primeBand t left right
    simp only [GramSpec.primeBand, Finset.mem_filter]
    refine ⟨hp, ?_⟩
    cases left <;> cases right <;> simp [hl, hu, hl', hu']
  have hEnds : ends.card ≤ 2 := by
    calc
      _ ≤ ({⌊2 * t⌋₊} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  change band.card ≤ closed.card ∧ closed.card ≤ band.card + 2
  exact ⟨Finset.card_le_card hsub,
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (by omega))⟩

private theorem logPowerBound {ι : Type u} {l : Filter ι} {T : ι → ℝ}
    (hT : Tendsto T l atTop) :
    ∀ᶠ i in l, T i ^ (1 - 1 / 22 : ℝ) ≤ T i / Real.log (T i) := by
  have ho := ((isLittleO_log_rpow_atTop (show 0 < (1 / 22 : ℝ) by norm_num)).comp_tendsto hT).bound (show 0 < (1 : ℝ) by norm_num)
  filter_upwards [ho, hT.eventually_ge_atTop 2] with i hi hti
  have ht : 0 < T i := by linarith
  have hl : 0 < Real.log (T i) := Real.log_pos (by linarith)
  simp only [Function.comp_apply, Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), one_mul] at hi
  rw [Real.rpow_sub ht, Real.rpow_one]
  exact div_le_div_of_nonneg_left ht.le hl hi

private theorem bandAsymptotic (hp : PrimeEstimatesSpec.dyadicPrimesStatement) :
    ∃ c C t₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ t₀ ∧ ∀ t ≥ t₀, ∀ left right : Bool,
      c * (t / Real.log t) ≤ ((GramSpec.primeBand t left right).card : ℝ) ∧
      ((GramSpec.primeBand t left right).card : ℝ) ≤ C * (t / Real.log t) := by
  obtain ⟨c, C, P₀, hc, hC, hP₀, hp⟩ := hp
  have hlim : Tendsto (fun t : ℝ => t / Real.log t) atTop atTop :=
    tendsto_atTop_mono' _ (logPowerBound tendsto_id)
      (tendsto_rpow_atTop (by norm_num : 0 < (1 - 1 / 22 : ℝ)))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop (4 / c))
  refine ⟨c / 2, C, max t₀ P₀, by positivity, hC, hP₀.trans (le_max_right _ _), ?_⟩
  intro t ht left right
  obtain ⟨hlo, hhi⟩ := hp t ((le_max_right _ _).trans ht)
  obtain ⟨hu, hl⟩ := bandCardBounds t left right
  have hu' : ((GramSpec.primeBand t left right).card : ℝ) ≤
      (((primesUpTo (2 * t)).filter (fun p : ℕ => t ≤ (p : ℝ))).card : ℝ) := by
    exact_mod_cast hu
  have hl' : (((primesUpTo (2 * t)).filter (fun p : ℕ => t ≤ (p : ℝ))).card : ℝ) ≤
      ((GramSpec.primeBand t left right).card : ℝ) + 2 := by
    exact_mod_cast hl
  have hlarge := (div_le_iff₀ hc).mp (ht₀ t ((le_max_left _ _).trans ht))
  exact ⟨by linarith only [hlo, hl', hlarge], hu'.trans hhi⟩


private theorem logSqBound {ι : Type u} {l : Filter ι} {T : ι → ℝ}
    (hT : Tendsto T l atTop) :
    ∀ᶠ i in l, Real.log (2 * T i) ^ (2 : ℕ) ≤ T i ^ (1 / 4 : ℝ) := by
  have ho := ((isLittleO_log_rpow_rpow_atTop 2
    (show 0 < (1 / 4 : ℝ) by norm_num)).comp_tendsto hT).bound
    (show 0 < (1 / 4 : ℝ) by norm_num)
  filter_upwards [ho, hT.eventually_ge_atTop 2] with i hi ht
  have ht' : 0 < T i := by linarith
  have he := Real.log_le_log (show 0 < (2 : ℝ) by norm_num) ht
  have hlog : Real.log (2 * T i) ≤ 2 * Real.log (T i) := by
    rw [Real.log_mul (by norm_num) ht'.ne']
    linarith
  norm_num [Function.comp_apply, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (Real.log (T i))),
    Real.norm_of_nonneg (Real.rpow_nonneg ht'.le (1 / 4 : ℝ))] at hi
  calc
    Real.log (2 * T i) ^ (2 : ℕ) ≤ (2 * Real.log (T i)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog _
    _ ≤ T i ^ (1 / 4 : ℝ) := by nlinarith only [hi]

private theorem gramRequirementOfScale {ι : Type u} {l : Filter ι} {s T : ι → ℝ}
    (D : ℕ) (Δ b : ℝ) (hρ : 0 < WidthSpec.rho0 Δ) (hb : IsGraphExponent D Δ b)
    (hs : Tendsto s l atTop) (hT : Tendsto T l atTop)
    (hscale : ∀ᶠ i in l, s i ^ b ≤ T i) :
    GramRequirement l D Δ s T := by
  let ρ := WidthSpec.rho0 Δ
  let a : ℝ := 2 * (A1 D : ℝ)
  have hb₀ : 0 < b := lt_trans (by norm_num) ((le_max_left _ _).trans_lt hb)
  have hprod : a + 3 < b * ρ := (div_lt_iff₀ hρ).mp ((le_max_right _ _).trans_lt hb)
  have hρ' : ρ ≤ 1 / 16 := min_le_right _ _
  have hbquarter : a < b / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hρ' hb₀.le
    linarith only [hprod, hmul, hb₀]
  have hfirst : (fun i => s i * T i ^ (-ρ)) =O[l] (fun i => s i ^ (1 + b * (-ρ))) := by
    refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [hs.eventually_gt_atTop 0, hT.eventually_gt_atTop 0, hscale] with i hsi hti hi
    rw [Real.norm_of_nonneg (mul_nonneg hsi.le (Real.rpow_nonneg hti.le _)),
      Real.rpow_add hsi, Real.rpow_one, Real.rpow_mul hsi.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hsi _) hi (neg_nonpos.mpr hρ.le)) hsi.le
  have hsecond : (fun i => T i ^ (-(1 / 2 : ℝ)) * Real.log (2 * T i) ^ (2 : ℕ))
      =O[l] (fun i => s i ^ (b * (-(1 / 4 : ℝ)))) := by
    refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [hs.eventually_gt_atTop 0, hT.eventually_gt_atTop 0, hscale,
      logSqBound hT] with i hsi hti hi hlog
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hti.le _) (sq_nonneg _)),
      Real.rpow_mul hsi.le]
    calc
      _ ≤ T i ^ (-(1 / 2 : ℝ)) * T i ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hti.le _)
      _ = T i ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hti]; norm_num
      _ ≤ (s i ^ b) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hsi _) hi (by norm_num)
  have h₁ : 1 + b * (-ρ) < -a := by linarith only [hprod]
  have h₂ : b * (-(1 / 4 : ℝ)) < -a := by linarith only [hbquarter]
  exact (hfirst.trans_isLittleO (rpowLittleO hs h₁)).add
    (hsecond.trans_isLittleO (rpowLittleO hs h₂))

theorem terminalBudget_conditional (hp : PrimeEstimatesSpec.dyadicPrimesStatement) :
    BudgetSpec.terminalBudgetStatement.{u} := by
  intro D k Δ hstruct _
  have hρ : 0 < WidthSpec.rho0 Δ :=
    lt_min (div_pos hstruct.2.2 (by norm_num)) (by norm_num)
  let b := max 1100 ((2 * (A1 D : ℝ) + 3) / WidthSpec.rho0 Δ) + 1
  have hb : IsGraphExponent D Δ b := lt_add_one _
  have hb' : (1100 : ℝ) < b := (le_max_left _ _).trans_lt hb
  have hbpos : 0 < b := by linarith
  obtain ⟨c, C, t₀, hc, hC, _, hband⟩ := bandAsymptotic hp
  refine ⟨b, c, C, hb, by unfold A1; omega, hc, hC, ?_⟩
  intro ι l X Y h T bStar B cₕ hX hY hh hbStar hB hcₕ hwindow
  obtain ⟨_, he⟩ := logScale hX hY hh
  have hL : Tendsto (fun i => L (X i)) l atTop := Real.tendsto_log_atTop.comp hX
  have hS := he.symm.tendsto_atTop hL
  let s := fun i => S (Y i) (h i)
  have hcmp := compareScales hX he
  have hLsq := (tendsto_rpow_atTop (show 0 < (2 : ℝ) by norm_num)).comp hL
  have hscale : ∀ᶠ i in l, s i ^ b ≤ T i ∧ T i ^ (10 : ℕ) ≤ h i := by
    filter_upwards [hcmp, hwindow, hLsq.eventually_ge_atTop (2 * (2 : ℝ) ^ b),
      hLsq.eventually_ge_atTop (1 / cₕ)] with i ⟨hs, hl, _, hsle⟩ ⟨htlo, hthi, hhlo⟩ hlsq hlh
    have hlpos : 0 < L (X i) := by linarith
    have hTpos : 0 < T i := (div_pos (Real.rpow_pos_of_pos hlpos _) (by norm_num)).trans_le htlo
    have h₁ : s i ^ b ≤ T i := calc
      _ ≤ (2 * L (X i)) ^ b := Real.rpow_le_rpow (by linarith) hsle hbpos.le
      _ = (2 : ℝ) ^ b * L (X i) ^ b := Real.mul_rpow (by norm_num) hlpos.le
      _ ≤ L (X i) ^ (b + 2) / 2 := by
        rw [Real.rpow_add hlpos b 2, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have hmul := mul_le_mul_of_nonneg_left
          (show 2 * (2 : ℝ) ^ b ≤ L (X i) ^ (2 : ℝ) from hlsq)
          (Real.rpow_nonneg hlpos.le b)
        linarith only [hmul]
      _ ≤ L (X i) ^ bStar / 2 :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl hbStar) (by norm_num)
      _ ≤ _ := htlo
    have h₂ : T i ^ (10 : ℕ) ≤ h i := calc
      _ ≤ (L (X i) ^ B) ^ (10 : ℕ) := pow_le_pow_left₀ hTpos.le hthi _
      _ = L (X i) ^ (10 * B) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlpos.le]
        push_cast
        rw [mul_comm]
      _ ≤ cₕ * L (X i) ^ (10 * B + 2) := by
        rw [Real.rpow_add hlpos]
        have hcL : 1 ≤ cₕ * L (X i) ^ (2 : ℝ) := by
          simpa [mul_comm] using (div_le_iff₀ hcₕ).mp hlh
        simpa [mul_left_comm, mul_assoc, mul_comm] using
          mul_le_mul_of_nonneg_right hcL (Real.rpow_nonneg hlpos.le (10 * B))
      _ ≤ _ := hhlo
    exact ⟨h₁, h₂⟩
  have hT : Tendsto T l atTop :=
    tendsto_atTop_mono' _ (hscale.mono fun _ hi => hi.1) ((tendsto_rpow_atTop hbpos).comp hS)
  refine ⟨?_, gramRequirementOfScale D Δ b hρ hb hS hT (hscale.mono fun _ hi => hi.1)⟩
  have hexp : 0 < b * (1 - 1 / 22 : ℝ) - 1000 := by linarith
  have hpow := ((tendsto_rpow_atTop hexp).comp hS).eventually_ge_atTop (1 / c)
  filter_upwards [hscale, hT.eventually_ge_atTop t₀, logPowerBound hT, hpow,
    hS.eventually_gt_atTop 0] with i hi ht hlog hpow hsi
  refine ⟨hi.1, hi.2, fun left right => ?_⟩
  obtain ⟨hlo, hhi⟩ := hband (T i) ht left right
  refine ⟨hlo, hhi, ?_⟩
  have hgain : 1 ≤ c * s i ^ (b * (1 - 1 / 22 : ℝ) - 1000) := by
    simpa [mul_comm] using (div_le_iff₀ hc).mp hpow
  calc
    _ ≤ c * s i ^ (b * (1 - 1 / 22 : ℝ)) := by
      rw [show b * (1 - 1 / 22 : ℝ) =
        (b * (1 - 1 / 22 : ℝ) - 1000) + 1000 by ring, Real.rpow_add hsi]
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_right hgain (Real.rpow_nonneg hsi.le (1000 : ℝ))
    _ ≤ c * T i ^ (1 - 1 / 22 : ℝ) := by
      rw [Real.rpow_mul hsi.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.rpow_nonneg hsi.le _) hi.1 (by norm_num)) hc.le
    _ ≤ c * (T i / Real.log (T i)) := mul_le_mul_of_nonneg_left hlog hc.le
    _ ≤ _ := hlo

theorem polynomialHeight_conditional : BudgetSpec.polynomialHeightStatement.{u} := by
  intro ι l D Δ B n T V q hn hB hdata hg
  let ρ := WidthSpec.rho0 Δ
  let a : ℝ := 2 * (A1 D : ℝ)
  have hs := Real.tendsto_log_atTop.comp hn
  change (fun i => gramError Δ (Real.log (n i)) (T i)) =o[l]
    (fun i => Real.log (n i) ^ (-a)) at hg
  constructor
  · let C := 1 + Real.log 10 + 2 * B
    have hlog10 : 0 ≤ Real.log (10 : ℝ) := Real.log_nonneg (by norm_num)
    have hC : 1 ≤ C := by dsimp [C]; linarith
    suffices ho : (fun i => GramSpec.kernelError Δ (T i) (q i) (V i) / T i) =O[l]
        (fun i => gramError Δ (Real.log (n i)) (T i)) from ho.trans_isLittleO hg
    refine IsBigO.of_bound C ?_
    filter_upwards [hdata, hn.eventually_ge_atTop 1, hs.eventually_ge_atTop 1] with i hi hni hsi
    change 1 ≤ Real.log (n i) at hsi
    obtain ⟨hti, hVi, hqi, hq, hV⟩ := hi
    have ht : 0 < T i := by linarith
    have hnpos : 0 < n i := by linarith
    have hqreal : 1 ≤ (q i : ℝ) := by exact_mod_cast hqi
    have hnB : 1 ≤ n i ^ B := Real.one_le_rpow hni hB
    have hlogarg : 1 ≤ 2 * (q i : ℝ) * (3 + 2 * V i) := by nlinarith
    have hlogarg' : 0 < 2 * (q i : ℝ) * (3 + 2 * V i) := by linarith
    have hlogle : Real.log (2 * (q i : ℝ) * (3 + 2 * V i)) ≤
        C * Real.log (n i) := by
      have hprod : 2 * (q i : ℝ) * (3 + 2 * V i) ≤ 10 * n i ^ (2 * B) := by
        rw [two_mul B, Real.rpow_add hnpos]
        have huv := mul_le_mul hq (show 3 + 2 * V i ≤ 5 * n i ^ B by linarith)
          (show 0 ≤ 3 + 2 * V i by linarith) (Real.rpow_nonneg hnpos.le _)
        nlinarith only [huv]
      have hlog := Real.log_le_log hlogarg' hprod
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hnpos _).ne',
        Real.log_rpow hnpos] at hlog
      dsimp [C]
      nlinarith only [hlog, hsi, hlog10, mul_nonneg hlog10 (sub_nonneg.mpr hsi)]
    have hdiv₁ : T i ^ (1 - ρ) / T i = T i ^ (-ρ) := by
      nth_rw 2 [← Real.rpow_one (T i)]
      rw [← Real.rpow_sub ht]
      ring_nf
    have hdiv₂ : Real.sqrt (T i) / T i = T i ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one (T i)]
      rw [← Real.rpow_sub ht]
      norm_num
    have hid :
        GramSpec.kernelError Δ (T i) (q i) (V i) / T i =
          T i ^ (-ρ) * Real.log (2 * (q i : ℝ) * (3 + 2 * V i)) +
            T i ^ (-(1 / 2 : ℝ)) * Real.log (2 * T i) ^ (2 : ℕ) := by
      unfold GramSpec.kernelError
      rw [add_div, mul_comm (T i ^ (1 - WidthSpec.rho0 Δ)), mul_div_assoc, hdiv₁,
        mul_comm (Real.sqrt (T i)), mul_div_assoc, hdiv₂]
      ring
    rw [hid, Real.norm_of_nonneg, Real.norm_of_nonneg]
    · unfold gramError
      have hleft := mul_le_mul_of_nonneg_left hlogle (Real.rpow_nonneg ht.le (-ρ))
      have hright := mul_le_mul_of_nonneg_right hC
        (mul_nonneg (Real.rpow_nonneg ht.le (-(1 / 2 : ℝ))) (sq_nonneg (Real.log (2 * T i))))
      change _ ≤ C * (Real.log (n i) * T i ^ (-ρ) +
        T i ^ (-(1 / 2 : ℝ)) * Real.log (2 * T i) ^ (2 : ℕ))
      linarith only [hleft, hright]
    · unfold gramError
      exact add_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht.le _))
        (mul_nonneg (Real.rpow_nonneg ht.le _) (sq_nonneg _))
    · exact add_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.log_nonneg hlogarg))
        (mul_nonneg (Real.rpow_nonneg ht.le _) (sq_nonneg _))
  · refine hg.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with i hi
    change gramError Δ (Real.log (n i)) (T i) / Real.log (n i) ^ (-a) =
      gramError Δ (Real.log (n i)) (T i) * Real.log (n i) ^ a
    change 0 < Real.log (n i) at hi
    rw [Real.rpow_neg hi.le, div_inv_eq_mul]

end LocalUniformity.Budget

universe v8_closure_037454804e5788ba_u0
theorem _root_.«LocalUniformity».«Budget».«logarithmicBudget» : _root_.«LocalUniformity».«BudgetSpec».«logarithmicBudgetStatement».{v8_closure_037454804e5788ba_u0} :=
  @_root_.«LocalUniformity».«Budget».«logarithmicBudget_conditional».{v8_closure_037454804e5788ba_u0}
theorem _root_.«LocalUniformity».«Budget».«polynomialHeight» : _root_.«LocalUniformity».«BudgetSpec».«polynomialHeightStatement».{v8_closure_037454804e5788ba_u0} :=
  @_root_.«LocalUniformity».«Budget».«polynomialHeight_conditional».{v8_closure_037454804e5788ba_u0}
theorem _root_.«LocalUniformity».«Budget».«terminalBudget» : _root_.«LocalUniformity».«BudgetSpec».«terminalBudgetStatement».{v8_closure_037454804e5788ba_u0} :=
  @_root_.«LocalUniformity».«Budget».«terminalBudget_conditional».{v8_closure_037454804e5788ba_u0} (@_root_.«LocalUniformity».«PrimeEstimates».«dyadicPrimes»)
