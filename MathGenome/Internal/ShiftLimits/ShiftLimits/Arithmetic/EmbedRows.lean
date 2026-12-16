import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerData
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PrimeFlow
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ValuationCost
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.EmbedRows
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology BigOperators

namespace ShiftLimits
namespace EmbedRows

noncomputable section

open ValuationCostSpec

private def weightedError (M : ℕ) (u v : ℕ → Circle) : ℝ :=
  ∑ p ∈ primesUpTo M, dist (u p) (v p) / ((p : ℝ) - 1)

private theorem prime_of_mem {M p : ℕ} (hp : p ∈ primesUpTo M) : p.Prime :=
  (Finset.mem_filter.mp hp).2

private theorem le_of_mem {M p : ℕ} (hp : p ∈ primesUpTo M) : p ≤ M :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2

private theorem mem_primesUpTo {M p : ℕ} (hp : p.Prime) (h : p ≤ M) :
    p ∈ primesUpTo M :=
  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, h⟩, hp⟩

private theorem prime_weight_pos {p : ℕ} (hp : p.Prime) : 0 < (p : ℝ) - 1 := by
  exact sub_pos.mpr (by exact_mod_cast hp.one_lt)

private theorem circle_dist_eq (u v : Circle) :
    dist u v = ‖(u : ℂ) - (v : ℂ)‖ := by
  change dist (u : ℂ) (v : ℂ) = _
  rw [dist_eq_norm]

private theorem primeCost_eq (M : ℕ) (a b : Phase) :
    primeCost M a b = weightedError M a b := by
  simp only [primeCost, weightedError, circle_dist_eq]

private theorem norm_weight_nonneg {M p : ℕ} (hp : p ∈ primesUpTo M) (u v : ℕ → Circle) :
    0 ≤ dist (u p) (v p) / ((p : ℝ) - 1) :=
  div_nonneg dist_nonneg (prime_weight_pos (prime_of_mem hp)).le

private theorem weightedError_tendsto (g : ℕ → Phase) (hg : Phase.PrimeConvergence g)
    (M : ℕ) : Tendsto (fun j => weightedError M (g j) (fun _ => 1)) atTop (𝓝 0) := by
  unfold weightedError
  have h (p : ℕ) (hp : p ∈ primesUpTo M) :
      Tendsto (fun j => dist (g j p) 1 / ((p : ℝ) - 1)) atTop (𝓝 0) := by
    simpa using ((hg p (prime_of_mem hp)).dist (tendsto_const_nhds (x := (1 : Circle)))).div_const ((p : ℝ) - 1)
  simpa using tendsto_finsetSum (primesUpTo M) h

private theorem exists_next (g : ℕ → Phase) (N : ℕ → ℕ+)
    (hg : Phase.PrimeConvergence g) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (M i : ℕ) (u : ℕ → Circle) (e ε : ℝ) (he : 0 < e) (hε : 0 < ε) :
    ∃ (j : ℕ) (t : ℝ), i < j ∧ M < (N j : ℕ) ∧ |t| ≤ (N j : ℝ) ^ e ∧
      weightedError M (Phase.twist t) u < ε / 2 ∧
      weightedError M (g j) (fun _ => 1) < ε / 2 := by
  obtain ⟨t, _, ht⟩ := PrimeFlow.exists_weighted_approx (primesUpTo M)
    (fun _ hp => prime_of_mem hp) (fun p => u p) 0 (ε / 2) (by positivity)
  have ht' : weightedError M (Phase.twist t) u < ε / 2 := by
    unfold weightedError
    rw [← Finset.sum_attach, ← Finset.univ_eq_attach]
    simpa only [circle_dist_eq, PrimeFlow.curve, PrimeFlowSpec.curve] using ht
  have hNreal : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hpow : Tendsto (fun j => (N j : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp hNreal
  have h : ∀ᶠ j : ℕ in atTop, i < j ∧ M < (N j : ℕ) ∧ |t| ≤ (N j : ℝ) ^ e ∧
      weightedError M (g j) (fun _ => 1) < ε / 2 := by
    filter_upwards [eventually_gt_atTop i, hN.eventually (eventually_gt_atTop M),
      hpow.eventually (eventually_ge_atTop |t|),
      (weightedError_tendsto g hg M).eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))]
      with j hi hj hh herr
    exact ⟨hi, hj, hh, herr⟩
  obtain ⟨j, hi, hj, hh, herr⟩ := h.exists
  exact ⟨j, t, hi, hj, hh, ht', herr⟩

private structure Stage where
  index : ℕ
  cutoff : ℕ
  values : ℕ → Circle
  time : ℝ

private def Step (g : ℕ → Phase) (N : ℕ → ℕ+) (s : ℕ) (old next : Stage) : Prop :=
  let ε := (1 / 2 : ℝ) ^ (s + 1)
  old.index < next.index ∧ old.cutoff < next.cutoff ∧
  next.cutoff = (N next.index : ℕ) ∧
  |next.time| ≤ (N next.index : ℝ) ^ (1 / (s + 1 : ℝ)) ∧
  (∀ p ≤ old.cutoff, next.values p = old.values p) ∧
  (∀ p, old.cutoff < p → p ≤ next.cutoff →
    next.values p = Phase.twist next.time p * g next.index p) ∧
  weightedError old.cutoff (Phase.twist next.time) old.values < ε / 2 ∧
  weightedError old.cutoff (g next.index) (fun _ => 1) < ε / 2

private theorem step_exists (g : ℕ → Phase) (N : ℕ → ℕ+) (hg : Phase.PrimeConvergence g)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (s : ℕ) (old : Stage) :
    ∃ next, Step g N s old next := by
  obtain ⟨j, t, hi, hM, ht, htw, hg'⟩ := exists_next g N hg hN old.cutoff old.index old.values
    (1 / (s + 1 : ℝ)) ((1 / 2 : ℝ) ^ (s + 1)) (by positivity) (by positivity)
  exact ⟨⟨j, N j, fun p => if p ≤ old.cutoff then old.values p else Phase.twist t p * g j p, t⟩,
    hi, hM, rfl, ht, fun _ hp => ite_eq_left hp, fun _ hp _ => ite_eq_right (not_le.mpr hp), htw, hg'⟩

private theorem stage_sequence (g : ℕ → Phase) (N : ℕ → ℕ+) (hg : Phase.PrimeConvergence g)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ stage : ℕ → Stage, ∀ s, Step g N s (stage s) (stage (s + 1)) := by
  let stage : ℕ → Stage := Nat.rec ⟨0, 1, fun _ => 1, 0⟩
    (fun s old => (step_exists g N hg hN s old).choose)
  exact ⟨stage, fun s => (step_exists g N hg hN s (stage s)).choose_spec⟩

private theorem circle_dist_mul_right (a b c : Circle) : dist (a * c) (b * c) = dist a b := by
  rw [circle_dist_eq, circle_dist_eq, Circle.coe_mul, Circle.coe_mul, ← sub_mul,
    norm_mul, Circle.norm_coe, mul_one]

private theorem stage_error {g : ℕ → Phase} {N : ℕ → ℕ+} {s : ℕ} {old next : Stage}
    (hs : Step g N s old next) (f : Phase)
    (hf : ∀ p ∈ primesUpTo next.cutoff, f p = next.values p) :
    primeCost (N next.index) (f * (Phase.twist next.time).conj) (g next.index) <
      (1 / 2 : ℝ) ^ (s + 1) := by
  obtain ⟨_, hcut, hN, _, hold, hnew, htw, hg⟩ := hs
  rw [primeCost_eq, ← hN]
  let residual := f * (Phase.twist next.time).conj
  let term : ℕ → ℝ := fun p => dist (residual p) (g next.index p) / ((p : ℝ) - 1)
  change (∑ p ∈ primesUpTo next.cutoff, term p) < _
  have hsub : primesUpTo old.cutoff ⊆ primesUpTo next.cutoff :=
    fun _ hp => mem_primesUpTo (prime_of_mem hp) ((le_of_mem hp).trans hcut.le)
  have hterm (p : ℕ) (hp : p ∈ primesUpTo next.cutoff) :
      dist (residual p) (g next.index p) =
        dist (next.values p) (Phase.twist next.time p * g next.index p) := by
    rw [← circle_dist_mul_right (residual p) (g next.index p) (Phase.twist next.time p)]
    simp [residual, Phase.conj, mul_assoc, mul_comm (g next.index p), hf p hp]
  have hsum : (∑ p ∈ primesUpTo next.cutoff, term p) = ∑ p ∈ primesUpTo old.cutoff, term p := by
    symm
    apply Finset.sum_subset hsub
    intro p hp hp'
    have hlt : old.cutoff < p :=
      lt_of_not_ge (fun h => hp' (mem_primesUpTo (prime_of_mem hp) h))
    simp [term, hterm p hp, hnew p hlt (le_of_mem hp)]
  rw [hsum]
  have hle : (∑ p ∈ primesUpTo old.cutoff, term p) ≤
      weightedError old.cutoff (Phase.twist next.time) old.values +
        weightedError old.cutoff (g next.index) (fun _ => 1) := by
    unfold weightedError
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    unfold term
    rw [hterm p (hsub hp), hold p (le_of_mem hp), ← add_div]
    apply div_le_div_of_nonneg_right _ (prime_weight_pos (prime_of_mem hp)).le
    refine (dist_triangle _ (Phase.twist next.time p) _).trans_eq ?_
    congr 1
    · exact dist_comm _ _
    · rw [← circle_dist_mul_right (g next.index p) 1 (Phase.twist next.time p), one_mul,
        mul_comm (g next.index p)]
      exact dist_comm _ _
  linarith

private theorem phase_delta_nonneg (M : ℕ) (a b : Phase) : 0 ≤ Phase.delta M a b := by
  unfold Phase.delta
  exact Finset.sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg p)

private theorem delta_le_twice_primeCost (M : ℕ) (a b : Phase) :
    Phase.delta M a b ≤ 2 * primeCost M a b := by
  unfold Phase.delta primeCost primesUpTo
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp' : 0 < (p : ℝ) - 1 := prime_weight_pos (prime_of_mem hp)
  have hp₀ : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  let x := ‖(a p : ℂ) - (b p : ℂ)‖
  have hx : 0 ≤ x := norm_nonneg _
  have htwo : x ≤ 2 := by
    simpa only [x, Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (a p : ℂ) (b p : ℂ)
  have hsq : x ^ 2 ≤ 2 * x := by nlinarith
  calc
    x ^ 2 / (p : ℝ) ≤ (2 * x) / (p : ℝ) := div_le_div_of_nonneg_right hsq hp₀
    _ ≤ 2 * (x / ((p : ℝ) - 1)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hp' (by linarith)

private theorem delta_residual (M : ℕ) (a v : Phase) :
    Phase.delta M (a * v.conj) 1 = Phase.delta M a v := by
  unfold Phase.delta
  apply Finset.sum_congr rfl
  intro p _
  simp only [← circle_dist_eq, Phase.one_eval, Phase.mul_eval, Phase.conj, Phase.inv_eval]
  rw [← circle_dist_mul_right (a p * (v p)⁻¹) 1 (v p), mul_assoc, inv_mul_cancel, mul_one, one_mul]

private theorem epsilon_tendsto :
    Tendsto (fun s : ℕ => (1 / 2 : ℝ) ^ (s + 1)) atTop (𝓝 0) := by
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

private theorem stage_stable {g : ℕ → Phase} {N : ℕ → ℕ+} {stage : ℕ → Stage}
    (hs : ∀ s, Step g N s (stage s) (stage (s + 1))) :
    ∀ {a b : ℕ}, a ≤ b → ∀ {p : ℕ}, p ≤ (stage a).cutoff → (stage b).values p = (stage a).values p := by
  have hcut : Monotone (fun s => (stage s).cutoff) :=
    (strictMono_nat_of_lt_succ fun s => (hs s).2.1).monotone
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ b hab ih =>
    intro p hp
    exact ((hs b).2.2.2.2.1 p (hp.trans (hcut hab))).trans (ih hp)

private theorem exists_fixed_phase (g : ℕ → Phase) (N : ℕ → ℕ+)
    (hg : Phase.PrimeConvergence g) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ (f : Phase) (j : ℕ → ℕ) (t : ℕ → ℝ), StrictMono j ∧
      ∀ s : ℕ, |t s| ≤ (N (j s) : ℝ) ^ (1 / (s + 1 : ℝ)) ∧
        primeCost (N (j s)) (f * (Phase.twist (t s)).conj) (g (j s)) <
          (1 / 2 : ℝ) ^ (s + 1) := by
  obtain ⟨stage, hs⟩ := stage_sequence g N hg hN
  have hcut : StrictMono (fun s => (stage s).cutoff) :=
    strictMono_nat_of_lt_succ fun s => (hs s).2.1
  have hcovered (p : ℕ) : ∃ s, p ≤ (stage s).cutoff :=
    ⟨p, hcut.id_le p⟩
  let values (p : ℕ) := (stage (Nat.find (hcovered p))).values p
  let f := Phase.ofPrimeValues values
  refine ⟨f, fun s => (stage (s + 1)).index, fun s => (stage (s + 1)).time,
    strictMono_nat_of_lt_succ fun s => (hs (s + 1)).1, ?_⟩
  intro s
  refine ⟨(hs s).2.2.2.1, stage_error (hs s) f ?_⟩
  intro p hp
  have h := le_of_mem hp
  rw [Phase.ofPrimeValues_apply_prime values p (prime_of_mem hp)]
  exact (stage_stable hs (Nat.find_min' (hcovered p) h) (Nat.find_spec (hcovered p))).symm

private theorem primeConvergence_of_primeCost {a other : ℕ → Phase} {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) (hother : Phase.PrimeConvergence other)
    (hcost : ∀ s, primeCost (M s) (a s) (other s) < (1 / 2 : ℝ) ^ (s + 1)) :
    Phase.PrimeConvergence a := by
  intro p hp
  have hclose : Tendsto (fun s => dist (a s p) (other s p)) atTop (𝓝 0) := by
    have hb := epsilon_tendsto.mul_const ((p : ℝ) - 1)
    rw [zero_mul] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hM.eventually (eventually_ge_atTop p)] with s hs
    rw [← div_le_iff₀ (prime_weight_pos hp)]
    refine (Finset.single_le_sum
      (fun q hq => norm_weight_nonneg hq (a s) (other s)) (mem_primesUpTo hp hs)).trans ?_
    exact (primeCost_eq _ _ _ ▸ hcost s).le
  have ho := tendsto_iff_dist_tendsto_zero.mp (hother p hp)
  rw [tendsto_iff_dist_tendsto_zero]
  have hb := hclose.add ho
  rw [zero_add] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _)

private theorem boundedDistance_of_delta {a other : ℕ → Phase} {M : ℕ → ℕ}
    (hother : Phase.BoundedPrimeDistance M other)
    (hdelta : ∀ s, Phase.delta (M s) (a s) (other s) ≤ 1) :
    Phase.BoundedPrimeDistance M a := by
  obtain ⟨C, hC⟩ := hother
  refine ⟨(1 + √C) ^ 2, fun s => ?_⟩
  have h := Phase.sqrt_delta_triangle (M s) (a s) (other s) 1
  have h₁ := Real.sqrt_le_sqrt (hdelta s)
  rw [Real.sqrt_one] at h₁
  have h₂ := Real.sqrt_le_sqrt (hC s)
  have hs : √(Phase.delta (M s) (a s) 1) ≤ 1 + √C := h.trans (add_le_add h₁ h₂)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  simpa only [Real.sq_sqrt (phase_delta_nonneg _ _ _)] using hsq

end
end EmbedRows
end ShiftLimits

namespace ShiftLimits

open EmbedRows
open ValuationCostSpec

theorem embed_rows : EmbedRowsSpec.statement := by
  intro g N G hg hbounded hG
  obtain ⟨f, j, t, hj, happrox⟩ := exists_fixed_phase g N hg hG.1
  let b (s : ℕ) : Phase := f * (Phase.twist (t s)).conj
  let M (s : ℕ) : ℕ := N (j s)
  let ε (s : ℕ) : ℝ := (1 / 2 : ℝ) ^ (s + 1)
  have hM : Tendsto M atTop atTop := hG.1.comp hj.tendsto_atTop
  have hcost (s : ℕ) : primeCost (M s) (b s) (g (j s)) < ε s := (happrox s).2
  have hmean (s : ℕ) :
      average (M s) (fun n => ‖(b s n : ℂ) - (g (j s) n : ℂ)‖) ≤ ε s :=
    (ValuationCost.phaseMeanError (M s) (b s) (g (j s)) (N (j s)).pos).trans (hcost s).le
  have hdelta (s : ℕ) : Phase.delta (M s) (b s) (g (j s)) ≤ 2 * ε s :=
    (delta_le_twice_primeCost _ _ _).trans (mul_le_mul_of_nonneg_left (hcost s).le (by norm_num))
  have hdeltaOne (s : ℕ) : Phase.delta (M s) (b s) (g (j s)) ≤ 1 := by
    refine (hdelta s).trans ?_
    have h : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    change 2 * ((1 / 2 : ℝ) ^ (s + 1)) ≤ 1
    rw [pow_succ]
    linarith
  have hbprime : Phase.PrimeConvergence b :=
    primeConvergence_of_primeCost hM (fun p hp => (hg p hp).comp hj.tendsto_atTop) hcost
  have hbbounded : Phase.BoundedPrimeDistance M b := by
    obtain ⟨C, hC⟩ := hbounded
    exact boundedDistance_of_delta ⟨C, fun s => hC (j s)⟩ hdeltaOne
  have hclose : Tendsto (fun s => (∑ n ∈ Finset.Icc 1 (N (j s) : ℕ),
      dist ((b s).circleExtend n) ((g (j s)).circleExtend n)) / (N (j s) : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds epsilon_tendsto
      (fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) (by positivity)) ?_
    intro s
    simpa only [Phase.circleExtend, Int.toNat_natCast, circle_dist_eq, average, M] using hmean s
  have hbG : ProcessSpec.IsShiftLimitAlong (fun s => (b s).circleExtend) (N ∘ j) G :=
    (PhaseAverage.isShiftLimitAlong_congr _ _ _ G hclose).2
      ⟨hM, hG.2.comp hj.tendsto_atTop⟩
  have hbound := hbbounded
  obtain ⟨C, hC⟩ := hbound
  let χ : LocalUniformity.ModelCharacter := ⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩
  have hχ : Phase.characterStar χ = 1 :=
    Phase.characterStar_of_conductor_one χ (DirichletCharacter.isPrimitive_def _ |>.mp χ.primitive)
  let approximation : PowerApproximation f N 1 :=
    { subsequence := j
      strictMono_subsequence := hj
      character := χ
      bound := max 1 C
      bound_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      frequency := t
      bounds := fun s => by
        constructor
        · refine (happrox s).1.trans (Real.rpow_le_rpow_of_exponent_le ?_ ?_)
          · have hn : 1 ≤ (N (j s) : ℕ) := (N (j s)).pos
            exact_mod_cast hn
          · refine le_trans ?_ (le_max_left _ _)
            exact (div_le_iff₀ (by positivity)).mpr (by simp)
        · change Phase.delta (M s) (f ^ (1 : ℕ)) (Phase.characterStar χ * Phase.twist (t s)) ≤ _
          rw [pow_one, hχ, one_mul, ← delta_residual]
          exact (hC s).trans (le_max_right 1 C) }
  let d : PositivePowerData f N :=
    { power := 1
      approximation := approximation
      minimal := fun r _ => show 1 ≤ (r : ℕ) from r.pos
      persistent := 1
      primeLimit := fun p hp => by
        simpa [approximation, b, hχ] using hbprime p hp }
  have hres (s : ℕ) : powerResidual d s = b s := by
    simp [PowerDataSpec.powerResidual, PowerDataSpec.powerBackground, d, approximation, b, hχ]
  refine ⟨f, d, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro s
    change |t s| ≤ (N (j s) : ℝ) ^ (1 / (s + 1 : ℝ)) ∧
      primeCost (M s) (powerResidual d s) (g (j s)) < ε s ∧
      average (M s) (fun n => ‖(powerResidual d s n : ℂ) - (g (j s) n : ℂ)‖) ≤ ε s ∧
      Phase.delta (M s) (powerResidual d s) (g (j s)) ≤ 2 * ε s
    rw [hres]
    exact ⟨(happrox s).1, hcost s, hmean s, hdelta s⟩
  · simpa only [funext hres] using hbprime
  · simpa only [funext hres] using hbbounded
  · simpa only [funext hres] using hbG

end ShiftLimits
