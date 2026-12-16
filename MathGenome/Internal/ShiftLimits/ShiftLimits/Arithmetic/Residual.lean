import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerData
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.Residual

open Filter
open scoped Topology

namespace ShiftLimits

noncomputable section

variable {f : Phase} {N : ℕ → ℕ+}

/-- The phase obtained by removing the moving character and twist. -/
private def twistRemoved (d : PositivePowerData f N) (j : ℕ) : Phase :=
  f ^ (d.power : ℕ) *
    (Phase.characterStar d.approximation.character * Phase.twist (d.approximation.frequency j)).conj

private theorem residual_eq (d : PositivePowerData f N) (j : ℕ) :
    powerResidual d j = twistRemoved d j * d.persistent.conj := by
  simp [PowerDataSpec.powerResidual, PowerDataSpec.powerBackground, twistRemoved,
    Phase.conj, mul_comm, mul_left_comm]

/-- Multiplying both phases by the same circle phase preserves their prime distance. -/
private theorem delta_mul_right (K : ℕ) (u v w : Phase) :
    Phase.delta K (u * w) (v * w) = Phase.delta K u v := by
  unfold Phase.delta
  apply Finset.sum_congr rfl
  intro p _
  simp only [Phase.mul_eval, Circle.coe_mul, ← sub_mul, norm_mul, Circle.norm_coe, mul_one]

private theorem twistRemoved_delta_le (d : PositivePowerData f N) (j : ℕ) :
    Phase.delta (N (d.approximation.subsequence j) : ℕ) (twistRemoved d j) 1 ≤
      d.approximation.bound := by
  let v := Phase.characterStar d.approximation.character * Phase.twist (d.approximation.frequency j)
  change Phase.delta _ (f ^ (d.power : ℕ) * v⁻¹) 1 ≤ _
  simpa only [mul_inv_cancel] using
    (delta_mul_right (N (d.approximation.subsequence j) : ℕ)
      (f ^ (d.power : ℕ)) v v⁻¹).le.trans (d.approximation.bounds j).2

private theorem selected_tendsto (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (d : PositivePowerData f N) :
    Tendsto (fun j => (N (d.approximation.subsequence j) : ℕ)) atTop atTop :=
  hN.comp d.approximation.strictMono_subsequence.tendsto_atTop

private theorem persistent_sum_le (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (d : PositivePowerData f N) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ∑ p ∈ s, ‖(d.persistent p : ℂ) - 1‖ ^ 2 / (p : ℝ) ≤ d.approximation.bound := by
  have hlim : Tendsto
      (fun j => ∑ p ∈ s, ‖(twistRemoved d j p : ℂ) - 1‖ ^ 2 / (p : ℝ)) atTop
      (𝓝 (∑ p ∈ s, ‖(d.persistent p : ℂ) - 1‖ ^ 2 / (p : ℝ))) := by
    apply tendsto_finsetSum
    intro p hp
    have h : Tendsto (fun j => twistRemoved d j p) atTop (𝓝 (d.persistent p)) :=
      d.primeLimit p (hs p hp)
    have hc : Tendsto (fun j => (twistRemoved d j p : ℂ)) atTop
        (𝓝 (d.persistent p : ℂ)) :=
      (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).continuousAt.tendsto.comp h
    exact ((hc.sub_const 1).norm.pow 2).div_const (p : ℝ)
  apply le_of_tendsto hlim
  filter_upwards [(tendsto_atTop.1 (selected_tendsto hN d)) (s.sup id)] with j hj
  refine le_trans ?_ (twistRemoved_delta_le d j)
  unfold Phase.delta
  simp only [Phase.one_eval, Circle.coe_one]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hp_le : p ≤ s.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(hs p hp).one_lt.le, hp_le.trans hj⟩, hs p hp⟩
  · intro p _ _
    positivity

theorem persistent_prime_distance :
    ResidualSpec.persistentPrimeDistance := by
  intro f N hN d
  let term := fun p : {p : ℕ // p.Prime} =>
    ‖(1 : ℂ) - (d.persistent p.val : ℂ)‖ ^ 2 / (p.val : ℝ)
  change Summable term ∧ ∑' p, term p ≤ d.approximation.bound
  have hnonneg : 0 ≤ term := fun p => by dsimp [term]; positivity
  have hsum : ∀ s : Finset {p : ℕ // p.Prime}, ∑ p ∈ s, term p ≤ d.approximation.bound := by
    intro s
    let e : {p : ℕ // p.Prime} ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hs : ∀ p ∈ s.map e, Nat.Prime p := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
      exact q.property
    simpa only [Finset.sum_map, term, e, Function.Embedding.coeFn_mk, norm_sub_rev (1 : ℂ)] using
      persistent_sum_le hN d (s.map e) hs
  exact ⟨summable_of_sum_le hnonneg hsum, Real.tsum_le_of_sum_le hnonneg hsum⟩

theorem residual_prime_convergence :
    ResidualSpec.residualPrimeConvergence := by
  intro f N d p hp
  have h : Tendsto (fun j => twistRemoved d j p) atTop (𝓝 (d.persistent p)) :=
    d.primeLimit p hp
  simpa only [residual_eq, Phase.mul_eval, Phase.conj, Phase.inv_eval, mul_inv_cancel] using
    h.mul
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (d.persistent p)⁻¹) atTop (𝓝 ((d.persistent p)⁻¹)))

theorem residual_sqrt_distance :
    ResidualSpec.residualSqrtDistance := by
  intro f N hN d j
  let K := (N (d.approximation.subsequence j) : ℕ)
  have hw : Phase.delta K d.persistent 1 ≤ d.approximation.bound := by
    unfold Phase.delta
    simpa only [Phase.one_eval, Circle.coe_one] using
      persistent_sum_le hN d ((Finset.Icc 1 K).filter Nat.Prime)
        (fun p hp => (Finset.mem_filter.mp hp).2)
  have hwc : Phase.delta K d.persistent.conj 1 = Phase.delta K d.persistent 1 := by
    simpa only [Phase.conj, inv_one] using Phase.delta_conj K d.persistent 1
  calc
    √(Phase.delta K (powerResidual d j) 1) ≤
        √(Phase.delta K (twistRemoved d j) 1) + √(Phase.delta K d.persistent.conj 1) := by
      simpa only [residual_eq, one_mul] using
        Phase.sqrt_delta_mul K (twistRemoved d j) d.persistent.conj 1 1
    _ ≤ 2 * √d.approximation.bound := by
      rw [hwc, two_mul]
      exact add_le_add (Real.sqrt_le_sqrt (twistRemoved_delta_le d j)) (Real.sqrt_le_sqrt hw)

theorem residual_row_conditions :
    ResidualSpec.residualRowConditions := by
  intro f N hN d
  refine ⟨fun j => (N (d.approximation.subsequence j)).pos, selected_tendsto hN d,
    residual_prime_convergence d, 4 * d.approximation.bound, ?_⟩
  intro j
  have h := residual_sqrt_distance hN d j
  have hn : 0 ≤ Phase.delta (N (d.approximation.subsequence j) : ℕ) (powerResidual d j) 1 := by
    unfold Phase.delta
    positivity
  calc
    _ = (√(Phase.delta (N (d.approximation.subsequence j) : ℕ) (powerResidual d j) 1)) ^ 2 :=
      (Real.sq_sqrt hn).symm
    _ ≤ (2 * √d.approximation.bound) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    _ = 4 * d.approximation.bound := by
      rw [mul_pow, Real.sq_sqrt d.approximation.bound_pos.le]
      norm_num

end

end ShiftLimits
