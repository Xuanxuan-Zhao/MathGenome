import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineShifts
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineBand
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRealize
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLogBridge
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineBand
open Filter MeasureTheory Set
open scoped Topology

namespace OrdinaryV89.AffineShifts

open AffineRecords AffineModelSpec AffineLogBridgeSpec AffineBandSpec
open AffinePredictionSpec AffineFieldsSpec CodingModelSpec

noncomputable section

private theorem summand_bound {k : ℕ} (v : Factors k) (h : Fin k → ℤ)
    (ψ : ArithmeticSequence) (hψ : OneBounded ψ) (n : ℕ) (hn : 0 < n) :
    ‖ψ n * ∏ j, zeroExtend (v.seq j) ((n : ℤ) + h j)‖ ≤ 1 := by
  rw [norm_mul, norm_prod]
  calc
    _ ≤ 1 * ∏ j, ‖zeroExtend (v.seq j) ((n : ℤ) + h j)‖ :=
      mul_le_mul_of_nonneg_right (hψ n hn) (by positivity)
    _ ≤ 1 := by
      rw [one_mul]
      apply Finset.prod_le_one₀
      · intros
        positivity
      · intro j _
        exact zeroExtend_mem_K (v.seq j) (fun n hn => (v.unit j n hn).le) _

private theorem prefix_eq_sum_range (f : ArithmeticSequence) (N : ℕ) :
    prefixAverage (N : ℝ) f = (∑ i ∈ Finset.range N, f (i + 1)) / (N : ℂ) := by
  unfold prefixAverage prefixIndices LocalUniformity.initialSegment
  rw [Nat.floor_natCast, Finset.range_eq_Ico, Finset.sum_Ico_add']
  rw [Finset.Ico_add_one_right_eq_Icc]
  simp

private theorem norm_sum_range_le_card (f : ArithmeticSequence) (hf : OneBounded f)
    (a N : ℕ) : ‖∑ i ∈ Finset.range N, f (i + 1 + a)‖ ≤ (N : ℝ) :=
  (norm_sum_le _ _).trans (by
    simpa using Finset.sum_le_sum (s := Finset.range N)
      (fun i _ => hf (i + 1 + a) (by omega)))

private theorem prefix_bound (f : ArithmeticSequence) (hf : OneBounded f) (N : ℕ) :
    ‖prefixAverage (N : ℝ) f‖ ≤ 1 := by
  rw [prefix_eq_sum_range, norm_div, Complex.norm_natCast]
  by_cases hN : N = 0
  · simp [hN]
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < N)).mpr
    simpa using norm_sum_range_le_card f hf 0 N

private theorem translate_prefix (f : ArithmeticSequence) (hf : OneBounded f) (a : ℕ) :
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n => f (n + a)) -
      prefixAverage (N : ℝ) f) atTop (𝓝 0) := by
  have hdiff (N : ℕ) :
      (∑ i ∈ Finset.range N, f (i + 1 + a)) - (∑ i ∈ Finset.range N, f (i + 1)) =
      (∑ i ∈ Finset.range a, f (i + 1 + N)) - (∑ i ∈ Finset.range a, f (i + 1)) := by
    have he := congrArg (fun z => ∑ i ∈ Finset.range z, f (i + 1)) (Nat.add_comm a N)
    simp only [Finset.sum_range_add, show ∀ x y : ℕ, x + y + 1 = y + 1 + x by omega] at he
    linear_combination he
  apply squeeze_zero_norm (a := fun N : ℕ => (2 * (a : ℝ)) * (N : ℝ)⁻¹)
  · intro N
    rw [prefix_eq_sum_range, prefix_eq_sum_range, ← sub_div, hdiff, norm_div,
      Complex.norm_natCast, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (norm_sub_le _ _).trans (by
      have h₁ := norm_sum_range_le_card f hf N a
      have h₂ := norm_sum_range_le_card f hf 0 a
      simp only [Nat.add_zero] at h₂
      linarith)
  · simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul (2 * (a : ℝ))

open private localNorm_bounds observable_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLogBridge

private theorem Q_le_two {k : ℕ} (v : Factors k) (m : ℕ) {R : ℝ} (hR : 2 < R) :
    Q k m (v.seq (first v)) R ≤ 2 := by
  have hk : 0 < k := by have := v.two_le; omega
  have hlog : 0 < Real.log R := Real.log_pos (by linarith)
  apply limsup_le_of_le
  · apply isCoboundedUnder_le_of_le atTop (x := 0)
    intro x
    apply div_nonneg _ hlog.le
    exact Finset.sum_nonneg fun n _ => div_nonneg (localNorm_bounds v hk n).1 (by positivity)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    let a := ⌊x⌋₊
    let b := ⌊R * x⌋₊
    have ha : (0 : ℝ) < a := by
      have := Nat.lt_floor_add_one x
      dsimp [a]
      linarith
    have hab : a ≤ b := Nat.floor_mono (by nlinarith)
    have hb : (0 : ℝ) < b := ha.trans_le (by exact_mod_cast hab)
    have hxa : x ≤ 2 * (a : ℝ) := by
      have h₁ := Nat.lt_floor_add_one x
      dsimp [a]
      linarith
    have hbx : (b : ℝ) ≤ R * x := Nat.floor_le (by positivity)
    apply (div_le_iff₀ hlog).mpr
    change (∑ n ∈ Finset.Ioc a b, OrdinaryV89.A k m (v.seq (first v)) n / (n : ℝ)) ≤ _
    calc
      _ ≤ ∑ n ∈ Finset.Ioc a b, 1 / (n : ℝ) :=
        Finset.sum_le_sum fun n _ =>
          div_le_div_of_nonneg_right (localNorm_bounds v hk n).2 (by positivity)
      _ ≤ ∫ t in (a : ℝ)..(b : ℝ), 1 / t := by
        simp only [one_div]
        rw [← Finset.Ico_add_one_add_one_eq_Ioc, ← Finset.sum_Ico_add']
        refine AntitoneOn.sum_le_integral_Ico hab ?_
        exact fun r hr s _ hrs => inv_anti₀ (ha.trans_le hr.1) hrs
      _ = Real.log ((b : ℝ) / a) := integral_one_div_of_pos ha hb
      _ ≤ Real.log (R * R) := by
        apply Real.log_le_log (by positivity)
        apply (div_le_iff₀ ha).mpr
        calc
          (b : ℝ) ≤ R * x := hbx
          _ ≤ R * (2 * (a : ℝ)) := by gcongr
          _ ≤ R * R * (a : ℝ) := by rw [mul_assoc]; gcongr
      _ = 2 * Real.log R := by rw [Real.log_mul (by positivity) (by positivity)]; ring


private theorem shortNormMean_eq {k : ℕ} {v : Factors k} (M : Model v)
    (B : ℕ) (hB : AdmissibleB B) (m : ℕ) :
    shortNormMean M v.two_le B hB m =
    M.prefixModel.toPrefixData.expectation
      ⟨(B : ℝ), Nat.cast_pos.mpr (by have := hB.1; omega)⟩
      (fun y => observable v k m y.val) := by
  unfold shortNormMean
  congr 1
  funext y
  unfold observable
  congr 1
  funext i
  have h := AffineRealize.shiftedReading_iterates (v := v) M (first v)
  change centralReading (first v) (shiftAt M i y).val = _
  cases i with
  | ofNat n =>
    change centralReading (first v) (shiftAt M (n : ℤ) y).val = shiftedReading (first v) (n : ℤ) y.val
    rw [shiftAt, zpow_natCast, Equiv.Perm.coe_pow]
    exact (h n y).1.symm
  | negSucc n =>
    have hi : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hi]
    unfold shiftAt
    rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]
    exact (h (n + 1) y).2.symm

private theorem criterion_contradiction {k : ℕ} {v : Factors k} (M : Model v)
    (N : ℕ → ℝ) (hN : Realizes M N) (d : CorrelationData k) (γ : ℂ)
    (hγ : correlation M d = γ) (hne : γ ≠ 0) (band : bandStatement)
    (test : C_s k (v.seq (first v))) : False := by
  obtain ⟨C₁, C₂, hC₁, _, hb⟩ := band k v.two_le
  obtain ⟨c, hc, _, hband⟩ := hb M d γ hγ hne
  let δ : ℝ := (c / C₁) ^ (2 ^ k : ℕ)
  let ε : ℝ := δ / 8
  have hε : 0 < ε := by dsimp [ε, δ]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L := ε / (4 * Real.log 2)
  have hL : 0 < L := by dsimp [L]; positivity
  have hEventually (m : ℕ) (hm : 0 < m) :
      ∀ᶠ R : ℝ in atTop, L ≤ Q k m (v.seq (first v)) R := by
    let E (j : ℕ) := M.prefixModel.toPrefixData.expectation (dyadicCutoff j)
      (fun y => observable v k m y.val)
    have hE (j : ℕ) : 0 ≤ E j := by
      apply integral_nonneg
      exact fun y => (observable_bounds (v := v) (by have := v.two_le; omega) y.val).1
    have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp
      (hp.eventually_ge_atTop (max (max 64 (4 * (m : ℝ))) (2 * C₂ * (m : ℝ) / δ)))
    let J₁ := max 1 J₀
    have hlower (j : ℕ) (hj : J₁ ≤ j) : ε ≤ E j := by
      have hh := hJ₀ j (le_trans (le_max_right _ _) hj)
      have h64 := (le_max_left (64 : ℝ) (4 * (m : ℝ))).trans ((le_max_left _ _).trans hh)
      have h4 := (le_max_right (64 : ℝ) (4 * (m : ℝ))).trans ((le_max_left _ _).trans hh)
      have ht := (le_max_right _ _).trans hh
      have hB : AdmissibleB (2 ^ j) := ⟨by exact_mod_cast h64, j, rfl⟩
      have h := hband (2 ^ j) hB m hm (by exact_mod_cast h4) (by exact_mod_cast ht)
      rw [shortNormMean_eq] at h
      exact h.trans_eq (by simp only [E, dyadicCutoff, Nat.cast_pow, Nat.cast_ofNat])
    have hJ : ∀ᶠ R : ℝ in atTop, (J₁ : ℝ) ≤ Real.logb 2 R :=
      (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop _
    have hf : ∀ᶠ R : ℝ in atTop, (1 + ε * (J₁ : ℝ)) / (2 * L) ≤ Real.log R :=
      Real.tendsto_log_atTop.eventually_ge_atTop _
    filter_upwards [hJ, hf, eventually_gt_atTop (2 : ℝ)] with R hJR hRlog hR
    let J := ⌊Real.logb 2 R⌋₊
    have hJJ : J₁ ≤ J := (Nat.le_floor_iff ((Nat.cast_nonneg J₁).trans hJR)).mpr hJR
    have hcount : Real.logb 2 R - (J₁ : ℝ) ≤ ((Finset.Icc J₁ J).card : ℝ) := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega : J₁ ≤ J + 1), Nat.cast_add, Nat.cast_one]
      linarith [Nat.lt_floor_add_one (Real.logb 2 R)]
    have hsum : (Real.logb 2 R - (J₁ : ℝ)) * ε ≤ 1 + 2 * (Real.log R * Q k m (v.seq (first v)) R) :=
      calc
        _ ≤ ((Finset.Icc J₁ J).card : ℝ) * ε := mul_le_mul_of_nonneg_right hcount hε.le
        _ = ∑ _j ∈ Finset.Icc J₁ J, ε := by simp
        _ ≤ ∑ j ∈ Finset.Icc J₁ J, E j :=
          Finset.sum_le_sum fun j hj => hlower j (Finset.mem_Icc.mp hj).1
        _ ≤ ∑ j ∈ Finset.Icc 1 J, E j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_left (le_max_left _ _)) (fun j _ _ => hE j)
        _ ≤ 1 + 2 * windowIntegral M k m R :=
          AffineLogBridge.dyadicSum M k m R v.two_le hm hR
        _ ≤ _ := by
          linarith [(AffineLogBridge.logWindow M N hN k m R v.two_le hm hR).2]
    have hlarge := (div_le_iff₀ (by positivity : 0 < 2 * L)).mp hRlog
    have heq : ε / Real.log 2 = 4 * L := by dsimp [L]; ring
    have he : (Real.logb 2 R - (J₁ : ℝ)) * ε =
        Real.log R * (4 * L) - (J₁ : ℝ) * ε := by
      rw [Real.logb, sub_mul, div_mul_eq_mul_div, mul_div_assoc, heq]
    rw [he] at hsum
    apply le_of_mul_le_mul_right _ (Real.log_pos (by linarith : 1 < R))
    nlinarith
  have hlimits (m : ℕ) (hm : 0 < m) : L ≤ u k m (v.seq (first v)) :=
    le_liminf_of_le
      (isCoboundedUnder_ge_of_eventually_le atTop
        ((eventually_gt_atTop (2 : ℝ)).mono fun _ hR => Q_le_two v m hR))
      (hEventually m hm)
  have hupper (m : ℕ) (hm : 0 < m) : u k m (v.seq (first v)) ≤ 2 :=
    liminf_le_of_le ⟨L, hEventually m hm⟩ fun _ hg =>
      let ⟨_, ha, hb⟩ := (hg.and ((eventually_gt_atTop (2 : ℝ)).mono
        fun _ hR => Q_le_two v m hR)).exists
      ha.trans hb
  have hh : L ≤ liminf (fun m : ℕ => u k m (v.seq (first v))) atTop :=
    le_liminf_of_le
      (isCoboundedUnder_ge_of_eventually_le atTop ((eventually_gt_atTop 0).mono fun _ => hupper _))
      ((eventually_gt_atTop 0).mono fun _ => hlimits _)
  exact hL.not_ge (test ▸ hh)

private theorem normalized_shifts {k : ℕ} (v : Factors k) (test : C_s k (v.seq (first v)))
    (d : CorrelationData k) (band : bandStatement) :
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n =>
      d.weight n * ∏ j, zeroExtend (v.seq j) ((n : ℤ) + d.shifts j))) atTop (𝓝 0) := by
  let f := fun N : ℕ => prefixAverage (N : ℝ) (fun n =>
    d.weight n * ∏ j, zeroExtend (v.seq j) ((n : ℤ) + d.shifts j))
  change Tendsto f atTop (𝓝 0)
  by_contra ht
  obtain ⟨r, hr, hfreq⟩ : ∃ r : ℝ, 0 < r ∧ ∃ᶠ n in atTop, r ≤ ‖f n‖ := by
    simpa only [exists_prop, Metric.tendsto_nhds, dist_zero_right, not_forall, not_imp,
      not_eventually, not_lt] using ht
  let S := Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | r ≤ ‖z‖}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨γ, hγS, φ, hφ, hγ⟩ := hS.isSeqCompact.subseq_of_frequently_in (x := f)
    (hfreq.mono fun n hn => ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact prefix_bound _ (summand_bound v d.shifts d.weight d.oneBounded) n, hn⟩)
  have hne : γ ≠ 0 := fun he => by
    have h := hγS.2
    change r ≤ ‖γ‖ at h
    simp [he, hr.not_ge] at h
  let N := fun n => φ (n + 1)
  have hN (n : ℕ) : 0 < N n := lt_of_le_of_lt (Nat.zero_le _) (hφ (Nat.lt_succ_self n))
  have hNt : Tendsto N atTop atTop := (hφ.comp (strictMono_nat_of_lt_succ (by omega))).tendsto_atTop
  have hγ' : Tendsto (f ∘ N) atTop (𝓝 γ) :=
    hγ.comp (strictMono_nat_of_lt_succ (f := fun n => n + 1) (by omega)).tendsto_atTop
  obtain ⟨τ, M, hτ, hM, _⟩ := AffineRealize.realization v N hN hNt
  have hCorr := AffineRealize.correlation_eq M d N τ γ hN hτ hM hγ'
  exact criterion_contradiction M _ hM d γ hCorr hne band test


/-- The full ordinary shifted correlation, conditional on the frozen band estimate. -/
theorem shifts_conditional (band : bandStatement) : AffineShiftsSpec.shiftsStatement := by
  intro k v test h hh ψ hψ d hp
  let t := h (first v)
  let a := (-t).toNat
  let b := t.toNat
  have hab : (b : ℤ) - (a : ℤ) = t := by dsimp [a, b]; omega
  let e := a + b * (d : ℕ) - b
  have he : b + e = a + b * (d : ℕ) := by
    have hbd : b ≤ b * (d : ℕ) := Nat.le_mul_of_pos_right b d.property
    dsimp only [e]
    omega
  let ψ' : ArithmeticSequence := fun n => ψ (n + e)
  let h' := fun j => h j - t
  let data : CorrelationData k :=
    ⟨h', fun i j hij => hh (sub_left_inj.mp hij), fun j hj => by
      have hj' : j = first v := Fin.ext hj
      simp [h', hj', t],
      ψ', fun n hn => hψ _ (by omega), d, fun n hn => by
        change ψ (n + (d : ℕ) + e) = ψ (n + e)
        rw [show n + (d : ℕ) + e = n + e + (d : ℕ) by omega]
        exact hp _ (by omega)⟩
  let F : ArithmeticSequence := fun n =>
    ψ n * ∏ j, zeroExtend (v.seq j) ((n : ℤ) + h j)
  let G : ArithmeticSequence := fun n =>
    ψ' n * ∏ j, zeroExtend (v.seq j) ((n : ℤ) + h' j)
  have hG : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) G) atTop (𝓝 0) :=
    normalized_shifts v test data band
  have hperiod (n : ℕ) (hn : 0 < n) (q : ℕ) : ψ (n + q * (d : ℕ)) = ψ n := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hp _ (by omega), ih]
  have hmatch (n : ℕ) (hn : 0 < n) : G (n + b) = F (n + a) := by
    unfold G F ψ' h'
    rw [Nat.add_assoc, he, ← Nat.add_assoc, hperiod _ (by omega)]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    push_cast
    linarith
  have hmatchAvg (N : ℕ) :
      prefixAverage (N : ℝ) (fun n => G (n + b)) =
        prefixAverage (N : ℝ) (fun n => F (n + a)) := by
    rw [prefix_eq_sum_range, prefix_eq_sum_range]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hmatch (i + 1) (by omega))
  have hshiftG := translate_prefix G (summand_bound v h' ψ' data.oneBounded) b
  have hshiftF := translate_prefix F (summand_bound v h ψ hψ) a
  have hzero : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n => F (n + a))) atTop (𝓝 0) := by
    simpa only [zero_add, sub_add_cancel, hmatchAvg] using hshiftG.add hG
  simpa only [sub_zero, sub_sub_cancel] using hzero.sub hshiftF

end
end OrdinaryV89.AffineShifts

theorem _root_.«OrdinaryV89».«AffineShifts».«shifts» : _root_.«OrdinaryV89».«AffineShiftsSpec».«shiftsStatement» :=
  @_root_.«OrdinaryV89».«AffineShifts».«shifts_conditional» (@_root_.«OrdinaryV89».«AffineBand».«band»)
