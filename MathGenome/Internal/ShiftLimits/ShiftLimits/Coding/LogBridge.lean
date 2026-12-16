import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.LogBridge
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShifts
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.Coding.LogBridge

open OrdinaryV89 OrdinaryV89.AffineRecords OrdinaryV89.AffineModelSpec
open OrdinaryV89.AffineLogBridgeSpec OrdinaryV89.AffinePredictionSpec

open private observable_bounds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLogBridge
open private Q_le_two shortNormMean_eq from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShifts

theorem logWindow : LogBridgeSpec.logWindowStatement :=
  AffineLogBridge.logWindow

theorem dyadicSum : LogBridgeSpec.dyadicSumStatement :=
  AffineLogBridge.dyadicSum

private theorem dyadicExpectation_nonneg {k : ℕ} {v : Factors k} (M : Model v)
    (m j : ℕ) :
    0 ≤ M.prefixModel.toPrefixData.expectation (dyadicCutoff j)
      (fun y => observable v k m y.val) :=
  integral_nonneg fun y =>
    (observable_bounds (lt_of_lt_of_le (by decide : 0 < 2) v.two_le) y.val).1

theorem criterionLowerBound : LogBridgeSpec.criterionLowerBoundStatement := by
  intro k v M N hN d γ hγ hγ₀
  obtain ⟨C₁, C₂, hC₁, _, hband⟩ := AffineBand.band k v.two_le
  obtain ⟨c, hc, _, hlower⟩ := hband M d γ hγ hγ₀
  let δ : ℝ := (c / C₁) ^ (2 ^ k : ℕ)
  let c₀ : ℝ := δ / 8
  have hc₀ : 0 < c₀ := by dsimp [c₀, δ]; positivity
  refine ⟨c₀, hc₀, ?_⟩
  intro m hm
  let E (j : ℕ) := M.prefixModel.toPrefixData.expectation (dyadicCutoff j)
    (fun y => observable v k m y.val)
  have hpow : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp
    (hpow.eventually_ge_atTop (max 64 (max (4 * (m : ℝ)) (2 * C₂ * (m : ℝ) / δ))))
  let Jmin := max 1 J₀
  have hE (j : ℕ) (hj : Jmin ≤ j) : c₀ ≤ E j := by
    have hb := hJ₀ j ((le_max_right 1 J₀).trans hj)
    have h64 : (64 : ℝ) ≤ (2 : ℝ) ^ j := (le_max_left _ _).trans hb
    have hsize := (le_max_right _ _).trans hb
    have hmB : 4 * (m : ℝ) ≤ (2 : ℝ) ^ j := (le_max_left _ _).trans hsize
    have hthreshold : 2 * C₂ * (m : ℝ) / δ ≤ (2 : ℝ) ^ j :=
      (le_max_right _ _).trans hsize
    have hadm : AdmissibleB (2 ^ j) := ⟨by exact_mod_cast h64, j, rfl⟩
    have h := hlower (2 ^ j) hadm m hm (by exact_mod_cast hmB)
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hthreshold)
    rw [shortNormMean_eq] at h
    simpa only [E, dyadicCutoff, Nat.cast_pow, Nat.cast_ofNat] using h
  -- Above Jmin each dyadic scale contributes at least c₀. After normalization
  -- the finite initial segment contributes an error of order 1 / log R.
  let L := c₀ / (2 * Real.log 2)
  let K := (1 + c₀ * (Jmin : ℝ)) / 2
  let lower (R : ℝ) := L - K / Real.log R
  have hlogScale : Tendsto (Real.logb 2) atTop atTop :=
    Real.tendsto_logb_atTop (by norm_num)
  have hcomparison : ∀ᶠ R : ℝ in atTop, lower R ≤ Q k m (v.seq (first v)) R := by
    filter_upwards [hlogScale.eventually_ge_atTop (Jmin : ℝ), eventually_gt_atTop (2 : ℝ)]
      with R hRmin hR
    let J := ⌊Real.logb 2 R⌋₊
    have hj : Jmin ≤ J := Nat.le_floor hRmin
    have hcount : Real.logb 2 R - (Jmin : ℝ) ≤ ((Finset.Icc Jmin J).card : ℝ) := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega : Jmin ≤ J + 1), Nat.cast_add, Nat.cast_one]
      linarith [Nat.lt_floor_add_one (Real.logb 2 R)]
    have hsum : (Real.logb 2 R - (Jmin : ℝ)) * c₀ ≤
        1 + 2 * (Real.log R * Q k m (v.seq (first v)) R) := calc
      _ ≤ ((Finset.Icc Jmin J).card : ℝ) * c₀ := mul_le_mul_of_nonneg_right hcount hc₀.le
      _ = ∑ _j ∈ Finset.Icc Jmin J, c₀ := by simp
      _ ≤ ∑ j ∈ Finset.Icc Jmin J, E j :=
        Finset.sum_le_sum fun j hj' => hE j (Finset.mem_Icc.mp hj').1
      _ ≤ ∑ j ∈ Finset.Icc 1 J, E j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_left (le_max_left 1 J₀))
          (fun j _ _ => dyadicExpectation_nonneg M m j)
      _ ≤ 1 + 2 * windowIntegral M k m R := dyadicSum M k m R v.two_le hm hR
      _ ≤ _ := by linarith [(logWindow M N hN k m R v.two_le hm hR).2]
    have hlog : 0 < Real.log R := Real.log_pos (by linarith)
    change L - K / Real.log R ≤ _
    apply (le_of_mul_le_mul_right _ hlog)
    have hscale : L * Real.log R = Real.logb 2 R * c₀ / 2 := by
      dsimp [L]
      rw [Real.logb]
      ring
    rw [sub_mul, div_mul_cancel₀ _ hlog.ne', hscale]
    dsimp [K]
    linarith
  have ht : Tendsto lower atTop (𝓝 L) := by
    have hvanish : Tendsto (fun R : ℝ => K / Real.log R) atTop (𝓝 0) :=
      Real.tendsto_log_atTop.const_div_atTop K
    simpa [lower] using (tendsto_const_nhds (x := L)).sub hvanish
  change L ≤ liminf (Q k m (v.seq (first v))) atTop
  have hupper := isCoboundedUnder_ge_of_eventually_le atTop
    ((eventually_gt_atTop (2 : ℝ)).mono fun _ hR => Q_le_two v m hR)
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  apply le_liminf_of_le hupper
  filter_upwards [ht.eventually (eventually_ge_nhds ha), hcomparison] with R haR hRQ
  exact haR.trans hRQ

end ShiftLimits.Coding.LogBridge
