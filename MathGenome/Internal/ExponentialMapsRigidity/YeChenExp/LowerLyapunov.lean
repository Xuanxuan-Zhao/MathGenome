import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LowerLyapunov
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LyapunovPacking
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section

open Filter Set
open scoped BigOperators ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.Exp (Parameter Hyperbolic)
local notation "orbit" => Specs.YeChenExp.Exp.a
local notation "closestReturn" => Specs.YeChenExp.Exp.b
local notation "orbitDerivative" => Specs.YeChenExp.Exp.D

private theorem counted_radius_ratio {c : Parameter} {n : ℕ} {r : ℕ → ℝ}
    {h : ℕ → ℂ → ℂ} (H : IsLyapunovDiskChain c n r h)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {i : ℕ}
    (hi : i ∈ lyapunovCountedIndices r q 0 n) :
    closestReturn c n ≤ ENNReal.ofReal ‖orbit c (i + 1)‖ ∧
      ‖orbit c (i + 1)‖ ≤ (4 * Real.pi / (1 - q)^2) * (r i / r (i + 1)) := by
  obtain ⟨_, hi, ht⟩ := mem_lyapunovCountedIndices.mp hi
  -- The terminal inverse disk does not shrink.
  have hin : i + 1 < n := by
    by_contra! hn
    have he : n = i + 1 := by omega
    have HH : IsLyapunovDiskChain c (i + 1) r h := he ▸ H
    have heq := lyapunovDiskChain_terminal_step HH
    rw [heq, div_self (HH.radius_pos (i + 1) le_rfl).ne'] at ht
    linarith
  obtain ⟨hb, hl, _, _⟩ := lyapunovDiskChain_counted_step c.property H i hi q hq hq1 ht
  have hR := lyapunovDiskChain_radius_bound c.property H (i + 1) hin
  have ht0 : 0 ≤ r i / r (i + 1) :=
    div_nonneg (H.radius_pos i hi.le).le (H.radius_pos (i + 1) hin.le).le
  have hsq : 0 < (1 - q)^2 := sq_pos_of_pos (sub_pos.mpr hq1)
  refine ⟨hb, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hsq, mul_comm ‖orbit c (i + 1)‖]
  exact hl.trans (mul_le_mul_of_nonneg_right hR ht0)

private theorem counted_card_le {c : Parameter} {n : ℕ} {r : ℕ → ℝ}
    {q L K W : ℝ} (hL : 0 < L) (hW : 0 ≤ W)
    (hwidth : (Real.log K - Real.log L) / Real.log 2 ≤ W)
    (hcenter : ∀ i ∈ lyapunovCountedIndices r q 0 n, L ≤ ‖orbit c (i + 1)‖ ∧ ‖orbit c (i + 1)‖ ≤ K)
    {C : ℕ} (hpack : ∀ s : ℝ, 0 < s → (lyapunovShellIndices c n r q s).card ≤ C) :
    ((lyapunovCountedIndices r q 0 n).card : ℝ) ≤ C * (W + 1) := by
  classical
  let S := lyapunovCountedIndices r q 0 n
  -- Label the dyadic shells starting at the lower radius L.
  let label (i : ℕ) := ⌊Real.logb 2 (‖orbit c (i + 1)‖ / L)⌋₊
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hmap : ∀ i ∈ S, label i ∈ Finset.range (⌊W⌋₊ + 1) := by
    intro i hi
    obtain ⟨hxL, hxK⟩ := hcenter i hi
    have hx : 0 < ‖orbit c (i + 1)‖ := hL.trans_le hxL
    have hK : 0 < K := hx.trans_le hxK
    have hlog : Real.logb 2 (‖orbit c (i + 1)‖ / L) ≤ W := by
      calc
        _ ≤ Real.logb 2 (K / L) :=
          Real.logb_le_logb_of_le htwo (div_pos hx hL) (div_le_div_of_nonneg_right hxK hL.le)
        _ = (Real.log K - Real.log L) / Real.log 2 := by
          rw [Real.logb, Real.log_div hK.ne' hL.ne']
        _ ≤ W := hwidth
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor hlog))
  have hcard : S.card ≤ C * (Finset.range (⌊W⌋₊ + 1)).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := label) hmap C
    intro k _
    let s := L * (2 : ℝ) ^ (k : ℝ)
    have hs : 0 < s := mul_pos hL (Real.rpow_pos_of_pos (by norm_num) _)
    refine (Finset.card_le_card ?_).trans (hpack s hs)
    intro i hi
    obtain ⟨hi, hik⟩ := Finset.mem_filter.mp hi
    have hx0 : 0 < ‖orbit c (i + 1)‖ / L := div_pos (hL.trans_le (hcenter i hi).1) hL
    have hx1 : 1 ≤ ‖orbit c (i + 1)‖ / L := (one_le_div hL).mpr (hcenter i hi).1
    have hlow := Nat.floor_le (Real.logb_nonneg htwo hx1)
    have hupp := Nat.lt_floor_add_one (Real.logb 2 (‖orbit c (i + 1)‖ / L))
    change label i = k at hik
    change (label i : ℝ) ≤ _ at hlow
    change _ < (label i : ℝ) + 1 at hupp
    rw [hik] at hlow hupp
    have hl := (Real.le_logb_iff_rpow_le htwo hx0).mp hlow
    have hu := (Real.logb_lt_iff_lt_rpow htwo hx0).mp hupp
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at hu
    obtain ⟨_, hin, hratio⟩ := mem_lyapunovCountedIndices.mp hi
    apply mem_lyapunovShellIndices.mpr
    refine ⟨hin, hratio, ?_, ?_⟩
    · simpa [s, mul_comm] using (le_div_iff₀ hL).mp hl
    · simpa [s, mul_left_comm, mul_comm] using (div_lt_iff₀ hL).mp hu
  calc
    (S.card : ℝ) ≤ (C : ℝ) * (⌊W⌋₊ + 1) := by
      exact_mod_cast (by simpa only [Finset.card_range] using hcard)
    _ ≤ _ := by gcongr; exact Nat.floor_le hW

private theorem log_radius_sum (r : ℕ → ℝ) {n : ℕ} (hr : ∀ j ≤ n, 0 < r j) :
    ∑ i ∈ Finset.range n, -Real.log (r i / r (i + 1)) = Real.log (r n) - Real.log (r 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun j hj => hr j (by omega)),
      Real.log_div (hr n (by omega)).ne' (hr (n + 1) le_rfl).ne']
    ring

private theorem log_radius_loss {r : ℕ → ℝ} {n : ℕ} (hr : ∀ j ≤ n, 0 < r j)
    {q J B : ℝ} (hq : 0 < q) (hq1 : q < 1) (hJ : 0 ≤ J)
    (hcard : ((lyapunovCountedIndices r q 0 n).card : ℝ) ≤ B)
    (hcost : ∀ i ∈ lyapunovCountedIndices r q 0 n, -Real.log (r i / r (i + 1)) ≤ J) :
    Real.log (r n) - Real.log (r 0) ≤ B * J - (n : ℝ) * Real.log q := by
  classical
  let p (i : ℕ) := r i / r (i + 1) ≤ q
  let S := (Finset.range n).filter p
  let U := (Finset.range n).filter fun i => ¬ p i
  let cost (i : ℕ) := -Real.log (r i / r (i + 1))
  have hS : S = lyapunovCountedIndices r q 0 n := by
    ext i
    simp [S, p, mem_lyapunovCountedIndices]
  have hsumS : ∑ i ∈ S, cost i ≤ B * J := by
    calc
      _ ≤ ∑ _i ∈ S, J := Finset.sum_le_sum fun i hi => hcost i (hS ▸ hi)
      _ = S.card * J := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hS.symm ▸ hcard) hJ
  have hsumU : ∑ i ∈ U, cost i ≤ (n : ℝ) * (-Real.log q) := by
    calc
      _ ≤ ∑ _i ∈ U, -Real.log q := by
        apply Finset.sum_le_sum
        intro i hi
        apply neg_le_neg
        exact Real.log_le_log hq (le_of_not_ge (Finset.mem_filter.mp hi).2)
      _ = U.card * (-Real.log q) := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (neg_nonneg.mpr (Real.log_neg hq hq1).le)
        exact_mod_cast (Finset.card_filter_le (s := Finset.range n) (fun i => ¬ p i)).trans_eq
          (Finset.card_range n)
  rw [← log_radius_sum r hr]
  change ∑ i ∈ Finset.range n, cost i ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) p cost]
  change (∑ i ∈ S, cost i) + (∑ i ∈ U, cost i) ≤ _
  linarith

private theorem log_derivative_lower_bound {c : Parameter} (hc : ¬ Hyperbolic c)
    {A β : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hb : ∀ n : ℕ, 1 ≤ n → ENNReal.ofReal (A * (n : ℝ) ^ (-β)) ≤ closestReturn c n)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n →
      Real.log q - M * ((1 + Real.log (n : ℝ))^2 / (n : ℝ)) ≤
        Real.log ‖orbitDerivative c n‖ / (n : ℝ) := by
  obtain ⟨C, hC⟩ := lyapunovDiskChain_shell_card hq hq1
  let K := 4 * Real.pi / (1 - q)^2
  let P := min 1 (A / 2)
  let J₀ := |Real.log K - Real.log A| + β
  let B₀ := (C : ℝ) * (J₀ / Real.log 2 + 1)
  let E₀ := |Real.log P - Real.log (4 * Real.pi)| + β
  have hK : 0 < K := by dsimp [K]; positivity
  have hP : 0 < P := lt_min zero_lt_one (half_pos hA)
  have hJ₀ : 0 ≤ J₀ := add_nonneg (abs_nonneg _) hβ.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hE₀ : 0 ≤ E₀ := add_nonneg (abs_nonneg _) hβ.le
  refine ⟨B₀ * J₀ + E₀, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  let x := Real.log (n : ℝ)
  have hx : 0 ≤ x := Real.log_nonneg hn1
  let L := A * (n : ℝ) ^ (-β)
  have hL : 0 < L := mul_pos hA (Real.rpow_pos_of_pos hn0 _)
  have hlogL : Real.log L = Real.log A - β * x := by
    rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hn0 _).ne', Real.log_rpow hn0]
    dsimp [x]
    ring
  have horbit (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : L ≤ ‖orbit c i‖ := by
    apply (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp
    exact (hb n hn).trans (Finset.inf_le (Finset.mem_Icc.mpr ⟨hi, hin⟩))
  obtain ⟨r, h, H⟩ := exists_lyapunovDiskChain c.property hn
  let S := lyapunovCountedIndices r q 0 n
  have hratio (i : ℕ) (hi : i ∈ S) :
      L ≤ ‖orbit c (i + 1)‖ ∧ ‖orbit c (i + 1)‖ ≤ K * (r i / r (i + 1)) := by
    obtain ⟨hl, hu⟩ := counted_radius_ratio H hq hq1 hi
    exact ⟨(ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp ((hb n hn).trans hl), hu⟩
  let J := |Real.log K - Real.log A| + β * x
  have hJ : 0 ≤ J := add_nonneg (abs_nonneg _) (mul_nonneg hβ.le hx)
  have hJle : J ≤ J₀ * (1 + x) := by
    dsimp [J, J₀]
    nlinarith [mul_nonneg (abs_nonneg (Real.log K - Real.log A)) hx]
  have hwidth : Real.log K - Real.log L ≤ J := by
    rw [hlogL]
    dsimp [J]
    linarith [le_abs_self (Real.log K - Real.log A)]
  -- The logarithmic width controls both the shell count and each counted loss.
  have hcard : (S.card : ℝ) ≤ (C : ℝ) * (J / Real.log 2 + 1) := by
    apply counted_card_le hL (div_nonneg hJ hlog2.le)
      (div_le_div_of_nonneg_right hwidth hlog2.le) _ (fun _ hs => hC hc H hs)
    intro i hi
    obtain ⟨hl, hu⟩ := hratio i hi
    have ht := (mem_lyapunovCountedIndices.mp hi).2.2
    exact ⟨hl, hu.trans (mul_le_of_le_one_right hK.le (ht.trans hq1.le))⟩
  have hcard' : (S.card : ℝ) ≤ B₀ * (1 + x) := by
    have hdiv := div_le_div_of_nonneg_right hJle hlog2.le
    calc
      _ ≤ (C : ℝ) * (J / Real.log 2 + 1) := hcard
      _ ≤ (C : ℝ) * (J₀ * (1 + x) / Real.log 2 + (1 + x)) := by
        gcongr
        linarith
      _ = _ := by dsimp [B₀]; ring
  have hcost (i : ℕ) (hi : i ∈ S) : -Real.log (r i / r (i + 1)) ≤ J := by
    have hin := (mem_lyapunovCountedIndices.mp hi).2.1
    have ht : 0 < r i / r (i + 1) :=
      div_pos (H.radius_pos i hin.le) (H.radius_pos (i + 1) (by omega))
    obtain ⟨hl, hu⟩ := hratio i hi
    have hh := Real.log_le_log hL (hl.trans hu)
    rw [Real.log_mul hK.ne' ht.ne'] at hh
    linarith
  have hloss := log_radius_loss H.radius_pos hq hq1 hJ hcard' hcost
  have hquad : (B₀ * (1 + x)) * J ≤ (B₀ * J₀) * (1 + x) ^ 2 := by
    calc
      _ ≤ (B₀ * (1 + x)) * (J₀ * (1 + x)) :=
        mul_le_mul_of_nonneg_left hJle (mul_nonneg hB₀ (by linarith))
      _ = _ := by ring
  -- The terminal radius has a polynomial lower bound.
  have hsmall : (n : ℝ) ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hβ.le)
  have hterminal : P * (n : ℝ) ^ (-β) ≤ r n := by
    rw [H.terminal_radius]
    apply le_min
    · exact (mul_le_of_le_one_right hP.le hsmall).trans (min_le_left _ _)
    · calc
        _ ≤ (A / 2) * (n : ℝ) ^ (-β) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hn0.le _)
        _ = L / 2 := by dsimp [L]; ring
        _ ≤ _ := div_le_div_of_nonneg_right (horbit n hn le_rfl) (by norm_num)
  have hlogterminal := Real.log_le_log (mul_pos hP (Real.rpow_pos_of_pos hn0 _)) hterminal
  rw [Real.log_mul hP.ne' (Real.rpow_pos_of_pos hn0 _).ne', Real.log_rpow hn0] at hlogterminal
  change Real.log P + -β * x ≤ Real.log (r n) at hlogterminal
  -- At time zero the inverse derivative is the reciprocal of the orbit derivative.
  have hprod : ‖orbitDerivative c n‖ * ‖deriv (h 0) (orbit c n)‖ = 1 := by
    simpa only [norm_mul, norm_one] using congrArg norm (lyapunovDiskChain_initial_derivative H)
  have hD : 0 < ‖orbitDerivative c n‖ := by
    refine (norm_nonneg _).lt_of_ne ?_
    intro he
    rw [← he, zero_mul] at hprod
    exact zero_ne_one hprod
  have hbound := lyapunovDiskChain_radius_bound c.property H (j := 0) hn
  have hinitial : r 0 / ‖orbitDerivative c n‖ ≤ 4 * Real.pi := by
    have hinv : ‖deriv (h 0) (orbit c n)‖ = 1 / ‖orbitDerivative c n‖ :=
      (eq_div_iff hD.ne').mpr (by simpa only [mul_comm] using hprod)
    rw [hinv, one_div, ← div_eq_mul_inv] at hbound
    exact hbound
  have hloginit := Real.log_le_log (div_pos (H.radius_pos 0 (Nat.zero_le n)) hD) hinitial
  rw [Real.log_div (H.radius_pos 0 (Nat.zero_le n)).ne' hD.ne'] at hloginit
  have herr : Real.log (4 * Real.pi) - Real.log P + β * x ≤ E₀ * (1 + x) ^ 2 := by
    calc
      _ ≤ E₀ * (1 + x) := by
        dsimp [E₀]
        nlinarith [neg_le_abs (Real.log P - Real.log (4 * Real.pi)),
          mul_nonneg (abs_nonneg (Real.log P - Real.log (4 * Real.pi))) hx]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hE₀
        nlinarith
  have hfinal : (n : ℝ) * Real.log q - (B₀ * J₀ + E₀) * (1 + x) ^ 2 ≤ Real.log ‖orbitDerivative c n‖ := by
    linear_combination (norm := ring_nf) hlogterminal + hloginit + hloss + hquad + herr
    exact le_rfl
  apply (le_div_iff₀ hn0).mpr
  convert hfinal using 1
  dsimp [x]
  field_simp

private theorem tendsto_log_error :
    Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ))^2 / (n : ℝ)) atTop (𝓝 0) := by
  have h (k : ℕ) : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ k / (n : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht := ((h 0).add ((h 1).const_mul 2)).add (h 2)
  simp only [zero_add, mul_zero] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [pow_zero, pow_one]
  ring

theorem lower_lyapunov : Specs.YeChenExp.LowerLyapunov.lower_lyapunov_type := by
  intro c hc A β hA hβ hb
  by_contra! h
  obtain ⟨y, hy, hy0⟩ := EReal.exists_between_coe_real h
  have hyneg : y < 0 := EReal.coe_lt_coe_iff.mp hy0
  let q := Real.exp (y / 2)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨M, hM⟩ := log_derivative_lower_bound hc hA hβ hb hq hq1
  have ht : Tendsto (fun n : ℕ => M * ((1 + Real.log (n : ℝ))^2 / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_log_error.const_mul M
  have hsmall := ht.eventually (gt_mem_nhds (show 0 < -y / 2 by linarith))
  have he : ∀ᶠ n : ℕ in atTop, (y : EReal) ≤
      (↑(Real.log ‖orbitDerivative c n‖ / (n : ℝ)) : EReal) := by
    filter_upwards [eventually_ge_atTop 1, hsmall] with n hn hs
    have hl := hM n hn
    have hlogq : Real.log q = y / 2 := Real.log_exp _
    rw [hlogq] at hl
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact hy.not_ge (le_liminf_of_le (by isBoundedDefault) he)

end YeChenExp
