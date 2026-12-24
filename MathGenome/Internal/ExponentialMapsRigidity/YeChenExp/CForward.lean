import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CForward
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPropagate
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.MetricSpace.Pseudo.Basic

namespace YeChenExp

open Filter Function Metric Set
open scoped Topology

open private dist_image_lt near_identity_disk_coverage inverse_on_inner_disk
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPropagate

private theorem restrict_history {P : ℂ → ℂ} {c : ℂ} {r s : ℝ} {L : ℕ}
    {B : ℕ → ℂ → ℂ} (H : IsNormalizedInverseHistory P c r L B)
    (hs : 0 < s) (hsr : s ≤ r) :
    IsNormalizedInverseHistory P c s L B := by
  obtain ⟨hd, hn, _, ⟨hu, hc⟩, hzero⟩ := H
  have hsub : ball c s ⊆ ball c r := ball_subset_ball hsr
  exact ⟨hd, hn, hs, ⟨fun j hj => ⟨⟨isOpen_ball, fun z hz => (hu j hj).1.2 z (hsub hz)⟩,
      (hu j hj).2.mono hsub⟩,
    fun j hj k hk => (hc j hj k hk).mono hsub⟩, hzero.mono hsub⟩

/-- Quantitative identification from displacement bounds on the two known maps. -/
private theorem identify_of_close_returns {P : ℂ → ℂ} {c : ℂ} {R δ : ℝ}
    {I D h : ℕ} {B : ℕ → ℂ → ℂ}
    (H : IsNormalizedInverseHistory P c R (I + D) B)
    (hshift : ∀ j ≤ I, B (j + D) =ᶠ[𝓝 c] B j ∘ B D)
    (hh : 1 ≤ h) (hD : h ≤ D) (hI : h ≤ I) (he : δ ≤ R / 400)
    (hcloseD : ∀ z ∈ ball c R, ‖B D z - z‖ ≤ δ)
    (hcloseQ : ∀ z ∈ ball c R, ‖P^[h] z - z‖ ≤ δ) :
    LeftInvOn (B h) (P^[h]) (ball c (R / 4)) ∧
    RightInvOn (B h) (P^[h]) (ball c (R / 4)) ∧
    (∀ z ∈ ball c (R / 4), ‖B h z - z‖ ≤ δ) ∧
    ∀ j ≤ I + D - h,
      EqOn (B (j + h)) (B j ∘ B h) (ball c ((R / 4) / 2)) := by
  obtain ⟨hP, hnonconst, hR, ⟨hu, hc⟩, hzero⟩ := H
  have hDinv : ∀ z ∈ ball c R, P^[D] (B D z) = z := by
    intro z hz
    simpa only [Nat.sub_zero, comp_apply, id_eq] using
      (hc D (by omega) 0 (Nat.zero_le _) hz).trans (hzero hz)
  have hDproj : ∀ z ∈ ball c R, P^[D - h] (B D z) = B h z :=
    fun _ hz => hc D (by omega) h hD hz
  have hanaD : AnalyticOnNhd ℂ (B D) (ball c R) :=
    (show DifferentiableOn ℂ (B D) (ball c R) from
      fun z hz => ((hu D (by omega)).1.2 z hz).differentiableWithinAt).analyticOnNhd isOpen_ball
  obtain ⟨hinjD, _⟩ := inverse_on_inner_disk hR hanaD (hu D (by omega)).2
    (fun z hz => (hcloseD z hz).trans (by linarith)) hDinv
  have half_full : ball c (R / 2) ⊆ ball c R := ball_subset_ball (by linarith)
  have quarter_half : ball c (R / 4) ⊆ ball c (R / 2) := ball_subset_ball (by linarith)
  have moves {a b : ℝ} {f : ℂ → ℂ}
      (hf : ∀ z ∈ ball c R, ‖f z - z‖ ≤ δ) (ha : a ≤ R) (hab : a + δ ≤ b) :
      MapsTo f (ball c a) (ball c b) :=
    fun _ hz => ball_subset_ball hab (dist_image_lt hz (hf _ (ball_subset_ball ha hz)))
  have hleft : LeftInvOn (B h) (P^[h]) (ball c (R / 2)) := by
    intro z hz
    have hzD := moves hcloseD (a := R / 2) (b := 3 * R / 4) (by linarith) (by linarith) hz
    have hzQ := moves hcloseQ (a := R / 2) (b := 3 * R / 4) (by linarith) (by linarith) hz
    have hcomm : P^[h] (B D z) = B D (P^[h] z) := by
      apply hinjD (moves hcloseQ (by linarith) (by linarith) hzD)
        (moves hcloseD (by linarith) (by linarith) hzQ)
      rw [hDinv _ (ball_subset_ball (by linarith) hzQ)]
      rw [← iterate_add_apply, Nat.add_comm D h, iterate_add_apply, hDinv _ (half_full hz)]
    change B h (P^[h] z) = z
    rw [← hDproj _ (ball_subset_ball (by linarith) hzQ), ← hcomm,
      ← iterate_add_apply, Nat.sub_add_cancel hD, hDinv _ (half_full hz)]
  have hanaQ : AnalyticOnNhd ℂ (P^[h]) (ball c (R / 2)) :=
    (hP.iterate h).differentiableOn.analyticOnNhd isOpen_ball
  have hpre := near_identity_disk_coverage (show 0 < R / 2 by positivity) hanaQ hleft.injOn
    (fun z hz => (hcloseQ z (half_full hz)).trans (by linarith))
  have hidentify (z : ℂ) (hz : z ∈ ball c (R / 4)) :
      P^[h] (B h z) = z ∧ ‖B h z - z‖ ≤ δ := by
    obtain ⟨w, hw, rfl⟩ := hpre (ball_subset_ball (by linarith) hz)
    rw [hleft hw]
    exact ⟨rfl, by simpa only [norm_sub_rev] using hcloseQ w (half_full hw)⟩
  refine ⟨fun _ hz => hleft (quarter_half hz), fun z hz => (hidentify z hz).1,
    fun z hz => (hidentify z hz).2, ?_⟩
  have hH : IsNormalizedInverseHistory P c (R / 4) (I + D) B :=
    restrict_history ⟨hP, hnonconst, hR, ⟨hu, hc⟩, hzero⟩ (by positivity) (by linarith)
  exact propagate_second_lag P c (R / 4) I D h B hH (by omega) hshift hh hI
    (fun z hz => (hidentify z hz).2.trans (by linarith))
    (fun z hz => (hcloseD z (half_full (quarter_half hz))).trans (by linarith))

private theorem rescale_norm {r : ℝ} (hr : 0 < r) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    ‖(f (c + (r : ℂ) * z) - c) / (r : ℂ) - z‖ =
      ‖f (c + (r : ℂ) * z) - (c + (r : ℂ) * z)‖ / r := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [div_sub' hr', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [sub_sub]

private theorem unscale_norm {r : ℝ} (hr : 0 < r) (c z : ℂ) :
    ‖(z - c) / (r : ℂ)‖ = ‖z - c‖ / r := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

/-- A holomorphic forward return tending to the identity singles out the
history's inverse branch at the same lag. -/
theorem identify_forward_return : Specs.YeChenExp.CForward.identify_forward_return_type := by
  intro ι l P c r I D h B
  dsimp only
  intro hdata hlimD hlimQ
  have htest : closedBall (0 : ℂ) (1 / 2) ⊆ Specs.YeChenExp.Base.unitDisk :=
    closedBall_subset_ball (by norm_num)
  have hbounds (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l, IsNormalizedInverseHistory (P i) (c i) (r i) (I i + D i) (B i) ∧
        (∀ j ≤ I i, B i (j + D i) =ᶠ[𝓝 (c i)] B i j ∘ B i (D i)) ∧
        1 ≤ h i ∧ h i ≤ D i ∧ h i ≤ I i ∧
        (∀ z ∈ ball (c i) (r i / 2), ‖B i (D i) z - z‖ ≤ ε * r i) ∧
        (∀ z ∈ ball (c i) (r i / 2), ‖(P i)^[h i] z - z‖ ≤ ε * r i) := by
    have hCD := Metric.tendstoUniformlyOn_iff.mp
      (hlimD (isCompact_closedBall _ _) htest).2 ε hε
    have hCQ := Metric.tendstoUniformlyOn_iff.mp
      (hlimQ (isCompact_closedBall _ _) htest).2 ε hε
    filter_upwards [hdata, hCD, hCQ] with i hi hd hq
    obtain ⟨hH, hLag, hh, hD, hI⟩ := hi
    have hr : 0 < r i := hH.2.2.1
    have hcpx : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have transfer (f : ℂ → ℂ)
        (hf : ∀ v ∈ closedBall (0 : ℂ) (1 / 2),
          dist (id v) ((f (c i + (r i : ℂ) * v) - c i) / (r i : ℂ)) < ε) :
        ∀ z ∈ ball (c i) (r i / 2), ‖f z - z‖ ≤ ε * r i := by
      intro z hz
      let w := (z - c i) / (r i : ℂ)
      have hw : w ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall, dist_zero_right, unscale_norm hr]
        rw [mem_ball, dist_eq_norm] at hz
        exact (div_le_iff₀ hr).mpr (by linarith)
      have hwz : c i + (r i : ℂ) * w = z := by
        dsimp [w]
        rw [mul_div_cancel₀ _ hcpx]
        ring
      have hz' := hf w hw
      rw [dist_comm, dist_eq_norm, id_eq, rescale_norm hr, hwz] at hz'
      exact ((div_lt_iff₀ hr).mp hz').le
    exact ⟨hH, hLag, hh, hD, hI, transfer _ hd, transfer _ hq⟩
  have eventual (ε : ℝ) (hε : 0 < ε) (he : ε ≤ 1 / 800) :
      ∀ᶠ i in l, 0 < r i ∧
        LeftInvOn (B i (h i)) ((P i)^[h i]) (ball (c i) (r i / 8)) ∧
        RightInvOn (B i (h i)) ((P i)^[h i]) (ball (c i) (r i / 8)) ∧
        (∀ z ∈ ball (c i) (r i / 8),
          ‖B i (h i) z - z‖ ≤ ε * r i ∧ ‖B i (D i) z - z‖ ≤ ε * r i) ∧
        ∀ j ≤ I i + D i - h i,
          EqOn (B i (j + h i)) (B i j ∘ B i (h i)) (ball (c i) ((r i / 8) / 2)) := by
    filter_upwards [hbounds ε hε] with i hi
    obtain ⟨hH, hLag, hh, hD, hI, hd, hq⟩ := hi
    have hr : 0 < r i := hH.2.2.1
    have hδ : ε * r i ≤ (r i / 2) / 400 := by
      calc
        ε * r i ≤ (1 / 800) * r i := mul_le_mul_of_nonneg_right he hr.le
        _ = (r i / 2) / 400 := by ring
    have hHalf := restrict_history hH (s := r i / 2) (by positivity) (by linarith)
    have hrad : (r i / 2) / 4 = r i / 8 := by ring
    obtain ⟨hl, hv, hj, hp⟩ := hrad ▸ identify_of_close_returns hHalf hLag hh hD hI hδ hd hq
    exact ⟨hr, hl, hv, fun z hz => ⟨hj z hz, hd z (ball_subset_ball (by linarith) hz)⟩, hp⟩
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let η : ℝ := min (ε / 2) (1 / 800)
    filter_upwards [eventual η (lt_min (by positivity) (by norm_num)) (min_le_right _ _)]
      with i hi
    obtain ⟨hr, _, _, hclose, _⟩ := hi
    intro v hv
    have hmem : c i + (r i : ℂ) * v ∈ ball (c i) (r i / 8) := by
      change v ∈ ball 0 (1 / 8) at hv
      rw [mem_ball, dist_zero_right] at hv
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
      simpa only [mul_one_div] using mul_lt_mul_of_pos_left hv hr
    rw [dist_comm, dist_eq_norm, id_eq, rescale_norm hr]
    exact lt_of_le_of_lt ((div_le_iff₀ hr).mpr (hclose _ hmem).1)
      ((min_le_left _ _).trans_lt (by linarith))
  · filter_upwards [eventual (1 / 800) (by norm_num) le_rfl] with i hi
    obtain ⟨_, hl, hv, hclose, hp⟩ := hi
    exact ⟨hl, hv, fun z hz => by
      simpa only [show (1 / 800 : ℝ) * r i = (r i / 8) / 100 by ring] using hclose z hz, hp⟩

end YeChenExp
