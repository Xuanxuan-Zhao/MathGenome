import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPropagate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHistoryDef
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

namespace YeChenExp

open Function Set Filter Metric
open scoped Topology

private theorem dist_image_lt {f : ℂ → ℂ} {c z : ℂ} {a ε : ℝ}
    (hz : z ∈ ball c a) (hf : ‖f z - z‖ ≤ ε) :
    f z ∈ ball c (a + ε) := by
  rw [← dist_eq_norm] at hf
  exact mem_ball.mpr (by linarith [dist_triangle (f z) z c, mem_ball.mp hz])

/-- The smaller disk is covered by a near-identity branch. For a target
`y`, the modulus of `f - y` is smaller at `y` than on the outer circle,
so the minimum modulus principle supplies an interior preimage. -/
private theorem near_identity_disk_coverage {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball c r)) (hi : InjOn f (ball c r))
    (he : ∀ z ∈ ball c r, ‖f z - z‖ ≤ r / 100) :
    ball c (7 * r / 8) ⊆ f '' ball c r := by
  intro y hy
  have hsmall : closedBall c (15 * r / 16) ⊆ ball c r := by
    intro z hz
    exact mem_ball.mpr (by linarith [mem_closedBall.mp hz])
  have hyc : y ∈ closedBall c (15 * r / 16) := by
    exact mem_closedBall.mpr (by linarith [mem_ball.mp hy])
  have hd : ∀ z ∈ ball c r, DifferentiableAt ℂ (fun w => f w - y) z :=
    fun z hz => (hf z hz).differentiableAt.sub_const y
  have hc : ContinuousOn (fun z => ‖f z - y‖) (closedBall c (15 * r / 16)) :=
    continuous_norm.comp_continuousOn (fun z hz => (hd z (hsmall hz)).continuousAt.continuousWithinAt)
  obtain ⟨z, hz, hmin⟩ := exists_isLocalMin_mem_ball hc hyc (by
    intro w hw
    rw [mem_sphere] at hw
    have hwe := he w (mem_ball.mpr (by linarith : dist w c < r))
    have hye := he y (hsmall hyc)
    simp only [← dist_eq_norm] at hwe hye ⊢
    have ht := dist_triangle w (f w) y
    rw [dist_comm w (f w)] at ht
    linarith [dist_triangle w y c, mem_ball.mp hy])
  have hzB := hsmall (ball_subset_closedBall hz)
  have hdiff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun v => f v - y) w :=
    (show ∀ᶠ w in 𝓝 z, w ∈ ball c r from isOpen_ball.mem_nhds hzB).mono hd
  refine ⟨z, hzB, sub_eq_zero.mp
    ((Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm hdiff hmin).resolve_left ?_)⟩
  intro hconstant
  have hevent : f =ᶠ[𝓝 z] (fun _ => f z) :=
    hconstant.mono (fun w hw => sub_left_inj.mp hw)
  have hall := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball c r).isPreconnected hzB hevent
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty.mpr (show 0 ≤ r / 2 by positivity) :
    (sphere c (r / 2)).Nonempty)
  have hvc := mem_sphere.mp hv
  have hvB : v ∈ ball c r := mem_ball.mpr (by linarith)
  have hcB : c ∈ ball c r := mem_ball_self hr
  have heq : v = c := hi hvB hcB ((hall hvB).trans (hall hcB).symm)
  subst v
  rw [dist_self] at hvc
  linarith

private theorem inverse_on_inner_disk {P : ℂ → ℂ} {branch : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ branch (ball c r))
    (hi : InjOn branch (ball c r))
    (he : ∀ z ∈ ball c r, ‖branch z - z‖ ≤ r / 100)
    (hinv : ∀ z ∈ ball c r, P (branch z) = z) :
    InjOn P (ball c (7 * r / 8)) ∧
      ∀ z ∈ ball c (7 * r / 8), ‖P z - z‖ ≤ r / 100 := by
  have hpre : ∀ z ∈ ball c (7 * r / 8), P z ∈ ball c r ∧ branch (P z) = z := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := near_identity_disk_coverage hr hf hi he hz
    rw [hinv w hw]
    exact ⟨hw, rfl⟩
  refine ⟨?_, ?_⟩
  · intro z hz w hw eq
    rw [← (hpre z hz).2, ← (hpre w hw).2, eq]
  · intro z hz
    calc
      ‖P z - z‖ = ‖branch (P z) - P z‖ := by rw [(hpre z hz).2, norm_sub_rev]
      _ ≤ r / 100 := he _ (hpre z hz).1

/-- Propagation of a second lag (Lemma 3.3). -/
theorem propagate_second_lag : Specs.YeChenExp.CPropagate.propagate_second_lag_type := by
  intro P c r I D h B hB hD hshift hh hI hcloseH hcloseD
  obtain ⟨_, _, hr, ⟨huniv, hcoh⟩, hzero⟩ := hB
  have hana : ∀ j ≤ I + D, AnalyticOnNhd ℂ (B j) (ball c r) := by
    intro j hj
    exact (show DifferentiableOn ℂ (B j) (ball c r) from
      fun z hz => ((huniv j hj).1.2 z hz).differentiableWithinAt).analyticOnNhd isOpen_ball
  have hproj (j k : ℕ) (hj : j ≤ I + D) (hk : k ≤ j) {z : ℂ} (hz : z ∈ ball c r) :
      P^[j - k] (B j z) = B k z := hcoh j hj k hk hz
  have hleft (j : ℕ) (hj : j ≤ I + D) (z : ℂ) (hz : z ∈ ball c r) :
      P^[j] (B j z) = z := by
    simpa only [Nat.sub_zero, id_eq] using (hproj j 0 hj (Nat.zero_le _) hz).trans (hzero hz)
  have hmoves {n : ℕ} (hn : ∀ z ∈ ball c r, ‖B n z - z‖ ≤ r / 100)
      {a b : ℝ} (ha : a ≤ r) (hab : a + r / 100 ≤ b) : MapsTo (B n) (ball c a) (ball c b) :=
    fun _ hz => ball_subset_ball hab (dist_image_lt hz (hn _ (ball_subset_ball ha hz)))
  have hDlarge : MapsTo (B D) (ball c (7 * r / 8)) (ball c r) :=
    hmoves hcloseD (by linarith) (by linarith)
  have hHhalf : MapsTo (B h) (ball c (r / 2)) (ball c r) :=
    hmoves hcloseH (by linarith) (by linarith)
  have half_inner : ball c (r / 2) ⊆ ball c (7 * r / 8) := ball_subset_ball (by linarith)
  have half_full : ball c (r / 2) ⊆ ball c r := ball_subset_ball (by linarith)
  have extend {f g : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
      (hf : AnalyticOnNhd ℂ f (ball c s)) (hg : AnalyticOnNhd ℂ g (ball c s))
      (heq : f =ᶠ[𝓝 c] g) : EqOn f g (ball c s) :=
    hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball c s).isPreconnected
      (mem_ball_self hs) heq
  have hwiden (j : ℕ) (hj : j ≤ I) :
      EqOn (B (j + D)) (B j ∘ B D) (ball c (7 * r / 8)) :=
    extend (by positivity) ((hana (j + D) (by omega)).mono (ball_subset_ball (by linarith)))
      (fun z hz => (hana j (by omega) _ (hDlarge hz)).comp
        (hana D (by omega) z (ball_subset_ball (by linarith) hz))) (hshift j hj)
  obtain ⟨injH, invH⟩ := inverse_on_inner_disk hr (hana h (by omega))
    (huniv h (by omega)).2 hcloseH (hleft h (by omega))
  obtain ⟨injD, invD⟩ := inverse_on_inner_disk hr (hana D (by omega))
    (huniv D (by omega)).2 hcloseD (hleft D (by omega))
  have hcomm : ∀ z ∈ ball c (r / 2), B h (B D z) = B D (B h z) := by
    intro z hz
    have hH : B h z ∈ ball c (r / 2 + r / 100) :=
      dist_image_lt hz (hcloseH z (half_full hz))
    have hD' : B D z ∈ ball c (r / 2 + r / 100) :=
      dist_image_lt hz (hcloseD z (half_full hz))
    have hs : ball c (r / 2 + r / 100) ⊆ ball c r := ball_subset_ball (by linarith)
    have ht : ball c (r / 2 + r / 100 + r / 100) ⊆ ball c (3 * r / 4) :=
      ball_subset_ball (by linarith)
    have hHD := ht (dist_image_lt hD' (hcloseH _ (hs hD')))
    have hDH := ht (dist_image_lt hH (hcloseD _ (hs hH)))
    have hsub : ball c (3 * r / 4) ⊆ ball c (7 * r / 8) := ball_subset_ball (by linarith)
    have hmap : MapsTo (P^[h]) (ball c (3 * r / 4)) (ball c (7 * r / 8)) := by
      intro w hw
      exact ball_subset_ball (by linarith) (dist_image_lt hw (invH _ (hsub hw)))
    have hinj : InjOn (P^[D + h]) (ball c (3 * r / 4)) := by
      rw [iterate_add]
      exact injD.comp (injH.mono hsub) hmap
    apply hinj hHD hDH
    calc
      P^[D + h] (B h (B D z)) = z := by
        rw [iterate_add_apply, hleft h (by omega) _ (hs hD'), hleft D (by omega) _ (half_full hz)]
      _ = P^[D + h] (B D (B h z)) := by
        rw [Nat.add_comm D h, iterate_add_apply, hleft D (by omega) _ (hs hH),
          hleft h (by omega) _ (half_full hz)]
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    change EqOn (B (j + h)) (B j ∘ B h) (ball c (r / 2))
    by_cases hjD : j ≤ D
    · intro z hz
      have heq : B (h + D) z = B D (B h z) :=
        (hwiden h hI (half_inner hz)).trans (hcomm z hz)
      have hidx : h + D - (j + h) = D - j := by omega
      change B (j + h) z = B j (B h z)
      calc
        B (j + h) z = P^[D - j] (B (h + D) z) := by
          rw [← hidx]
          exact (hproj (h + D) (j + h) (by omega) (by omega) (half_full hz)).symm
        _ = P^[D - j] (B D (B h z)) := congrArg _ heq
        _ = B j (B h z) := hproj D j (by omega) hjD (hHhalf hz)
    · apply extend (by positivity)
        ((hana (j + h) (by omega)).mono half_full)
        (fun z hz => (hana j (by omega) _ (hHhalf hz)).comp (hana h (by omega) z (half_full hz)))
      have quarter_half : ball c (r / 4) ⊆ ball c (r / 2) := ball_subset_ball (by linarith)
      have hdquarter : MapsTo (B D) (ball c (r / 4)) (ball c (r / 2)) :=
        hmoves hcloseD (by linarith) (by linarith)
      have hnear : ∀ᶠ z in 𝓝 c, z ∈ ball c (r / 4) := ball_mem_nhds c (by positivity)
      refine hnear.mono ?_
      intro z hz
      change B (j + h) z = B j (B h z)
      have hzhalf := quarter_half hz
      have hidx : j - D + h + D = j + h := by omega
      have hjidx : j - D + D = j := by omega
      calc
        B (j + h) z = B (j - D + h) (B D z) := by
          rw [← hidx]
          exact hwiden _ (by omega) (half_inner hzhalf)
        _ = B (j - D) (B h (B D z)) := ih (j - D) (by omega) (by omega) (hdquarter hz)
        _ = B (j - D) (B D (B h z)) := congrArg (B (j - D)) (hcomm z hzhalf)
        _ = B j (B h z) := by
          have hhquarter : MapsTo (B h) (ball c (r / 4)) (ball c (r / 2)) :=
            hmoves hcloseH (by linarith) (by linarith)
          exact (hwiden (j - D) (by omega) (half_inner (hhquarter hz))).symm.trans
            (congrFun (congrArg B hjidx) _)

end YeChenExp
