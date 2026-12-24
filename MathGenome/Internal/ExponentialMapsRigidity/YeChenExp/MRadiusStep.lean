import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MInverseRadius
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section

open Set Function Filter Metric Topology
open scoped ENNReal

namespace YeChenExp

private theorem local_iterate_inverse {c : ℂ} (hc : c ≠ 0) (j : ℕ) (x : ℂ) :
    ∃ (U V : Set ℂ) (g : ℂ → ℂ), x ∈ U ∧ (f c)^[j] x ∈ V ∧
      D12Complex.BiholomorphicPair U V ((f c)^[j]) g := by
  have hf := iterate_conformal hc j
  obtain ⟨U, V, g, hx, hy, _, hp, _, _⟩ :=
    D12Complex.LocalHolomorphicInverse.local_holomorphic_inverse univ ((f c)^[j]) x
      hf.1 (mem_univ x) (hf.2 x (mem_univ x))
  exact ⟨U, V, g, hx, hy, hp⟩

private theorem ofReal_le_inverseRadius {c : ℂ} {j : ℕ} {x : ℂ} {r : ℝ}
    {g : ℂ → ℂ} (hr : 0 < r) (hg : IsMarkedInverseBranch c j x r g) :
    ENNReal.ofReal r ≤ inverseRadius c j x :=
  le_sSup ⟨r, ⟨hr, g, hg⟩, rfl⟩

/-- Every iterate has a marked inverse on a disk of positive radius. -/
theorem truncatedInverseRadius_pos {c : ℂ} (hc : c ≠ 0) (j : ℕ) (x : ℂ) :
    0 < truncatedInverseRadius c j x := by
  obtain ⟨U, V, g, hx, hy, _, hg, _, _, hl, hr⟩ := local_iterate_inverse hc j x
  obtain ⟨r, hrpos, hsub⟩ := Metric.mem_nhds_iff.mp (hg.1.mem_nhds hy)
  have hb : IsMarkedInverseBranch c j x r g :=
    ⟨⟨⟨isOpen_ball, fun _ hz => hg.2 _ (hsub hz)⟩,
      (hr.injOn).mono hsub⟩, fun _ hz => hr (hsub hz), hl hx⟩
  exact lt_min (by simp) ((ENNReal.ofReal_pos.mpr hrpos).trans_le (ofReal_le_inverseRadius hrpos hb))

theorem truncatedInverseRadius_zero (c x : ℂ) : truncatedInverseRadius c 0 x = 1 := by
  have hb : IsMarkedInverseBranch c 0 x 1 id :=
    ⟨⟨⟨isOpen_ball, fun z _ => differentiableAt_id⟩, injective_id.injOn⟩,
      fun z _ => rfl, rfl⟩
  exact min_eq_left (by simpa using ofReal_le_inverseRadius zero_lt_one hb)

/-- Marked inverse branches coincide throughout the intersection of their disks. -/
theorem markedInverseBranch_eqOn {c : ℂ} (hc : c ≠ 0)
    {j : ℕ} {x : ℂ} {r t : ℝ} {g h : ℂ → ℂ}
    (hg : IsMarkedInverseBranch c j x r g) (hh : IsMarkedInverseBranch c j x t h) :
    EqOn g h (disk ((f c)^[j] x) (min r t)) := by
  let y := (f c)^[j] x
  let W := ball y (min r t)
  by_cases hp : 0 < min r t
  · have hy : y ∈ W := mem_ball_self hp
    have hWr : W ⊆ ball y r := ball_subset_ball (min_le_left _ _)
    have hWt : W ⊆ ball y t := ball_subset_ball (min_le_right _ _)
    have hgd : DifferentiableOn ℂ g W := fun z hz =>
      (hg.1.1.2 z (hWr hz)).differentiableWithinAt
    have hhd : DifferentiableOn ℂ h W := fun z hz =>
      (hh.1.1.2 z (hWt hz)).differentiableWithinAt
    obtain ⟨U, V, k, hxU, _, hF, _, _, _, hk, _⟩ := local_iterate_inverse hc j x
    have hgU : ∀ᶠ z in 𝓝 y, g z ∈ U :=
      (hg.1.1.2 y (hWr hy)).continuousAt.eventually_mem (hF.1.mem_nhds (hg.2.2.symm ▸ hxU))
    have hhU : ∀ᶠ z in 𝓝 y, h z ∈ U :=
      (hh.1.1.2 y (hWt hy)).continuousAt.eventually_mem (hF.1.mem_nhds (hh.2.2.symm ▸ hxU))
    have he : g =ᶠ[𝓝 y] h := by
      filter_upwards [isOpen_ball.mem_nhds hy, hgU, hhU] with z hz hgz hhz
      apply hk.injOn hgz hhz
      exact (hg.2.1 (hWr hz)).trans (hh.2.1 (hWt hz)).symm
    exact (hgd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hhd.analyticOnNhd isOpen_ball) isPreconnected_ball hy he
  · intro z hz
    exact False.elim (hp ((dist_nonneg (x := z) (y := y)).trans_lt hz))

private theorem truncatedInverseRadius_ne_top (c : ℂ) (j : ℕ) (x : ℂ) :
    truncatedInverseRadius c j x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)

private theorem exists_branch_past_distance {c : ℂ} {j : ℕ} {x z : ℂ}
    (hz : z ∈ disk ((f c)^[j] x) (truncatedInverseRadius c j x).toReal) :
    ∃ (r : ℝ) (g : ℂ → ℂ), z ∈ disk ((f c)^[j] x) r ∧ IsMarkedInverseBranch c j x r g := by
  have hlt := ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr hz
  rw [ENNReal.ofReal_toReal (truncatedInverseRadius_ne_top c j x)] at hlt
  have hsup : ENNReal.ofReal (dist z ((f c)^[j] x)) < inverseRadius c j x :=
    hlt.trans_le (min_le_right _ _)
  obtain ⟨_, ⟨r, ⟨hr, g, hg⟩, rfl⟩, h⟩ := lt_sSup_iff.mp hsup
  exact ⟨r, g, (ENNReal.ofReal_lt_ofReal_iff hr).mp h, hg⟩

/-- The local marked branches assemble into one branch on the capped disk. -/
theorem exists_markedInverseBranch_truncatedInverseRadius {c : ℂ} (hc : c ≠ 0)
    (j : ℕ) (x : ℂ) :
    ∃ g, IsMarkedInverseBranch c j x (truncatedInverseRadius c j x).toReal g := by
  classical
  let y := (f c)^[j] x
  let W := disk y (truncatedInverseRadius c j x).toReal
  choose r g hg using (fun z (hz : z ∈ W) => exists_branch_past_distance hz)
  let G (z : ℂ) : ℂ := if hz : z ∈ W then g z hz z else 0
  have hG {s : ℝ} {k : ℂ → ℂ} (hk : IsMarkedInverseBranch c j x s k) :
      EqOn G k (W ∩ ball y s) := by
    rintro z ⟨hz, hzs⟩
    simp only [G, dite_eq_left hz]
    apply markedInverseBranch_eqOn hc (hg z hz).2 hk
    exact lt_min (show dist z y < r z hz from (hg z hz).1)
      (show dist z y < s from hzs)
  have hright : RightInvOn G ((f c)^[j]) W := by
    intro z hz
    rw [hG (hg z hz).2 ⟨hz, (hg z hz).1⟩]
    exact (hg z hz).2.2.1 (hg z hz).1
  refine ⟨G, ⟨⟨isOpen_ball, ?_⟩, hright.injOn⟩, hright, ?_⟩
  · intro z hz
    apply ((hg z hz).2.1.1.2 z (hg z hz).1).congr_of_eventuallyEq
    exact (hG (hg z hz).2).eventuallyEq_of_mem
      ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hz, (hg z hz).1⟩)
  · have hy : y ∈ W := mem_ball_self
      (ENNReal.toReal_pos (truncatedInverseRadius_pos hc j x).ne' (truncatedInverseRadius_ne_top c j x))
    rw [hG (hg y hy).2 ⟨hy, (hg y hy).1⟩]
    exact (hg y hy).2.2.2

private theorem f_injOn_unit_ball {c : ℂ} (hc : c ≠ 0) (y : ℂ) :
    InjOn (f c) (ball y 1) := by
  intro z hz w hw h
  have hz' : |(z - y).im| < 1 := (Complex.abs_im_le_norm _).trans_lt (by simpa [mem_ball, dist_eq_norm] using hz)
  have hw' : |(w - y).im| < 1 := (Complex.abs_im_le_norm _).trans_lt (by simpa [mem_ball, dist_eq_norm] using hw)
  have he : Complex.exp (z - y) = Complex.exp (w - y) := by
    have he' : Complex.exp z = Complex.exp w := mul_left_cancel₀ hc h
    simp only [Complex.exp_sub, he']
  have heq := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by linarith [Real.pi_gt_three, (abs_lt.mp hz').1])
    (by linarith [Real.pi_gt_three, (abs_lt.mp hz').2])
    (by linarith [Real.pi_gt_three, (abs_lt.mp hw').1])
    (by linarith [Real.pi_gt_three, (abs_lt.mp hw').2]) he
  exact sub_left_injective heq

private theorem dist_f_le {c y z : ℂ} {M : ℝ} (hy : ‖y‖ ≤ M)
    (hz : dist z y ≤ 1) :
    dist (f c z) (f c y) ≤ (2 * (‖c‖ * Real.exp M)) * dist z y := by
  have hdiff : f c z - f c y = f c y * (Complex.exp (z - y) - 1) := by
    have he : Complex.exp z = Complex.exp (z - y) * Complex.exp y := by
      rw [← Complex.exp_add, sub_add_cancel]
    simp only [f, he]
    ring
  have hf : ‖f c y‖ ≤ ‖c‖ * Real.exp M := by
    rw [f, norm_mul, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((Complex.re_le_norm y).trans hy))
      (norm_nonneg _)
  have he := Complex.norm_exp_sub_one_le (x := z - y) (by simpa only [dist_eq_norm] using hz)
  calc
    dist (f c z) (f c y) = ‖f c y‖ * ‖Complex.exp (z - y) - 1‖ := by
      rw [dist_eq_norm, hdiff, norm_mul]
    _ ≤ ‖f c y‖ * (2 * dist z y) := by
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ (2 * (‖c‖ * Real.exp M)) * dist z y := by
      calc
        _ = (2 * ‖f c y‖) * dist z y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hf (by norm_num)) dist_nonneg

/-- A bounded orbit mark gives a uniform comparison of consecutive inverse radii. -/
theorem truncatedInverseRadius_step {c : ℂ} (hc : c ≠ 0) (M : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : ℕ) (x : ℂ), ‖(f c)^[j] x‖ ≤ M →
      truncatedInverseRadius c (j + 1) x ≤ ENNReal.ofReal C * truncatedInverseRadius c j x := by
  let K := 2 * (‖c‖ * Real.exp M)
  let C := max 1 K
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C, hC, ?_⟩
  intro j x hx
  let y := (f c)^[j] x
  let S := truncatedInverseRadius c (j + 1) x
  let s := S.toReal
  have hS : S ≠ ⊤ := truncatedInverseRadius_ne_top c (j + 1) x
  have hs : 0 < s := ENNReal.toReal_pos (truncatedInverseRadius_pos hc (j + 1) x).ne' hS
  have hs1 : s ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (show S ≤ 1 from min_le_left _ _)
  let r := s / C
  have hr : 0 < r := div_pos hs hCpos
  have hr1 : r ≤ 1 := (div_le_iff₀ hCpos).mpr (by simpa using hs1.trans hC)
  obtain ⟨g, hg⟩ := exists_markedInverseBranch_truncatedInverseRadius hc (j + 1) x
  have hnext : (f c)^[j + 1] x = f c y := iterate_succ_apply' _ _ _
  have hm : MapsTo (f c) (ball y r) (disk ((f c)^[j + 1] x) s) := by
    intro z hz
    change dist z y < r at hz
    change dist (f c z) ((f c)^[j + 1] x) < s
    rw [hnext]
    calc
      _ ≤ K * dist z y := dist_f_le hx (hz.le.trans hr1)
      _ ≤ C * dist z y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
      _ < s := by linarith [(lt_div_iff₀ hCpos).mp hz]
  have hmark : (g ∘ f c) y = x := by
    change g (f c y) = x
    rw [← hnext]
    exact hg.2.2
  have hhol : ∀ z ∈ ball y r, DifferentiableAt ℂ (g ∘ f c) z :=
    fun z hz => (hg.1.1.2 _ (hm hz)).comp z (hasDerivAt_f c z).differentiableAt
  -- The postcomposed branch and the identity lift the same map through f.
  have hright : RightInvOn (g ∘ f c) ((f c)^[j]) (ball y r) := by
    let k := (f c)^[j] ∘ g ∘ f c
    have hF : Continuous ((f c)^[j]) :=
      continuous_iff_continuousAt.mpr fun z => (hasDerivAt_iterate c j z).continuousAt
    have hk : ContinuousOn k (ball y r) :=
      hF.comp_continuousOn fun z hz => (hhol z hz).continuousAt.continuousWithinAt
    have hfk : EqOn (f c ∘ k) (f c) (ball y r) := by
      intro z hz
      change f c ((f c)^[j] (g (f c z))) = f c z
      rw [← iterate_succ_apply' (f c) j (g (f c z))]
      exact hg.2.1 (hm hz)
    exact Cover.lift_unique (f_universal_cover hc).1 isPreconnected_ball hk
      (mapsTo_univ _ _) continuousOn_id (mapsTo_univ _ _) hfk (fun _ _ => rfl)
      (mem_ball_self hr) (by rw [hmark])
  have hb : IsMarkedInverseBranch c j x r (g ∘ f c) := by
    exact ⟨⟨⟨isOpen_ball, hhol⟩,
      hg.1.2.comp ((f_injOn_unit_ball hc y).mono (ball_subset_ball hr1)) hm⟩, hright, hmark⟩
  have hle : ENNReal.ofReal r ≤ truncatedInverseRadius c j x :=
    le_min (by simpa using ENNReal.ofReal_le_ofReal hr1) (ofReal_le_inverseRadius hr hb)
  calc
    S = ENNReal.ofReal (C * r) := by
      rw [mul_comm, div_mul_cancel₀ s hCpos.ne', ENNReal.ofReal_toReal hS]
    _ = ENNReal.ofReal C * ENNReal.ofReal r := ENNReal.ofReal_mul hCpos.le
    _ ≤ _ := by gcongr

end YeChenExp
