import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LyapunovDisks
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Planar
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function Metric D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open private normalized_affine univalent_deriv_ne from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe

abbrev IsLyapunovDiskChain := Specs.YeChenExp.LyapunovDisks.IsLyapunovDiskChain

private theorem univalentOn_ball_mono {g : ℂ → ℂ} {x : ℂ} {s r : ℝ}
    (hg : UnivalentOn (ball x r) g) (hsr : s ≤ r) :
    UnivalentOn (ball x s) g :=
  ⟨⟨isOpen_ball, fun z hz => hg.1.2 z (ball_subset_ball hsr hz)⟩,
    hg.2.mono (ball_subset_ball hsr)⟩

private theorem logarithmicLiftOn_ball {c x p : ℂ} (hc : c ≠ 0) {r : ℝ}
    (hr : 0 < r) {g : ℂ → ℂ} (hg : UnivalentOn (ball x r) g)
    (hzero : 0 ∉ g '' ball x r) (hp : f c p = g x) :
    ∃ L, UnivalentOn (ball x r) L ∧ L x = p ∧ EqOn (f c ∘ L) g (ball x r) := by
  let : ContractibleSpace (↥(ball x r)) := Metric.contractibleSpace_ball hr
  obtain ⟨L, hL, hexp⟩ := exists_holomorphicLog (ball x r)
    ⟨⟨x, mem_ball_self hr⟩, isOpen_ball, (convex_ball x r).isPreconnected⟩ inferInstance
    (fun z => g z / c) ⟨isOpen_ball, fun z hz => (hg.1.2 z hz).div_const c⟩
    (fun z hz => div_ne_zero (fun he => hzero ⟨z, hz, he⟩) hc)
  have hLexp : ∀ z ∈ ball x r, f c (L z) = g z := fun z hz => by
    rw [f, hexp z hz, mul_div_cancel₀ _ hc]
  obtain ⟨k, hk⟩ := (f_eq_iff hc p (L x)).mp (hp.trans (hLexp x (mem_ball_self hr)).symm)
  let shift : ℂ := (k : ℂ) * (2 * Real.pi * Complex.I)
  have heq : EqOn (f c ∘ fun z => L z + shift) g (ball x r) := fun z hz =>
    ((f_eq_iff hc _ _).mpr ⟨k, rfl⟩).trans (hLexp z hz)
  refine ⟨fun z => L z + shift, ⟨⟨isOpen_ball, ?_⟩, ?_⟩, hk.symm, heq⟩
  · exact fun z hz => (hL.2 z hz).add_const shift
  · intro z hz w hw hzw
    exact hg.2 hz hw ((heq hz).symm.trans ((congrArg (f c) hzw).trans (heq hw)))

private theorem cutLyapunovDisk {x : ℂ} {R : ℝ} (hR : 0 < R)
    {g : ℂ → ℂ} (hg : Set.InjOn g (ball x R)) (hgx : g x ≠ 0) :
    ∃ s, 0 < s ∧ s ≤ R ∧ 0 ∉ g '' ball x s ∧
      (0 ∉ g '' ball x R → s = R) ∧
      (0 ∈ g '' ball x R → ∃ z ∈ ball x R, g z = 0 ∧ s = dist z x) := by
  by_cases hz : 0 ∈ g '' ball x R
  · obtain ⟨z, hzR, hgz⟩ := hz
    have hxz : z ≠ x := fun h => hgx (h ▸ hgz)
    refine ⟨dist z x, dist_pos.mpr hxz, (mem_ball.mp hzR).le, ?_,
      fun h => (h ⟨z, hzR, hgz⟩).elim, fun _ => ⟨z, hzR, hgz, rfl⟩⟩
    rintro ⟨w, hws, hgw⟩
    have hwR := ball_subset_ball (mem_ball.mp hzR).le hws
    have : w = z := hg hwR hzR (hgw.trans hgz.symm)
    subst w
    exact (lt_irrefl _) (mem_ball.mp hws)
  · exact ⟨R, hR, le_rfl, hz, fun _ => rfl, fun h => (hz h).elim⟩

theorem exists_lyapunovDiskChain : Specs.YeChenExp.LyapunovDisks.exists_lyapunovDiskChain_type := by
  intro c hc n hn
  have ha : ∀ {j : ℕ}, 0 < j → a c j ≠ 0 := fun hj => iterate_ne_zero hc hj 0
  let x := a c n
  let terminalRadius := min 1 (‖x‖ / 2)
  have hterminal : 0 < terminalRadius :=
    lt_min zero_lt_one (half_pos (norm_pos_iff.mpr (ha hn)))
  let P (k : ℕ) := ∃ (r : ℕ → ℝ) (h : ℕ → ℂ → ℂ),
    r n = terminalRadius ∧ EqOn (h n) id (ball x (r n)) ∧
    (∀ j, k ≤ j → j ≤ n → 0 < r j ∧ UnivalentOn (ball x (r j)) (h j) ∧ h j x = a c j) ∧
    (∀ j, k ≤ j → j < n →
      (0 ∉ h (j + 1) '' ball x (r (j + 1)) → r j = r (j + 1)) ∧
      (0 ∈ h (j + 1) '' ball x (r (j + 1)) →
        ∃ z ∈ ball x (r (j + 1)), h (j + 1) z = 0 ∧ r j = dist z x) ∧
      EqOn (f c ∘ h j) (h (j + 1)) (ball x (r j)))
  have htop : P n := by
    refine ⟨fun _ => terminalRadius, fun _ => id, rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro j hnj hjn
      obtain rfl : j = n := le_antisymm hjn hnj
      exact ⟨hterminal, ⟨⟨isOpen_ball, fun z _ => differentiableAt_id⟩, injOn_id _⟩, rfl⟩
    · intro j hnj hjn
      exact (not_lt_of_ge hnj hjn).elim
  have hstep : ∀ k < n, 0 ≤ k → P (k + 1) → P k := by
    intro k hk _ hnext
    obtain ⟨r, h, hrn, hhn, hmaps, hsteps⟩ := hnext
    obtain ⟨hr, hu, hcenter⟩ := hmaps (k + 1) le_rfl (by omega)
    have hgz : h (k + 1) x ≠ 0 := hcenter ▸ ha (Nat.succ_pos k)
    obtain ⟨s, hs, hsr, hs0, hsame, hcut⟩ := cutLyapunovDisk hr hu.2 hgz
    have hfc : f c (a c k) = h (k + 1) x := by
      rw [hcenter]
      exact (iterate_succ_apply' (f c) k 0).symm
    obtain ⟨L, hL, hLx, heq⟩ :=
      logarithmicLiftOn_ball hc hs (univalentOn_ball_mono hu hsr) hs0 hfc
    refine ⟨update r k s, update h k L, ?_, ?_, ?_, ?_⟩
    · simpa [update_of_ne (Ne.symm hk.ne)] using hrn
    · simpa [update_of_ne (Ne.symm hk.ne)] using hhn
    · intro j hkj hjn
      rcases eq_or_lt_of_le hkj with rfl | hj
      · simpa only [update_self] using And.intro hs (And.intro hL hLx)
      · simpa only [update_of_ne hj.ne'] using hmaps j (by omega) hjn
    · intro j hkj hjn
      have hj' : j + 1 ≠ k := by omega
      rcases eq_or_lt_of_le hkj with rfl | hj
      · simpa only [update_self, update_of_ne hj'] using And.intro hsame (And.intro hcut heq)
      · simpa only [update_of_ne hj.ne', update_of_ne hj'] using hsteps j (by omega) hjn
  obtain ⟨r, h, hr, hh, hmaps, hsteps⟩ := Nat.decreasingInduction' (P := P) hstep (Nat.zero_le n) htop
  refine ⟨r, h, ⟨hr, hh, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun j hj => (hmaps j (Nat.zero_le _) hj).1
  · exact fun j hj => (hmaps j (Nat.zero_le _) hj).2.1
  · exact fun j hj => (hmaps j (Nat.zero_le _) hj).2.2
  · exact fun j hj => (hsteps j (Nat.zero_le _) hj).1
  · exact fun j hj => (hsteps j (Nat.zero_le _) hj).2.1
  · exact fun j hj => (hsteps j (Nat.zero_le _) hj).2.2

theorem lyapunovDiskChain_radius_mono :
    Specs.YeChenExp.LyapunovDisks.lyapunovDiskChain_radius_mono_type := by
  intro c n r h H
  have step : ∀ j < n, r j ≤ r (j + 1) := by
    intro j hj
    by_cases hz : 0 ∈ h (j + 1) '' ball (a c n) (r (j + 1))
    · obtain ⟨z, hz, _, hr⟩ := H.cut_at_zero j hj hz
      rw [hr]
      exact (mem_ball.mp hz).le
    · exact (H.unchanged j hj hz).le
  intro j _ k hk hjk
  change k ≤ n at hk
  induction hjk with
  | refl => exact le_rfl
  | @step k hjk ih => exact (ih (by omega)).trans (step k (by omega))

theorem lyapunovDiskChain_terminal_step :
    Specs.YeChenExp.LyapunovDisks.lyapunovDiskChain_terminal_step_type := by
  intro c n r h H
  apply H.unchanged n (Nat.lt_succ_self n)
  rintro ⟨z, hz, he⟩
  have h0 : z = 0 := (H.terminal_map hz).symm.trans he
  subst z
  have hd := mem_ball.mp hz
  rw [H.terminal_radius, dist_zero_left] at hd
  exact (not_lt_of_ge (min_le_right 1 _ |>.trans (half_le_self (norm_nonneg (a c (n + 1)))))) hd

theorem lyapunovDiskChain_iterate : Specs.YeChenExp.LyapunovDisks.lyapunovDiskChain_iterate_type := by
  intro c n r h H j k hjk hkn z hz
  induction hjk with
  | refl => simp
  | @step k hjk ih =>
    change j ≤ k at hjk
    have hk : k < n := Nat.lt_of_succ_le hkn
    have hsub : ball (a c n) (r j) ⊆ ball (a c n) (r k) :=
      ball_subset_ball (lyapunovDiskChain_radius_mono H
        (show j ∈ Iic n from hjk.trans hk.le) (show k ∈ Iic n from hk.le) hjk)
    rw [comp_apply, show k + 1 - j = (k - j) + 1 by omega, iterate_succ_apply']
    exact (congrArg (f c) (ih hk.le)).trans (H.lift k hk (hsub hz))

theorem lyapunovDiskChain_initial_derivative :
    Specs.YeChenExp.LyapunovDisks.lyapunovDiskChain_initial_derivative_type := by
  intro c n r h H
  have hz : a c n ∈ ball (a c n) (r 0) := mem_ball_self (H.radius_pos 0 (Nat.zero_le _))
  have hsub : ball (a c n) (r 0) ⊆ ball (a c n) (r n) :=
    ball_subset_ball (lyapunovDiskChain_radius_mono H (by simp) (by simp) (Nat.zero_le _))
  have heq : ((f c)^[n] ∘ h 0) =ᶠ[𝓝 (a c n)] id := by
    filter_upwards [isOpen_ball.mem_nhds hz] with z hz'
    have he : ((f c)^[n] ∘ h 0) z = h n z := by
      have he' := lyapunovDiskChain_iterate H 0 n (Nat.zero_le _) le_rfl hz'
      rw [Nat.sub_zero] at he'
      exact he'
    exact he.trans (H.terminal_map (hsub hz'))
  have hout : HasDerivAt ((f c)^[n]) (D c n) (h 0 (a c n)) := by
    have hcenter : h 0 (a c n) = a c 0 := H.center 0 (Nat.zero_le _)
    rw [hcenter, show a c 0 = 0 by rfl]
    exact (hasDerivAt_iterate c n 0).differentiableAt.hasDerivAt
  have hin := ((H.univalent 0 (Nat.zero_le _)).1.2 (a c n) hz).hasDerivAt
  exact ((hout.comp (a c n) hin).congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id _)

/-- Koebe's upper growth estimate in the original coordinates of a disk. -/
theorem koebe_growth_upper_on_ball {g : ℂ → ℂ} {x z : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : UnivalentOn (ball x r) g) (hz : z ∈ ball x r) :
    ‖g z - g x‖ ≤ r * ‖deriv g x‖ * (dist z x / r) / (1 - dist z x / r)^2 := by
  obtain ⟨hnorm, _⟩ := normalized_affine hr hg
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let w := (z - x) / (r : ℂ)
  have hwNorm : ‖w‖ = dist z x / r := by
    simp [w, abs_of_pos hr, dist_eq_norm]
  have hw : w ∈ unitDisk := mem_ball_zero_iff.mpr (by
    rw [hwNorm, div_lt_one hr]
    exact mem_ball.mp hz)
  have hT : x + (r : ℂ) * w = z := by
    rw [show (r : ℂ) * w = z - x by
      rw [mul_comm]
      exact div_mul_cancel₀ (z - x) hrc]
    abel
  have hden : 0 < r * ‖deriv g x‖ :=
    mul_pos hr (norm_pos_iff.mpr (univalent_deriv_ne hr hg (mem_ball_self hr)))
  have hb := (koebe_growth _ hnorm.1 hnorm.2.1 hnorm.2.2 w hw).2
  simp only [hT, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    hwNorm] at hb
  calc
    ‖g z - g x‖ ≤ (dist z x / r / (1 - dist z x / r)^2) * (r * ‖deriv g x‖) :=
      (div_le_iff₀ hden).mp hb
    _ = _ := by ring

private theorem radius_le_pi_of_exp_injective {c x : ℂ} (hc : c ≠ 0) {r : ℝ}
    (hinj : InjOn (f c) (ball x r)) : r ≤ Real.pi := by
  by_contra! hr
  let v : ℂ := (Real.pi : ℂ) * Complex.I
  have hv : ‖v‖ = Real.pi := by simp [v, abs_of_pos Real.pi_pos]
  have hplus : x + v ∈ ball x r := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, hv]
  have hminus : x - v ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, show x - v - x = -v by abel, norm_neg, hv]
    exact hr
  have heq : f c (x + v) = f c (x - v) := by
    apply (f_eq_iff hc _ _).mpr
    refine ⟨1, ?_⟩
    push_cast
    dsimp [v]
    ring
  have hzero : (2 : ℂ) * v = 0 := by linear_combination hinj hplus hminus heq
  have hz := (mul_eq_zero.mp hzero).resolve_left (by norm_num)
  exact Real.pi_pos.ne' (by simpa [hz] using hv.symm)

theorem lyapunovDiskChain_radius_bound :
    Specs.YeChenExp.LyapunovDisks.lyapunovDiskChain_radius_bound_type := by
  intro c n r h hc H j hj
  have hsub := quarter (h j) (a c n) (r j) (H.radius_pos j hj.le) (H.univalent j hj.le)
  have hi : InjOn (f c) (h j '' ball (a c n) (r j)) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ heq
    have hmono := lyapunovDiskChain_radius_mono H (show j ∈ Iic n from hj.le)
      (show j + 1 ∈ Iic n from Nat.succ_le_of_lt hj) (Nat.le_succ j)
    have he : h (j + 1) z = h (j + 1) w :=
      (H.lift j hj hz).symm.trans (heq.trans (H.lift j hj hw))
    rw [(H.univalent (j + 1) (by omega)).2 (ball_subset_ball hmono hz)
      (ball_subset_ball hmono hw) he]
  have hb := radius_le_pi_of_exp_injective hc (hi.mono hsub)
  change r j * ‖deriv (h j) (a c n)‖ ≤ 4 * Real.pi
  linarith

theorem lyapunovDiskChain_counted_step :
    Specs.YeChenExp.LyapunovDisks.lyapunovDiskChain_counted_step_type := by
  intro c n r h hc H j hj q hq hq1 t R ht
  let x := Specs.YeChenExp.Exp.a c n
  have hjs : j + 1 ≤ n := Nat.succ_le_of_lt hj
  have hs := H.radius_pos j hj.le
  have hr := H.radius_pos (j + 1) hjs
  have hu := H.univalent (j + 1) hjs
  have hcenter : h (j + 1) x = Specs.YeChenExp.Exp.a c (j + 1) := H.center (j + 1) hjs
  have hRt : R * t = r j * ‖deriv (h (j + 1)) x‖ := by
    dsimp [R, t, x]
    field_simp
  have hzero : 0 ∈ h (j + 1) '' ball x (r (j + 1)) := by
    by_contra hnz
    have ht1 : t = 1 := by dsimp [t]; rw [H.unchanged j hj hnz, div_self hr.ne']
    linarith
  obtain ⟨z, hz, hfz, hdist⟩ := H.cut_at_zero j hj hzero
  have hgrowth := koebe_growth_upper_on_ball hr hu (show z ∈ ball x (r (j + 1)) from hz)
  rw [hfz, hcenter, zero_sub, norm_neg, ← hdist] at hgrowth
  change ‖Specs.YeChenExp.Exp.a c (j + 1)‖ ≤ R * t / (1 - t)^2 at hgrowth
  have hlower : (1 - q)^2 * ‖Specs.YeChenExp.Exp.a c (j + 1)‖ ≤ R * t := by
    have hsquare : (1 - q)^2 ≤ (1 - t)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hq1.le) (by linarith) 2
    exact (mul_le_mul_of_nonneg_right hsquare (norm_nonneg _)).trans
      (by rw [mul_comm]; exact (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - t))).mp hgrowth)
  have hsmall : UnivalentOn (ball x (r j)) (h (j + 1)) :=
    univalentOn_ball_mono hu (lyapunovDiskChain_radius_mono H (show j ∈ Iic n from hj.le)
      (show j + 1 ∈ Iic n from hjs) (Nat.le_succ j))
  have hquarter := quarter (h (j + 1)) x (r j) hs hsmall
  rw [hcenter, ← hRt] at hquarter
  have hupper : R * t ≤ 4 * ‖Specs.YeChenExp.Exp.a c (j + 1)‖ := by
    by_contra! hh
    have hzball : (0 : ℂ) ∈ ball (Specs.YeChenExp.Exp.a c (j + 1)) (R * t / 4) := by
      rw [mem_ball, dist_zero_left]
      linarith
    obtain ⟨w, hw, hw0⟩ := hquarter hzball
    exact f_ne_zero hc (h j w) ((H.lift j hj hw).trans hw0)
  refine ⟨?_, hlower, hupper, (ball_subset_ball ?_).trans hquarter⟩
  · exact Finset.inf_le (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hjs⟩)
  · linarith

end YeChenExp
