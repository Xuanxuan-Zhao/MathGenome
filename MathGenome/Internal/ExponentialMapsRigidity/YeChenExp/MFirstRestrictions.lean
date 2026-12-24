import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MFirstRestrictions
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MGaps
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Planar
import Mathlib.Analysis.Normed.Module.Connected

open Function Set Metric D12Complex

namespace YeChenExp

private theorem maximal_disk_radius {g : ℂ → ℂ} {R r : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (ball 0 R)) (h0 : r < ‖g 0‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ R ∧
      (∀ v ∈ ball 0 s, r < ‖g v‖) ∧
      (∀ t : ℝ, t ≤ R → (∀ v ∈ ball 0 t, r < ‖g v‖) → t ≤ s) ∧
      (s < R → ∃ v : ℂ, ‖v‖ = s ∧ ‖g v‖ = r) := by
  by_cases hall : ∀ v ∈ ball 0 R, r < ‖g v‖
  · exact ⟨R, hR, le_rfl, hall, fun _ ht _ => ht, fun h => (lt_irrefl _ h).elim⟩
  push Not at hall
  obtain ⟨u, hu, hgu⟩ := hall
  have huR : ‖u‖ < R := mem_ball_zero_iff.mp hu
  let K : Set ℂ := closedBall 0 ‖u‖ ∩ (fun z => ‖g z‖) ⁻¹' Iic r
  have hsub : closedBall (0 : ℂ) ‖u‖ ⊆ ball 0 R := closedBall_subset_ball huR
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) ‖u‖).of_isClosed_subset
      ((hg.norm.mono hsub).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic)
      inter_subset_left
  obtain ⟨v, hv, hvmin⟩ := hK.exists_isMinOn
    ⟨u, mem_closedBall_zero_iff.mpr le_rfl, hgu⟩ continuous_norm.continuousOn
  have hvR : ‖v‖ < R := mem_ball_zero_iff.mp (hsub hv.1)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr (fun he => h0.not_ge (he ▸ hv.2))
  have hgood : MapsTo (fun z => ‖g z‖) (ball 0 ‖v‖) (Ioi r) := by
    intro z hz
    by_contra hbad
    have hzv := mem_ball_zero_iff.mp hz
    exact hzv.not_ge (hvmin ⟨mem_closedBall_zero_iff.mpr
      (hzv.le.trans (mem_closedBall_zero_iff.mp hv.1)), le_of_not_gt (show ¬ r < ‖g z‖ from hbad)⟩)
  refine ⟨‖v‖, hvpos, hvR.le, hgood, ?_, fun _ => ⟨v, rfl, ?_⟩⟩
  · intro t _ ht
    by_contra! h
    exact (ht v (mem_ball_zero_iff.mpr h)).not_ge hv.2
  · have hc : ContinuousOn (fun z => ‖g z‖) (closure (ball 0 ‖v‖)) := by
      rw [closure_ball _ hvpos.ne']
      exact hg.norm.mono (closedBall_subset_ball hvR)
    have hcl := hgood.closure_of_continuousOn hc
    rw [closure_ball _ hvpos.ne', closure_Ioi] at hcl
    exact le_antisymm hv.2 (hcl (mem_closedBall_zero_iff.mpr le_rfl))

private theorem lift_on_disk {c y : ℂ} {R : ℝ} {G : ℂ → ℂ}
    (hc : c ≠ 0) (hR : 0 < R) (hG : UnivalentOn (ball 0 R) G)
    (hne : ∀ v ∈ ball 0 R, G v ≠ 0) (hy : f c y = G 0) :
    ∃ L : ℂ → ℂ, UnivalentOn (ball 0 R) L ∧ L 0 = y ∧
      ∀ v ∈ ball 0 R, f c (L v) = G v := by
  have hdom : IsDomain (ball (0 : ℂ) R) :=
    ⟨nonempty_ball.mpr hR, isOpen_ball, (convex_ball (0 : ℂ) R).isPreconnected⟩
  let : ContractibleSpace (ball (0 : ℂ) R) := Metric.contractibleSpace_ball hR
  obtain ⟨L, hL, hEq⟩ := exists_holomorphicLog (ball 0 R) hdom inferInstance
    (fun z => G z / c) ⟨isOpen_ball, fun z hz => (hG.1.2 z hz).div_const c⟩
    (fun z hz => div_ne_zero (hne z hz) hc)
  have hFL : ∀ z ∈ ball 0 R, f c (L z) = G z := by
    intro z hz
    rw [f, hEq z hz, mul_comm, div_mul_cancel₀ _ hc]
  obtain ⟨k, hk⟩ := (f_eq_iff hc y (L 0)).mp (hy.trans (hFL 0 (mem_ball_self hR)).symm)
  let L' : ℂ → ℂ := fun z => L z + (k : ℂ) * (2 * Real.pi * Complex.I)
  have hFL' : ∀ z ∈ ball 0 R, f c (L' z) = G z := fun z hz =>
    ((f_eq_iff hc (L' z) (L z)).mpr ⟨k, rfl⟩).trans (hFL z hz)
  refine ⟨L', ⟨⟨isOpen_ball, fun z hz => (hL.2 z hz).add_const _⟩, ?_⟩, hk.symm, hFL'⟩
  intro z hz v hv he
  exact hG.2 hz hv ((hFL' z hz).symm.trans ((congrArg (f c) he).trans (hFL' v hv)))

private structure DiskRestriction (r R s : ℝ) (G : ℂ → ℂ) (y : ℂ) : Prop where
  pos : 0 < s
  le : s ≤ R
  univalent : UnivalentOn (ball 0 R) G
  center : G 0 = y
  outside : ∀ v ∈ ball 0 s, r < ‖G v‖
  maximal : ∀ t : ℝ, t ≤ R → (∀ v ∈ ball 0 t, r < ‖G v‖) → t ≤ s
  hit : s < R → ∃ v : ℂ, ‖v‖ = s ∧ ‖G v‖ = r

private theorem exists_diskRestriction {r R : ℝ} {G : ℂ → ℂ} {y : ℂ}
    (hR : 0 < R) (hG : UnivalentOn (ball 0 R) G)
    (hy : G 0 = y) (hout : r < ‖y‖) :
    ∃ s, DiskRestriction r R s G y := by
  have hGcont : ContinuousOn G (ball 0 R) :=
    fun z hz => (hG.1.2 z hz).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hsR, hgood, hmax, hhit⟩ := maximal_disk_radius hR hGcont (hy ▸ hout)
  exact ⟨s, hs, hsR, hG, hy, hgood, hmax, hhit⟩

private theorem build_restrictions {c x : ℂ} {N : ℕ} {r : ℝ} {ψ : ℂ → ℂ}
    (hc : c ≠ 0) (hr : 0 < r) (hψ : UnivalentOn (ball 0 1) ψ)
    (hψ0 : ψ 0 = (f c)^[N] x) (hout : ∀ j ≤ N, r < ‖(f c)^[j] x‖) :
    ∃ (s : ℕ → ℝ) (g : ℕ → ℂ → ℂ),
      s (N + 1) = 1 ∧ g N = ψ ∧
      (∀ j ≤ N, DiskRestriction r (s (j + 1)) (s j) (g j) ((f c)^[j] x)) ∧
      ∀ j < N, ∀ v ∈ ball 0 (s (j + 1)), f c (g j v) = g (j + 1) v := by
  classical
  have suffix (m : ℕ) (hm : m ≤ N) :
      ∃ (s : ℕ → ℝ) (g : ℕ → ℂ → ℂ),
        s (N + 1) = 1 ∧ g N = ψ ∧
        (∀ j, m ≤ j → j ≤ N →
          DiskRestriction r (s (j + 1)) (s j) (g j) ((f c)^[j] x)) ∧
        ∀ j, m ≤ j → j < N → ∀ v ∈ ball 0 (s (j + 1)),
          f c (g j v) = g (j + 1) v := by
    induction hm using Nat.decreasingInduction with
    | self =>
        obtain ⟨s, hs⟩ := exists_diskRestriction zero_lt_one hψ hψ0 (hout N le_rfl)
        refine ⟨fun j => if j = N then s else 1, fun _ => ψ, by simp, rfl, ?_, ?_⟩
        · intro j hNj hjN
          obtain rfl := le_antisymm hjN hNj
          simpa using hs
        · omega
    | of_succ m hm ih =>
        obtain ⟨s, g, hs, hg, hstep, hlink⟩ := ih
        have hd := hstep (m + 1) le_rfl hm
        have hsub : ball (0 : ℂ) (s (m + 1)) ⊆ ball 0 (s (m + 1 + 1)) :=
          ball_subset_ball hd.le
        have hG : UnivalentOn (ball 0 (s (m + 1))) (g (m + 1)) :=
          ⟨⟨isOpen_ball, fun z hz => hd.univalent.1.2 z (hsub hz)⟩, hd.univalent.2.mono hsub⟩
        obtain ⟨L, hL, hL0, hFL⟩ := lift_on_disk hc hd.pos hG
          (fun z hz => norm_pos_iff.mp (hr.trans (hd.outside z hz)))
          (y := (f c)^[m] x) (by rw [hd.center, iterate_succ_apply'])
        obtain ⟨sₘ, hsm⟩ := exists_diskRestriction hd.pos hL hL0 (hout m (by omega))
        refine ⟨Function.update s m sₘ, Function.update g m L, ?_, ?_, ?_, ?_⟩
        · simpa [Function.update_of_ne (show N + 1 ≠ m by omega)] using hs
        · simpa [Function.update_of_ne (show N ≠ m by omega)] using hg
        · intro j hmj hj
          rw [Function.update_of_ne (show j + 1 ≠ m by omega)]
          rcases eq_or_lt_of_le hmj with rfl | hlt
          · simpa using hsm
          · simpa [Function.update_of_ne hlt.ne'] using hstep j hlt hj
        · intro j hmj hj v hv
          simp only [Function.update_of_ne (show j + 1 ≠ m by omega)] at hv ⊢
          rcases eq_or_lt_of_le hmj with rfl | hlt
          · simpa using hFL v hv
          · simpa [Function.update_of_ne hlt.ne'] using hlink j hlt hj v hv
  obtain ⟨s, g, hs, hg, hstep, hlink⟩ := suffix 0 (Nat.zero_le _)
  exact ⟨s, g, hs, hg, fun j hj => hstep j (Nat.zero_le _) hj,
    fun j hj => hlink j (Nat.zero_le _) hj⟩

private theorem earlier_orbit_outside {c x : ℂ} {n : ℕ} {κ : ℝ}
    (hc : c ≠ 0) (hx : x ≠ 0) (ha : priorLogMax c n x < κ) (j : ℕ) (hj : j < n) :
    Real.exp (-κ) < ‖(f c)^[j] x‖ := by
  have hjle : orbitLogModulus c j x ≤ priorLogMax c n x := by
    unfold priorLogMax
    have hjmem : orbitLogModulus c j x ∈
        (Finset.range n).image (fun i => orbitLogModulus c i x) :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem hjmem)
  have hjpos : 0 < ‖(f c)^[j] x‖ := by
    cases j with
    | zero => simpa using norm_pos_iff.mpr hx
    | succ j => exact norm_pos_iff.mpr (iterate_ne_zero hc (Nat.succ_pos _) x)
  change -Real.log ‖(f c)^[j] x‖ ≤ _ at hjle
  have hlt : -κ < Real.log ‖(f c)^[j] x‖ := by linarith
  simpa only [Real.exp_log hjpos] using Real.exp_lt_exp.mpr hlt

private theorem maps_left_half_plane {c : ℂ} (hc : c ≠ 0) (κ : ℝ) :
    MapsTo (f c) {z : ℂ | z.re < -κ - Real.log ‖c‖} (ball 0 (Real.exp (-κ))) := by
  intro z hz
  change z.re < -κ - Real.log ‖c‖ at hz
  apply mem_ball_zero_iff.mpr
  rw [f, norm_mul, Complex.norm_exp, ← Real.exp_log (norm_pos_iff.mpr hc), ← Real.exp_add]
  exact Real.exp_lt_exp.mpr (by linarith)

private theorem radius_le {N : ℕ} {s : ℕ → ℝ} (hle : ∀ j ≤ N, s j ≤ s (j + 1))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N + 1) : s a ≤ s b := by
  induction hab with
  | refl => exact le_rfl
  | step hab ih => exact (ih (by omega)).trans (hle _ (by omega))

private theorem iterate_along_restrictions {c : ℂ} {N : ℕ} {s : ℕ → ℝ}
    {g : ℕ → ℂ → ℂ} (hle : ∀ j ≤ N, s j ≤ s (j + 1))
    (hlink : ∀ j < N, ∀ v ∈ ball 0 (s (j + 1)), f c (g j v) = g (j + 1) v)
    {j : ℕ} {v : ℂ} (hv : v ∈ ball 0 (s (j + 1))) (k : ℕ) (hk : j + k ≤ N) :
    (f c)^[k] (g j v) = g (j + k) v := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [iterate_succ_apply', ih (by omega)]
      exact hlink (j + k) (by omega) v
        (ball_subset_ball (radius_le hle (by omega) (by omega)) hv)

theorem first_entry_restrictions :
    Specs.YeChenExp.MFirstRestrictions.first_entry_restrictions_type := by
  intro c x n κ ψ χ hno hx hn ha _hT hψ hψ0
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let r := Real.exp (-κ)
  have hr : 0 < r := Real.exp_pos _
  have hψu : UnivalentOn (ball 0 1) ψ := ⟨hψ.1, hψ.2.2.2.2.1.injOn⟩
  have hψcenter : ψ 0 = (f c)^[N] x := hψ0
  obtain ⟨s, g, hs, hg, hstep, hlink⟩ :=
    build_restrictions c.property hr hψu hψcenter
      (fun j hj => earlier_orbit_outside c.property hx ha j (by omega))
  have hle : ∀ j ≤ N, s j ≤ s (j + 1) := fun j hj => (hstep j hj).le
  have hentry (j : ℕ) (hj : j < N + 1) (z : ℂ)
      (hz : z ∈ g j '' ball 0 (s (j + 1))) :
      (f c)^[N + 1 - j] z ∈ ball 0 r ∧
      ∀ k, 0 < k → k < N + 1 - j → r < ‖(f c)^[k] z‖ := by
    obtain ⟨v, hv, rfl⟩ := hz
    constructor
    · have hlast := iterate_along_restrictions hle hlink hv (N - j) (by omega)
      have hvN : v ∈ ball 0 (s (N + 1)) :=
        ball_subset_ball (radius_le hle (by omega) (by omega)) hv
      rw [show N + 1 - j = (N - j) + 1 by omega, iterate_succ_apply', hlast,
        show j + (N - j) = N by omega, hg]
      have hunit : v ∈ ball (0 : ℂ) 1 := hs ▸ hvN
      exact maps_left_half_plane c.property κ (hψ.2.2.1 hunit)
    · intro k hk hkN
      rw [iterate_along_restrictions hle hlink hv k (by omega)]
      apply (hstep (j + k) (by omega)).outside
      exact ball_subset_ball (radius_le hle (by omega) (by omega)) hv
  refine ⟨s, g, hs, ?_, ?_, ?_, hentry, ?_, ?_⟩
  · rw [show N + 1 - 1 = N by omega, hg]
    exact fun _ _ => rfl
  · intro j hj
    obtain ⟨hp, hl, hu, h0, ho, hm, hh⟩ := hstep j (by omega)
    exact ⟨hp, hl, hu, h0, ho, hm, hh⟩
  · intro j hj
    exact hlink j (by omega)
  · intro j hj k hk hjk
    rw [Set.disjoint_left]
    intro z hzj hzk
    obtain ⟨heJ, hoJ⟩ := hentry j hj z hzj
    obtain ⟨heK, hoK⟩ := hentry k hk z hzk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact (mem_ball_zero_iff.mp heK).not_gt (hoJ _ (by omega) (by omega))
    · exact (mem_ball_zero_iff.mp heJ).not_gt (hoK _ (by omega) (by omega))
  · intro j hj
    by_contra! h
    exact no_trapping_closedBall (c := c) hno (by omega : 0 < N + 1 - j) hr
      (fun z hz => (hentry j hj z (h z hz)).1)

end YeChenExp
