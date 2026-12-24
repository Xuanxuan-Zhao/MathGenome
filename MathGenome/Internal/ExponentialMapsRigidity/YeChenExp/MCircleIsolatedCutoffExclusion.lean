import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCircleIsolatedCutoffExclusion
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M143
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.MetricSpace.Perfect

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology
open Specs.YeChenExp
open MSingularSet (cutoffSingularSet)

namespace YeChenExp

private theorem exists_isolating_closedBall {c : ℂ} {μ : ℂ → ℂ}
    {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {δ : ℝ} {w : ℂ}
    (hMR : MRegime.MRegime c μ) (hr : Scales.IsScale U r) (hδ : 0 < δ)
    (hw : w ∈ cutoffSingularSet c U r δ)
    (hn : ¬ AccPt w (𝓟 (cutoffSingularSet c U r δ))) :
    ∃ s : ℝ, 0 < s ∧ (0 : ℂ) ∉ closedBall w s ∧
      ∀ y ∈ closedBall w s ∩ cutoffSingularSet c U r δ, y = w := by
  rw [accPt_iff_nhds] at hn
  push Not at hn
  obtain ⟨V, hV, honly⟩ := hn
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact Set.disjoint_left.mp (singularSet_disjoint_ball c U r _ _ hMR.2 hr hδ
      (Eventually.of_forall fun _ => le_rfl)) hw (mem_ball_self hδ)
  let s := min (ε / 2) (‖w‖ / 2)
  have hs : 0 < s := lt_min (half_pos hε) (half_pos (norm_pos_iff.mpr hw0))
  have hsV : closedBall w s ⊆ V :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε))).trans hεV
  have h0s : (0 : ℂ) ∉ closedBall w s := by
    rw [mem_closedBall, dist_zero_left]
    exact not_le.mpr ((min_le_right _ _).trans_lt (half_lt_self (norm_pos_iff.mpr hw0)))
  exact ⟨s, hs, h0s, fun y hy => honly y ⟨hsV hy.1, hy.2⟩⟩

/-- Koebe's quarter theorem and the absence of attracting cycles bound the
slope of a rescaled inverse branch carrying its marked value to zero. -/
private theorem inverse_deriv_bound_of_no_trapping {c : ℂ} {μ : ℂ → ℂ}
    {r : ℕ → ℝ} {j : ℕ → ℕ} {n : ℕ} {w : ℂ} {R B : ℝ} {J : ℂ → ℂ}
    (hMR : MRegime.MRegime c μ) (hr : r n ≠ 0) (hj : 0 < j n)
    (hR : 0 < R) (hB : 0 < B) (hsub : ball w R ⊆ ball 0 B)
    (hJ : Base.UnivalentOn (ball w R) J) (hmark : J w = 0)
    (hinv : RightInvOn J (rescaledIterate c r j n) (ball w R)) :
    R * ‖deriv J w‖ / 4 ≤ B := by
  by_contra! hlarge
  have himg := quarter J w R hR hJ
  rw [hmark] at himg
  have hmap : MapsTo (rescaledIterate c r j n) (closedBall 0 B) (ball 0 B) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := himg (closedBall_subset_ball hlarge hz)
    rw [hinv hy]
    exact hsub hy
  let param : Exp.Parameter := ⟨c, hMR.1.1⟩
  have hrep : ∀ k z, Exp.PeriodicPoint param k z → Exp.Repelling param k z := hMR.1.2.2.1
  apply no_trapping_affine (c := param) (not_hyperbolic_of_all_repelling hrep)
    (a := 0) (b := (r n : ℂ)) (x := 0) hj (Complex.ofReal_ne_zero.mpr hr) hB
  simp only [zero_add, sub_zero]
  change MapsTo (rescaledIterate c r j n) (closedBall 0 B) (ball 0 B)
  exact hmap

open private exists_rescaled_inverse from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M152

/-- Near an isolated cutoff value, the first marked visit converges to that
value. Its inverse through zero is univalent on a common disk and its slope
at the mark has a uniform upper bound. -/
theorem isolated_cutoff_first_entry_inverse
    {c : ℂ} {μ : ℂ → ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {δ R : ℝ} {w : ℂ}
    (hMR : MRegime.MRegime c μ) (hr : Scales.IsScale U r) (hR : 0 < R)
    (hzero : (0 : ℂ) ∉ ball w R) (hw : w ∈ cutoffSingularSet c U r δ)
    (hiso : ∀ y ∈ closedBall w R ∩ cutoffSingularSet c U r δ, y = w) :
    ∃ j : ℕ → ℕ,
      Tendsto (Scales.rescaledOrbit c r j) (freeFilter U) (𝓝 w) ∧
      ∀ᶠ n in freeFilter U, 1 ≤ j n ∧ j n ≤ MRescale.cutoffTime c r δ n ∧
        Scales.rescaledOrbit c r j n ∈ closedBall w R ∧
        (∀ k, 1 ≤ k → k < j n → Scales.rescaledOrbit c r (fun _ => k) n ∉ closedBall w R) ∧
        ∃ J : ℂ → ℂ, Base.UnivalentOn (ball w R) J ∧
          J (Scales.rescaledOrbit c r j n) = 0 ∧
          RightInvOn J (rescaledIterate c r j n) (ball w R) ∧
          (R / 2) * ‖deriv J (Scales.rescaledOrbit c r j n)‖ / 4 ≤ ‖w‖ + R := by
  classical
  let N := MRescale.cutoffTime c r δ
  let P (n k : ℕ) := 1 ≤ k ∧ k ≤ N n ∧ Scales.rescaledOrbit c r (fun _ => k) n ∈ closedBall w R
  let j (n : ℕ) := if he : ∃ k, P n k then Nat.find he else 0
  obtain ⟨k, hk, hklim⟩ := (mem_singularSet_iff_exists_orbit_tendsto c U r N w).mp hw
  have hP : ∀ᶠ n in freeFilter U, P n (j n) ∧ ∀ k < j n, ¬ P n k := by
    filter_upwards [hk, hklim.eventually (ball_mem_nhds w hR)] with n hn hhit
    have he : ∃ l, P n l := ⟨k n, hn.1, hn.2, ball_subset_closedBall hhit⟩
    simpa only [j, dite_eq_left he] using
      And.intro (Nat.find_spec he) (fun _ hlt => Nat.find_min he hlt)
  have hjlim : Tendsto (Scales.rescaledOrbit c r j) (freeFilter U) (𝓝 w) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let K := closedBall w R \ ball w ε
    have hK : IsCompact K := (isCompact_closedBall w R).diff isOpen_ball
    have hKd : Disjoint K (MSingularSet.singularSet c U r N) := by
      refine Set.disjoint_left.mpr fun y hy hyS => ?_
      have he := hiso y ⟨hy.1, hyS⟩
      exact hy.2 (he ▸ mem_ball_self hε)
    filter_upwards [hP, eventually_orbit_avoids_compact c U r N K hK hKd] with n hn havoid
    exact mem_ball.mp (by
      by_contra hbad
      exact havoid (j n) hn.1.1 hn.1.2.1 ⟨hn.1.2.2, hbad⟩)
  refine ⟨j, hjlim, ?_⟩
  filter_upwards [hP, hjlim.eventually (ball_mem_nhds w (half_pos hR))] with n hn hmark
  let v := Scales.rescaledOrbit c r j n
  have hv : v ∈ ball w R := ball_subset_ball (half_le_self hR.le) hmark
  have havoid (l : ℕ) (hl : l < j n) :
      YeChenExp.rescaledOrbit c r (fun _ => l) n ∉ ball w R := by
    cases l with
    | zero => simpa [YeChenExp.rescaledOrbit, YeChenExp.a] using hzero
    | succ l =>
      intro hlv
      exact hn.2 (l + 1) hl ⟨by omega, hl.le.trans hn.1.2.1, ball_subset_closedBall hlv⟩
  obtain ⟨J, hJ, hJv, hinv⟩ := exists_rescaled_inverse hMR.1.1 (hr.1 n).ne' hv havoid
    (rescaledIterate_zero c r j n)
  have hvsub : ball v (R / 2) ⊆ ball w R :=
    ball_subset_ball' (by have := mem_ball.mp hmark; linarith)
  have hB : 0 < ‖w‖ + R := add_pos_of_nonneg_of_pos (norm_nonneg _) hR
  have hsub : ball w R ⊆ ball (0 : ℂ) (‖w‖ + R) := by
    apply ball_subset_ball'
    rw [dist_zero_right]
    exact le_of_eq (add_comm _ _)
  refine ⟨hn.1.1, hn.1.2.1, hn.1.2.2, ?_, J, hJ, hJv, hinv, ?_⟩
  · exact fun k hk hlt hmem => hn.2 k hlt ⟨hk, hlt.le.trans hn.1.2.1, hmem⟩
  · exact inverse_deriv_bound_of_no_trapping hMR (hr.1 n).ne'
      (Nat.succ_le_iff.mp hn.1.1) (half_pos hR) hB
      (hvsub.trans hsub) ⟨⟨isOpen_ball, fun z hz => hJ.1.2 z (hvsub hz)⟩, hJ.2.mono hvsub⟩
      hJv (hinv.mono hvsub)

open private univalent_deriv_ne_zero continuousOn_pullback holomorphic_rescaled locallyL1_congr
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegularLaw
open private component_nonconstant from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws

private theorem rescaled_mixed_pullback {c : ℂ} {μ : ℂ → ℂ}
    {r t : ℕ → ℝ} {j : ℕ → ℕ}
    (hc : c ≠ 0) (hr : ∀ n, 0 < r n) (ht : ∀ n, 0 < t n)
    (hinv : pullback (f c) μ =ᵐ[planeArea] μ) (n : ℕ) :
    pullback (fun z => rescaledIterate c r j n ((t n : ℂ) * z))
        (rescaledCoefficient μ r n) =ᵐ[planeArea]
      M143.scaledField μ ((r n * t n : ℝ) : ℂ) := by
  let d : ℂ → ℂ := fun z => (t n : ℂ) * z
  have hd : D12Complex.HolomorphicOn univ d :=
    ⟨isOpen_univ, fun z _ => (differentiable_id.const_mul (t n : ℂ)) z⟩
  have ht0 : (t n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht n).ne'
  have hder (z : ℂ) : deriv d z = (t n : ℂ) := by simp [d]
  have he := invariant_rescaledIterate c r j μ hc hr hinv n
  have hp := pullback_congr_ae univ univ d _ _ hd
    (component_nonconstant isOpen_univ fun z _ => (hder z).symm ▸ ht0)
    MeasurableSet.univ.nullMeasurableSet (mapsTo_univ _ _)
    (ae_restrict_of_ae he)
  rw [Measure.restrict_univ] at hp
  filter_upwards [hp] with z hz
  calc
    _ = pullback d (pullback (rescaledIterate c r j n) (rescaledCoefficient μ r n)) z :=
      pullback_comp univ univ d (rescaledIterate c r j n) (rescaledCoefficient μ r n)
        hd (holomorphic_rescaled c r j n) (mapsTo_univ _ _) (mem_univ z)
    _ = pullback d (rescaledCoefficient μ r n) z := hz
    _ = _ := by
      have hrt0 : ((r n * t n : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos (hr n) (ht n)).ne'
      simp only [pullback, Specs.YeChenExp.Field.pullback, hder,
        M143.scaledField, Complex.conj_ofReal, div_self ht0, div_self hrt0, mul_one,
        rescaledCoefficient, Specs.YeChenExp.MRegular.rescaledCoefficient, d]
      rw [Complex.ofReal_mul, mul_assoc]

private theorem inverse_at_normalized_scale
    {c : ℂ} {U : FreeUltrafilter} {r t : ℕ → ℝ}
    {j : ℕ → ℕ} {a : ℕ → ℂ} {w : ℂ} {R : ℝ} {J : ℕ → ℂ → ℂ}
    (hR : 0 < R) (ht : ∀ n, 0 < t n)
    (ha : Tendsto a (freeFilter U) (𝓝 w))
    (hJ : ∀ᶠ n in freeFilter U, UnivalentOn (ball w R) (J n) ∧ J n (a n) = 0 ∧
      RightInvOn (J n) (rescaledIterate c r j n) (ball w R) ∧
      t n = ‖deriv (J n) (a n)‖) :
    ∃ s : ℝ, 0 < s ∧ ∃ G : ℂ → ℂ, G 0 = w ∧ InjOn G (ball 0 s) ∧
      HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (ball 0 s)
        (fun n z => rescaledIterate c r j n ((t n : ℂ) * z)) G := by
  let : (freeFilter U).NeBot := U.1.neBot
  let D := ball w R
  let K (n : ℕ) (z : ℂ) := J n z / (t n : ℂ)
  let F (n : ℕ) (z : ℂ) := rescaledIterate c r j n ((t n : ℂ) * z)
  have ht0 (n : ℕ) : (t n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht n).ne'
  have hDom : D12Complex.IsDomain D :=
    ⟨⟨w, mem_ball_self hR⟩, isOpen_ball, (convex_ball w R).isPreconnected⟩
  have hK : ∀ᶠ n in freeFilter U, UnivalentOn D (K n) ∧ K n (a n) ∈ ({0} : Set ℂ) ∧
      deriv (K n) (a n) ∈ sphere (0 : ℂ) 1 := by
    filter_upwards [hJ, ha.eventually (ball_mem_nhds w hR)] with n hn han
    obtain ⟨hU, h0, _, htn⟩ := hn
    refine ⟨⟨⟨isOpen_ball, fun z hz => (hU.1.2 z hz).div_const _⟩, ?_⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      exact hU.2 hx hy ((div_left_inj' (ht0 n)).mp hxy)
    · simp [K, h0]
    · rw [mem_sphere, dist_zero_right, show deriv (K n) (a n) =
        deriv (J n) (a n) / (t n : ℂ) from (hU.1.2 _ han).hasDerivAt.div_const _ |>.deriv,
        norm_div, Complex.norm_real, Real.norm_of_nonneg (ht n).le, ← htn, div_self (ht n).ne']
  have hsph : (0 : ℂ) ∉ sphere (0 : ℂ) 1 := by simp
  obtain ⟨L, _, hL0, hLd, hconv⟩ := koebe_marked_ultralimit U (fun _ => D) D
    K a w {0} (sphere 0 1) hDom (mem_ball_self hR) ha isCompact_singleton
    (isCompact_sphere _ _) hsph hK (fun _ _ hsub => Eventually.of_forall fun _ => hsub)
  have hLw : L w = 0 := mem_singleton_iff.mp hL0
  have hLderiv : deriv L w ≠ 0 := fun h => hsph (h ▸ hLd)
  obtain ⟨q, s, _, hs, hqD, G, Gs, _, _, hGinv, hGmark, hGs, hGc, _⟩ :=
    regularInverseGermConvergence (freeFilter U) (fun _ => D) D K L w D hconv
      (mem_ball_self hR) hLderiv isOpen_ball (mem_ball_self hR)
  rw [hLw] at hGinv hGmark hGs hGc
  have hEq : ∀ᶠ n in freeFilter U, EqOn (F n) (Gs n) (ball 0 s) := by
    filter_upwards [hJ, hGs] with n hn hg z hz
    have hv : Gs n z ∈ D := (hqD (ball_subset_closedBall (hg.2.2.1 hz))).1
    have hmul : (t n : ℂ) * z = J n (Gs n z) :=
      (congrArg ((t n : ℂ) * ·) (hg.2.2.2 hz).symm).trans
        (mul_div_cancel₀ _ (ht0 n))
    exact (congrArg (rescaledIterate c r j n) hmul).trans (hn.2.2.1 hv)
  refine ⟨s, hs, G, hGmark, ?_, hGc.1, Eventually.of_forall (fun n => ?_), ?_⟩
  · intro x hx y hy hxy
    rw [← hGinv hx, ← hGinv hy, hxy]
  · exact ⟨isOpen_univ, fun z _ =>
      ((holomorphic_rescaled c r j n).2 _ (mem_univ _)).comp z
        ((differentiable_id.const_mul (t n : ℂ)) z)⟩
  · intro C hC hCD
    refine ⟨Eventually.of_forall fun _ => subset_univ _, Metric.tendstoUniformlyOn_iff.mpr
      fun ε hε => ?_⟩
    filter_upwards [hEq, Metric.tendstoUniformlyOn_iff.mp (hGc.2.2 hC hCD).2 ε hε]
      with n he hu z hz
    change dist (G z) (F n z) < ε
    rw [he (hCD hz)]
    exact hu z hz

/-- Isolated cutoff values are excluded by transferring a hypothetical
regular chart to the positive scales given by the inverse slopes. -/
theorem isolated_cutoff_value_not_regular :
    MCircleIsolatedCutoffExclusion.isolated_cutoff_value_not_regular_type := by
  classical
  intro c μ Γ U r hMR hΓ hr δ hδ w hw hisolated hreg
  let : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨R, hR, hzero, hiso⟩ := exists_isolating_closedBall hMR hr hδ hw hisolated
  obtain ⟨j, hj, hJ⟩ :=
    isolated_cutoff_first_entry_inverse hMR hr hR (fun h => hzero (ball_subset_closedBall h))
      hw hiso
  let a := rescaledOrbit c r j
  let P (n : ℕ) (J : ℂ → ℂ) :=
    UnivalentOn (ball w R) J ∧ J (a n) = 0 ∧
      RightInvOn J (rescaledIterate c r j n) (ball w R) ∧
      (R / 2) * ‖deriv J (a n)‖ / 4 ≤ ‖w‖ + R
  let J (n : ℕ) := if h : ∃ J, P n J then Classical.choose h else 0
  have hBranch : ∀ᶠ n in freeFilter U, P n (J n) := by
    filter_upwards [hJ] with n hn
    have he : ∃ J, P n J := hn.2.2.2.2
    simpa only [J, dite_eq_left he] using Classical.choose_spec he
  let t (n : ℕ) := if 0 < ‖deriv (J n) (a n)‖ then ‖deriv (J n) (a n)‖ else 1
  have ht (n : ℕ) : 0 < t n := by
    dsimp only [t]
    split_ifs with h
    · exact h
    · exact zero_lt_one
  have htn : ∀ᶠ n in freeFilter U, t n = ‖deriv (J n) (a n)‖ := by
    filter_upwards [hBranch, hj.eventually (ball_mem_nhds w hR)] with n hn han
    exact ite_eq_left (norm_pos_iff.mpr (univalent_deriv_ne_zero hn.1 han))
  let B := 4 * (‖w‖ + R) / (R / 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hb : ∀ᶠ n in freeFilter U, t n ≤ B := by
    filter_upwards [hBranch, htn] with n hn htn
    change t n ≤ 4 * (‖w‖ + R) / (R / 2)
    rw [le_div_iff₀ (half_pos hR), htn, mul_comm]
    linarith only [hn.2.2.2]
  have hscale : Tendsto (fun n => r n * t n) (freeFilter U) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hr.2 (ε / B) (div_pos hε hB), hb]
      with n hn hbn
    rw [dist_zero_right, Real.norm_of_nonneg (hr.1 n).le] at hn
    rw [dist_zero_right, Real.norm_of_nonneg (mul_pos (hr.1 n) (ht n)).le]
    exact (mul_le_mul_of_nonneg_left hbn (hr.1 n).le).trans_lt ((lt_div_iff₀ hB).mp hn)
  obtain ⟨s, hs, G, hG0, hGinj, hG⟩ := inverse_at_normalized_scale hR ht hj
    (hBranch.mp (htn.mono fun _ h hn => ⟨hn.1, hn.2.1, hn.2.2.1, h⟩))
  obtain ⟨V, hwV, φ, ω, hV⟩ := hreg
  have hGV : G ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
    (hG.1.2 _ (mem_ball_self hs)).continuousAt.preimage_mem_nhds
      (hV.1.1.1.mem_nhds (hG0.symm ▸ hwV))
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : ℂ) hs) hGV)
  have hρs : ball (0 : ℂ) ρ ⊆ ball 0 s := hsub.trans inter_subset_left
  have hmaps : MapsTo G (ball 0 ρ) V := fun z hz => (hsub hz).2
  let F (n : ℕ) (z : ℂ) := rescaledIterate c r j n ((t n : ℂ) * z)
  have hGρ : HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (ball 0 ρ) F G :=
    ⟨⟨isOpen_ball, fun z hz => hG.1.2 z (hρs hz)⟩, hG.2.1,
      fun C hC hCD => hG.2.2 hC (hCD.trans hρs)⟩
  have hGd : ∀ z ∈ ball 0 ρ, deriv G z ≠ 0 :=
    fun _ => univalent_deriv_ne_zero ⟨hGρ.1, hGinj.mono hρs⟩
  let ν := pullback φ (fun _ => ω)
  have hν : ContinuousOn ν V :=
    continuousOn_pullback hV.1.1 (fun _ => univalent_deriv_ne_zero hV.1)
      (mapsTo_univ _ _) continuousOn_const
  let η := pullback G ν
  have hηcont : ContinuousAt η 0 :=
    (continuousOn_pullback hGρ.1 hGd hmaps hν 0 (mem_ball_self hρ)).continuousAt
      (ball_mem_nhds 0 hρ)
  have hη0 : η 0 ≠ 0 := by
    have hn : ‖η 0‖ = 1 :=
      (norm_pullback G ν 0 (hGd _ (mem_ball_self hρ))).trans
        ((norm_pullback φ (fun _ => ω) (G 0)
          (univalent_deriv_ne_zero hV.1 (hmaps (mem_ball_self hρ)))).trans hV.2.1)
    exact norm_ne_zero_iff.mp (hn.symm ▸ one_ne_zero)
  have hconv := pullback_locallyL1_of_conformal (freeFilter U) (fun _ => univ) (fun _ => univ)
    (ball 0 ρ) V F G (rescaledCoefficient μ r) ν hGρ hGd hV.1.1.1 hmaps hV.2.2
  let s' (n : ℕ) : ℂ := ((r n * t n : ℝ) : ℂ)
  have hL1 := locallyL1_congr hconv
    (Eventually.of_forall fun n => ae_restrict_of_ae
      (rescaled_mixed_pullback hMR.1.1 hr.1 ht hMR.1.2.2.2.2 n))
    (show EqOn η η (ball 0 ρ) from fun _ _ => rfl)
  have hL1' : Field.LocallyL1ConvergesOn (freeFilter U) (fun _ => ball 0 ρ) (ball 0 ρ)
      (fun n => M143.scaledField μ (s' n)) η := by
    intro C hC hCD
    obtain ⟨h₁, h₂, h₃⟩ := hL1 hC hCD
    exact ⟨h₁, h₂.mono fun _ hn => ⟨hCD, hn.2⟩, h₃⟩
  have hs' : Tendsto s' (freeFilter U) (𝓝 0) := by
    change Tendsto (Complex.ofReal ∘ fun n => r n * t n) (freeFilter U) (𝓝 0)
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hscale
  exact no_scaled_continuous_limit c μ Γ hMR hΓ (freeFilter U) U.2 s'
    (fun n => Complex.ofReal_ne_zero.mpr (mul_pos (hr.1 n) (ht n)).ne') hs'
    (ball 0 ρ) η (ball_mem_nhds 0 hρ) hηcont hη0 hL1'

end YeChenExp
