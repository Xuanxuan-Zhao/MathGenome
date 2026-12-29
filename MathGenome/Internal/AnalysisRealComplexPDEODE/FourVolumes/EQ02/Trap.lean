import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Trap
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.RelativeTime
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

open Set Metric Filter
open scoped Topology
namespace FourVolumes.EQ02.Trap
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E}

private lemma future {R r s : ℝ}
    (ho : RelativelyOpenDomain (Ici 0) U)
    (hf : ContinuousOn (Function.uncurry f) U)
    (hU : Ici 0 ×ˢ ball (0 : E) R ⊆ U)
    (hm : MaximalClassicalSolution U f I x) (hs : s ∈ I)
    (hr : r < R) (h : ∀ t ∈ I, s ≤ t → ‖x t‖ < r) :
    Ici s ⊆ I := by
  have hs0 : 0 ≤ s := (ho.1 (hm.1.2.1 s hs)).1
  have hT : SolutionInterval (Ici (0 : ℝ)) :=
    ⟨ordConnected_Ici, 0, by simp, 1, by norm_num, by norm_num⟩
  intro t ht
  by_contra bad
  have bd : BddAbove I := ⟨t, fun u hu => le_of_not_gt fun htu =>
    bad (hm.1.1.1.out hs hu ⟨ht, htu.le⟩)⟩
  let b := sSup I
  have hb : IsLUB I b := isLUB_csSup ⟨s, hs⟩ bd
  have near : I ∈ 𝓝[>] s := nhdsWithin_mono s
    (show Ioi s ⊆ Ici (0 : ℝ) from fun _ ha => hs0.trans (le_of_lt ha))
    (RelativeTime.relativelyOpen hT ho hf hm s hs)
  obtain ⟨a, ha, hsa⟩ := (eventually_mem_set.mpr near |>.and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have hsb : s < b := lt_of_lt_of_le hsa (hb.1 ha)
  have bi : b ∈ interior (Ici (0 : ℝ)) := by
    rw [interior_Ici]
    exact hs0.trans_lt hsb
  have sub : Icc s b ×ˢ closedBall (0 : E) r ⊆ U := by
    intro p hp
    exact hU ⟨hs0.trans hp.1.1, closedBall_subset_ball hr hp.2⟩
  have esc := RelativeTime.escapeRight hT ho hf hm hb bi
    (isCompact_Icc.prod (isCompact_closedBall _ _)) sub
  obtain ⟨u, hu, he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hsb)).and esc).exists
  obtain ⟨v, hv, huv⟩ := hb.exists_between hu.2
  have ui := hm.1.1.1.out hs hv (show u ∈ Icc s v from ⟨hu.1.le, huv.1.le⟩)
  exact he ⟨⟨hu.1.le, hu.2.le⟩, by simpa using (h u ui hu.1.le).le⟩

private lemma firstHit {s t r : ℝ} (hst : s ≤ t)
    (hc : ContinuousOn x (Icc s t)) (hs : ‖x s‖ < r) (ht : r ≤ ‖x t‖) :
    ∃ a ∈ Icc s t, ‖x a‖ = r ∧ ∀ u ∈ Icc s a, ‖x u‖ ≤ r := by
  let S := Icc s t ∩ (fun u => ‖x u‖) ⁻¹' ({r} : Set ℝ)
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc hst hc.norm (show r ∈ Icc ‖x s‖ ‖x t‖ from ⟨hs.le, ht⟩)
  obtain ⟨a, ha, hmin⟩ := hk.exists_isMinOn ⟨v, hv, he⟩ continuousOn_id
  refine ⟨a, ha.1, ha.2, fun u hu => ?_⟩
  by_contra! h
  have sub : Icc s u ⊆ Icc s t := Icc_subset_Icc_right (hu.2.trans ha.1.2)
  obtain ⟨w, hw, ew⟩ := intermediate_value_Icc hu.1 (hc.norm.mono sub)
    (show r ∈ Icc ‖x s‖ ‖x u‖ from ⟨hs.le, h.le⟩)
  have haw : a ≤ w := hmin (show w ∈ S from ⟨sub hw, ew⟩)
  have eq : w = u := le_antisymm hw.2 (hu.2.trans haw)
  subst w
  exact h.ne ew.symm

theorem uniformTrap : Types.uniformTrap.{u} := by
  intro E _ _ _ U f R ho hf hR hU _ V W₁ W₂ h₁ p₁ h₂ p₂ bounds dec ε hε
  obtain ⟨d, hd, hdpos⟩ := Metric.eventually_nhds_iff.mp p₁.2
  let r := min ε (min d R) / 2
  have hp := lt_min hε (lt_min hd hR)
  have hr : 0 < r := half_pos hp
  have he := (half_lt_self hp).trans_le (min_le_left ε (min d R))
  have hrd := (half_lt_self hp).trans_le (min_le_right ε (min d R))
  have hrR : r < R := hrd.trans_le (min_le_right d R)
  have sub : sphere (0 : E) r ⊆ ball 0 R := fun y hy =>
    (mem_sphere.mp hy).trans_lt hrR
  obtain ⟨m, hm, hmin⟩ := (isCompact_sphere (0 : E) r).exists_forall_le'
    (h₁.mono sub) (a := 0) (by
      intro y hy
      have ey := mem_sphere.mp hy
      exact hdpos (ey.trans_lt (hrd.trans_le (min_le_left d R)))
        (dist_pos.mp (hr.trans_eq ey.symm)))
  have c := h₂.continuousAt (ball_mem_nhds (0 : E) hR)
  obtain ⟨δ, hδ, small⟩ := Metric.eventually_nhds_iff.mp
    (c.eventually (gt_mem_nhds (show W₂ 0 < m by rwa [p₂.1])))
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  intro s hs I x hx si xs
  have xr := (lt_min_iff.mp xs).2
  have low : V s (x s) < m := (bounds s hs _ (xr.trans hrR)).2.trans_lt
    (small (by simpa using (lt_min_iff.mp xs).1))
  have trap : ∀ t ∈ I, s ≤ t → ‖x t‖ < r := by
    intro t ti st
    by_contra! ht
    have inc := hx.1.1.1.out si ti
    obtain ⟨a, ha, ea, pre⟩ := firstHit st (hx.1.2.2.1.mono inc) xr ht
    have upper := dec I x hx.1 s si a (inc ha) ha.1
      (fun u hu => (pre u hu).trans_lt hrR)
    have lower := (bounds a (hs.trans ha.1) _ (ea.trans_lt hrR)).1
    exact (low.not_ge ((hmin (x a) (by simpa [mem_sphere] using ea)).trans
      (lower.trans upper)))
  have all := future ho hf hU hx si hrR trap
  exact ⟨all, fun t st => (trap t (all st) st).trans he⟩

private lemma decrease {s t : ℝ} {g : ℝ → ℝ} (st : s ≤ t)
    (h : ∀ u ∈ Icc s t, ∃ d, HasDerivWithinAt g d (Icc s t) u ∧ d ≤ 0) :
    g t ≤ g s := by
  have hd : ∀ u ∈ interior (Icc s t), ∃ d, HasDerivAt g d u ∧ d ≤ 0 := by
    intro u hu
    obtain ⟨d, dh, le⟩ := h u (interior_subset hu)
    exact ⟨d, dh.hasDerivAt (mem_interior_iff_mem_nhds.mp hu), le⟩
  have anti : AntitoneOn g (Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t)
    · exact fun u hu => (h u hu).choose_spec.1.continuousWithinAt
    · exact fun u hu => (hd u hu).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hd u hu).choose_spec.1.deriv]
      exact (hd u hu).choose_spec.2
  exact anti (left_mem_Icc.mpr st) (right_mem_Icc.mpr st) st

private lemma weighted {s t k : ℝ} {g : ℝ → ℝ} (st : s ≤ t)
    (h : ∀ u ∈ Icc s t, ∃ d, HasDerivWithinAt g d (Icc s t) u ∧ d + k * g u ≤ 0) :
    g t ≤ Real.exp (k * (s - t)) * g s := by
  have aux : Real.exp (k * (t - t)) * g t ≤ Real.exp (k * (s - t)) * g s := by
    apply decrease (g := fun u => Real.exp (k * (u - t)) * g u) st
    intro u hu
    obtain ⟨d, dh, le⟩ := h u hu
    have de := (((hasDerivAt_id' u).sub_const t).const_mul k).exp
    refine ⟨_, de.hasDerivWithinAt.mul dh, ?_⟩
    convert mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (k * (u - t))).le le using 1
    ring
  simpa using aux

private lemma normEstimate {a b c s t y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : 0 ≤ z)
    (le : a * y^2 ≤ Real.exp (c / b * (s - t)) * (b * z^2)) :
    y ≤ Real.sqrt (b / a) * Real.exp (-(c / (2*b)) * (t-s)) * z := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add]
  rw [show -(c / (2*b)) * (t-s) + -(c / (2*b)) * (t-s) = c / b * (s-t) by ring]
  apply (mul_le_mul_iff_right₀ ha).mp
  convert le using 1
  field_simp

theorem quadraticTrap : Types.quadraticTrap.{u} := by
  intro E _ _ _ U f R c₁ c₂ c₃ ho hf hR hU hz V h₁ h₂ h₃ bounds dec
  have pd : ∀ a : ℝ, 0 < a → PositiveDefiniteNearZero (fun x : E => a * ‖x‖^2) := by
    intro a ha
    refine ⟨by simp, Eventually.of_forall fun x hx => ?_⟩
    exact mul_pos ha (pow_pos (norm_pos_iff.mpr hx) 2)
  have stable : UniformlyStable U f := by
    apply uniformTrap ho hf hR hU hz V _ _ (continuous_const.mul
      (continuous_norm.pow 2)).continuousOn (pd c₁ h₁)
      (continuous_const.mul (continuous_norm.pow 2)).continuousOn (pd c₂ h₂) bounds
    intro I x hx s si t ti st pre
    apply decrease (g := fun u => V u (x u)) st
    intro u hu
    have sub := hx.1.1.out si ti
    obtain ⟨d, dh, le⟩ := dec I x hx u (sub hu) (pre u hu)
    exact ⟨d, dh.mono sub, le.trans (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr h₃.le) (sq_nonneg _))⟩
  obtain ⟨r, hr, trap⟩ := stable R hR
  refine ⟨r, hr, ?_⟩
  intro s hs I x hx si xs
  obtain ⟨all, inside⟩ := trap s hs I x hx si xs
  refine ⟨all, fun t st => ?_⟩
  have he : V t (x t) ≤ Real.exp (c₃ / c₂ * (s - t)) * V s (x s) := by
    apply weighted (g := fun u => V u (x u)) st
    intro u hu
    obtain ⟨d, dh, le⟩ := dec I x hx.1 u (all hu.1) (inside u hu.1)
    refine ⟨d, dh.mono (hx.1.1.1.out si (all st)), ?_⟩
    have ub := (bounds u (hs.trans hu.1) _ (inside u hu.1)).2
    calc
      _ ≤ -c₃ * ‖x u‖^2 + c₃ / c₂ * (c₂ * ‖x u‖^2) :=
        add_le_add le (mul_le_mul_of_nonneg_left ub (by positivity))
      _ = 0 := by field_simp; ring
  exact normEstimate h₁ h₂ (norm_nonneg _) (((bounds t (hs.trans st) _ (inside t st)).1.trans
    he).trans (mul_le_mul_of_nonneg_left (bounds s hs _ (inside s le_rfl)).2 (Real.exp_pos _).le))

end FourVolumes.EQ02.Trap
