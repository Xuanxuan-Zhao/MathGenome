import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.UniformLyapunov
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Trap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Batteries.Tactic.OpenPrivate

open Set Metric
namespace FourVolumes.EQ02.UniformLyapunov
universe u
open private decrease from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Trap

theorem uniformLyapunov : Types.uniformLyapunov.{u} := by
  intro E _ _ _ U f R ho hf hR hU hz _ V W₁ W₂ W₃ hV h₁ p₁ h₂ p₂ h₃ p₃ bounds dec
  -- Integrate a constant lower bound on dissipation along a solution segment.
  have drop : ∀ I x, ClassicalSolution U f I x → ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
      (∀ u ∈ Icc s t, ‖x u‖ < R) → ∀ m : ℝ, (∀ u ∈ Icc s t, m ≤ W₃ (x u)) →
      V t (x t) + m * t ≤ V s (x s) + m * s := by
    intro I x hx s si t ti st inside m rate
    have sub := hx.1.1.out si ti
    have time : ∀ u ∈ Icc s t, 0 ≤ u := fun u hu =>
      (ho.1 (hx.2.1 u (sub hu))).1
    have maps : MapsTo (fun u => (u, x u)) (Icc s t) (Ici 0 ×ˢ ball 0 R) :=
      fun u hu => ⟨time u hu, by simpa [mem_ball] using inside u hu⟩
    apply decrease (g := fun u => V u (x u) + m * u) st
    intro u hu
    have path := (hasDerivAt_id' u).hasDerivWithinAt.prodMk
      ((hx.2.2.2.2 u (sub hu)).mono sub)
    have diff := (hV.differentiableOn one_ne_zero _ (maps hu)).hasFDerivWithinAt
    have chain := diff.comp_hasDerivWithinAt_of_eq u path maps rfl
    refine ⟨_, chain.add ((hasDerivAt_id' u).const_mul m).hasDerivWithinAt, ?_⟩
    rw [mul_one]
    exact le_neg_iff_add_nonpos_right.mp ((dec u (time u hu) _ (inside u hu)).trans
      (neg_le_neg (rate u hu)))
  obtain ⟨a, ha, pa⟩ := Metric.eventually_nhds_iff.mp p₁.2
  obtain ⟨b, hb, pb⟩ := Metric.eventually_nhds_iff.mp p₃.2
  let r := min R (min a b) / 2
  have pos := lt_min hR (lt_min ha hb)
  have hr : 0 < r := half_pos pos
  have ⟨hrR, hab⟩ := lt_min_iff.mp (half_lt_self pos)
  have ⟨hra, hrb⟩ := lt_min_iff.mp hab
  have incl : ball (0 : E) r ⊆ ball 0 R := ball_subset_ball hrR.le
  have stable : UniformlyStable U f := by
    apply Trap.uniformTrap ho hf hr (fun _ h => hU ⟨h.1, incl h.2⟩)
      hz V W₁ W₂ (h₁.mono incl) p₁ (h₂.mono incl) p₂
      (fun t ht x hx => bounds t ht x (hx.trans hrR))
    intro I x hx s si t ti st inside
    have h := drop I x hx s si t ti st (fun u hu => (inside u hu).trans hrR) 0
    simp only [zero_mul, add_zero] at h
    apply h
    intro u hu
    by_cases e : x u = 0
    · rw [e, p₃.1]
    exact (pb (by simpa using (inside u hu).trans hrb) e).le
  refine ⟨stable, ?_⟩
  obtain ⟨δ, hδ, trap⟩ := stable r hr
  have sub : closedBall (0 : E) r ⊆ ball 0 R := closedBall_subset_ball hrR
  obtain ⟨y, _, ymax⟩ := (isCompact_closedBall (0 : E) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr.le⟩ (h₂.mono sub)
  have hy : 0 ≤ W₂ y := p₂.1 ▸ (show W₂ 0 ≤ W₂ y from ymax (mem_closedBall_self hr.le))
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨ρ, hρ, stay⟩ := stable ε hε
  -- A positive lower bound also works when the annulus is empty.
  have compact := (isCompact_closedBall (0 : E) r).inter_right
    (isClosed_le (continuous_const (y := ρ)) continuous_norm)
  obtain ⟨m, hm, low⟩ := compact.exists_forall_le'
    (h₃.mono (inter_subset_left.trans sub)) (a := 0) (by
      intro z hz'
      have nz : z ≠ 0 := norm_pos_iff.mp (hρ.trans_le hz'.2)
      exact pb ((mem_closedBall.mp hz'.1).trans_lt hrb) nz)
  let T := W₂ y / m + 1
  have hT : 0 ≤ T := add_nonneg (div_nonneg hy hm.le) zero_le_one
  refine ⟨T, hT, ?_⟩
  intro s hs I x hx si xs
  obtain ⟨future, small⟩ := trap s hs I x hx si xs
  refine ⟨future, ?_⟩
  have st : s ≤ s + T := le_add_of_nonneg_right hT
  have entry : ∃ u ∈ Icc s (s+T), ‖x u‖ < ρ := by
    by_contra! outside
    have loss := drop I x hx.1 s si (s+T) (future st) st
      (fun u hu => (small u hu.1).trans hrR) m (fun u hu =>
        low _ ⟨by simpa [mem_closedBall] using (small u hu.1).le, outside u hu⟩)
    have upper : V s (x s) ≤ W₂ y :=
      (bounds s hs _ ((small s le_rfl).trans hrR)).2.trans
        (ymax (by simpa [mem_closedBall] using (small s le_rfl).le))
    have nz := norm_pos_iff.mp (hρ.trans_le (outside _ (right_mem_Icc.mpr st)))
    have lower := (pa (by simpa using (small _ st).trans hra) nz).trans_le
      (bounds _ (hs.trans st) _ ((small _ st).trans hrR)).1
    have eq : m * T = W₂ y + m := by
      unfold T
      rw [mul_add, mul_div_cancel₀ _ hm.ne', mul_one]
    rw [mul_add, eq] at loss
    linarith
  obtain ⟨u, hu, xu⟩ := entry
  exact fun t ht => (stay u (hs.trans hu.1) I x hx (future hu.1) xu).2 t (hu.2.trans ht)

end FourVolumes.EQ02.UniformLyapunov
