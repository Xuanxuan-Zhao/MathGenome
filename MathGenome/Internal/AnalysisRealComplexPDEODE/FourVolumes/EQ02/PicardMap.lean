import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.BoxIteration
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C03_09

open Set Filter MeasureTheory
open scoped Topology
namespace FourVolumes.EQ02

theorem picardMap_estimates :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s₀ a : ℝ} {c : E} {b M L h : ℝ}
    {J : Set ℝ} [CompactSpace ↥J] {s : J} {ξ : ↥(Metric.closedBall c b)},
    BoxBound f s₀ a c b M → BoxLipschitz f s₀ a c b L →
    SolutionInterval J → J ⊆ Icc (s₀ - a) (s₀ + a) →
    (∀ t ∈ J, |t - (s : ℝ)| ≤ h) → ‖(ξ : E) - c‖ + M * h ≤ b →
    ∃ H : PicardPreserves f s ξ,
      (∀ z w : BallPath J c b, ballPathDist (picardMap f s ξ H z) (picardMap f s ξ H w)
        ≤ L * h * ballPathDist z w) ∧
      (∀ z : BallPath J c b, picardMap f s ξ H z = z ↔
        ClassicalIVP (ClosedBox s₀ a c b) f J (ballPathFun z) s ξ) ∧
      (L * h < 1 → ∃ p : BallPath J c b, picardMap f s ξ H p = p ∧
        (∀ w, picardMap f s ξ H w = w → w = p) ∧
        ClassicalIVP (ClosedBox s₀ a c b) f J (ballPathFun p) s ξ ∧
        ∀ z : BallPath J c b, Tendsto (picardIterate f s ξ H z) atTop (𝓝 p) ∧
          ∀ j : ℕ, ballPathDist (picardIterate f s ξ H z j) p ≤
            (L * h) ^ j * ballPathDist (picardMap f s ξ H z) z / (1 - L * h)) := by
  intro E _ _ _ f s₀ a c b M L h J _ s ξ hf hl hj sub time room
  have h0 := (abs_nonneg _).trans (time s s.property)
  have q0 := mul_nonneg hl.1 h0
  have H : PicardPreserves f s ξ := hf.preserves hj.1 sub fun t ht =>
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (time t ht) hf.2.2.1)).trans room
  have graph (z : BallPath J c b) : GraphIn (ClosedBox s₀ a c b) J (ballPathFun z) := by
    intro t ht
    refine ⟨sub ht, ?_⟩
    change ballPathFun z t ∈ Metric.closedBall c b
    rw [ballPathFun_apply z ⟨t, ht⟩]
    exact (z ⟨t, ht⟩).property
  let g := fun (z : BallPath J c b) r => f r (ballPathFun z r)
  have hint (z : BallPath J c b) (t : J) :
      IntervalIntegrable (g z) volume (s : ℝ) t := by
    have hg : ContinuousOn (g z) J :=
      hf.2.2.2.1.comp (continuousOn_id.prodMk (ballPathFun_continuousOn z)) (graph z)
    exact (hg.mono (hj.1.uIcc_subset s.property t.property)).intervalIntegrable
  let K := picardMap f s ξ H
  have lip (z w : BallPath J c b) : dist (K z) (K w) ≤ L * h * dist z w := by
    apply (ContinuousMap.dist_le (mul_nonneg q0 dist_nonneg)).mpr
    intro t
    change dist ((ξ : E) + ∫ r in (s : ℝ)..(t : ℝ), g z r)
      ((ξ : E) + ∫ r in (s : ℝ)..(t : ℝ), g w r) ≤ _
    rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub (hint z t) (hint w t)]
    refine le_trans (b := L * dist z w * |(t : ℝ) - (s : ℝ)|) ?_ ?_
    · apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      have hrJ := hj.1.uIcc_subset s.property t.property (uIoc_subset_uIcc hr)
      refine (hl.2 r (sub hrJ) _ (graph z r hrJ).2 _ (graph w r hrJ).2).trans ?_
      apply mul_le_mul_of_nonneg_left _ hl.1
      rw [← dist_eq_norm, ballPathFun_apply z ⟨r, hrJ⟩, ballPathFun_apply w ⟨r, hrJ⟩]
      exact ContinuousMap.dist_apply_le_dist (f := z) (g := w) ⟨r, hrJ⟩
    · rw [mul_right_comm L h]
      exact mul_le_mul_of_nonneg_left (time t t.property) (mul_nonneg hl.1 dist_nonneg)
  have criterion (z : BallPath J c b) : K z = z ↔
      ClassicalIVP (ClosedBox s₀ a c b) f J (ballPathFun z) s ξ := by
    rw [ivp_iff_integral hj s.property (graph z) (ballPathFun_continuousOn z) hf.2.2.2.1]
    constructor
    · intro eq t ht
      rw [ballPathFun_apply z ⟨t, ht⟩]
      exact congrArg (fun w : BallPath J c b => (w ⟨t, ht⟩ : E)) eq.symm
    · intro eq
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      exact (eq t t.property).symm.trans (ballPathFun_apply z t)
  refine ⟨H, lip, criterion, fun hq => ?_⟩
  letI := FiniteDimensional.complete ℝ E
  letI : Nonempty (BallPath J c b) := ⟨constantBallPath J ξ⟩
  obtain ⟨p, fixed, unique, conv⟩ :=
    FourVolumes.AN01.contractionPrinciple K (L * h) q0 hq lip
  refine ⟨p, fixed, unique, (criterion p).mp fixed, fun z => ?_⟩
  have orbit := conv (picardIterate f s ξ H z) (fun n => Function.iterate_succ_apply' K n z)
  exact ⟨orbit.1, fun j => (orbit.2 j).1⟩

end FourVolumes.EQ02
