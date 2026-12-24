import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M151
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MPreGerm
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MFixedCount

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M153
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MPreGerm
open Filter Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.M151

private theorem effectiveTime_of_eventually_le {c : ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {i j : ℕ → ℕ} (hj : j ∈ Scales.effectiveTimes c U r)
    (hij : ∀ᶠ n in Limits.freeFilter U, i n ≤ j n) :
    i ∈ Scales.effectiveTimes c U r := by
  obtain ⟨δ, hδ, hj⟩ := hj
  refine ⟨δ, hδ, (hj.and hij).mono ?_⟩
  rintro n ⟨hjn, hijn⟩
  refine hjn.trans (Finset.le_inf_iff.mpr ?_)
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  exact Finset.inf_le (Finset.mem_Icc.mpr ⟨hk'.1, hk'.2.trans hijn⟩)

private theorem rescaledIterate_convergesOn_univ {c : ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {i : ℕ → ℕ} {D : Set ℂ} {G : ℂ → ℂ}
    (h : Limits.HolomorphicConvergesOn (Limits.freeFilter U) (fun _ => D) D
      (Scales.rescaledIterate c r i) G) :
    Limits.HolomorphicConvergesOn (Limits.freeFilter U) (fun _ => Set.univ) D
      (Scales.rescaledIterate c r i) G := by
  have hf : Differentiable ℂ (Specs.YeChenExp.Exp.f c) := fun z =>
    ((Complex.hasDerivAt_exp z).const_mul c).differentiableAt
  refine ⟨h.1, Eventually.of_forall fun n => ⟨isOpen_univ, fun z _ => ?_⟩,
    fun K hK hKD => ⟨Eventually.of_forall fun _ => subset_univ K, (h.2.2 hK hKD).2⟩⟩
  have hscale : Differentiable ℂ (fun w : ℂ => (r n : ℂ) * w) :=
    differentiable_id.const_mul _
  exact (((hf.iterate (i n)).comp hscale).div_const (r n : ℂ)) z

/-- Theorem 15.1 from the preliminary germ and the exclusion of identity limits. -/
theorem parabolic_germ_at_vanishing_width_conditional
    (hpre : MPreGerm.vanishing_width_preliminary_germ_type)
    (h153 : M153.countability_and_exclusion_of_identity_limits_type) :
    parabolic_germ_at_vanishing_width_type := by
  intro c U r hr
  refine (fun hconstruct => And.intro hconstruct ?_) ?_
  · have hcount : (parabolicLimitPoints c U r).Countable := by
      refine (limitFixedPoints_countable c U r hr).mono ?_
      rintro ζ ⟨a, η, i, G, hζ, _, hG, hfix, _, hne⟩
      exact ⟨a, η, i, G, hζ, hG, hfix, hne⟩
    refine ⟨hcount, hcount.mono ?_⟩
    rintro ζ ⟨μ, Γ, m, x, q, hhist⟩
    obtain ⟨T, w, η, G, _, hη, _, hT, _, _, hconv, _, hfix, hderiv, hne⟩ :=
      hconstruct μ Γ m x q ζ hhist
    exact ⟨ζ, η, T, G, Metric.mem_ball_self hη, hT,
      rescaledIterate_convergesOn_univ hconv, hfix, hderiv, hne⟩
  · intro μ Γ m x q ζ hhist
    obtain ⟨T, w, η, G, hw, hη, hlag, hy, hinj, hconv, hG, hfix, hderiv⟩ :=
      hpre c μ Γ U r m x q ζ hhist
    obtain ⟨hreg, _, _, _, _, _, _, hq⟩ := hhist.1
    have hT := effectiveTime_of_eventually_le hq
      (hlag.mono fun _ hn => hn.2.1.le)
    have hne : ¬ EqOn G id (Base.disk ζ η) := by
      intro heq
      apply (h153 c μ U r hreg hr).2.2 T ζ η hT (hlag.mono fun _ hn => hn.1) hη
      refine ⟨⟨Metric.isOpen_ball, fun _ _ => differentiableAt_id⟩, hconv.2.1, ?_⟩
      intro K hK hKD
      obtain ⟨hdom, hlim⟩ := hconv.2.2 hK hKD
      exact ⟨hdom, hlim.congr_right (heq.mono hKD)⟩
    exact ⟨T, w, η, G, hw, hη, hlag, hT, hy, hinj, hconv, hG, hfix, hderiv, hne⟩

end YeChenExp

theorem _root_.«YeChenExp».«parabolic_germ_at_vanishing_width» : _root_.«Specs».«YeChenExp».«M151».«parabolic_germ_at_vanishing_width_type» :=
  @_root_.«YeChenExp».«parabolic_germ_at_vanishing_width_conditional» (@_root_.«YeChenExp».«vanishing_width_preliminary_germ») (@_root_.«YeChenExp».«countability_and_exclusion_of_identity_limits»)
