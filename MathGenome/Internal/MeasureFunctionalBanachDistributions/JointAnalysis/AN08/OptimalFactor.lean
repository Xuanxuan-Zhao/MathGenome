import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.OptimalFactor
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NormingSet
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.InclusionSumming
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SummingIdeal
import Mathlib.Analysis.Normed.Operator.Extend
import Batteries.Tactic.OpenPrivate

open MeasureTheory
namespace JointAnalysis.AN08.Summing
universe u v

open private scale from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SummingIdeal

theorem optimalFactor {𝕜 : Type} [RCLike 𝕜] [SecondCountableTopology 𝕜]
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (K : Set (WeakDual 𝕜 X)) [MeasurableSpace K] [BorelSpace K]
    (T : X →L[𝕜] Y) {p : ℝ} (μ : Measure K)
    (hT : AbsolutelySumming p T)
    (h : NormingSet.Dominates K T p (piNorm p T) μ) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp h.1.2.1
    letI : IsProbabilityMeasure μ := h.2.2.2.1
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by simpa using ENNReal.ofReal_le_ofReal h.2.1⟩
    let j := ContinuousMap.toLp (E := 𝕜) (ENNReal.ofReal p) μ 𝕜
    let F := j.toLinearMap.comp (NormingSet.evaluation K)
    let E := (LinearMap.range F).topologicalClosure
    ∃ U : E →L[𝕜] Y, ‖U‖ = piNorm p T ∧
      ∀ x : X, U ⟨F x, (LinearMap.range F).le_topologicalClosure ⟨x, rfl⟩⟩ = T x := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp h.1.2.1
  let : IsProbabilityMeasure μ := h.2.2.2.1
  have hp := h.2.1
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  intro j F E
  let e := F.codRestrict E (fun x => (LinearMap.range F).le_topologicalClosure ⟨x, rfl⟩)
  have hd : DenseRange e := by
    intro z
    apply closure_subtype.mpr
    rw [← Set.range_comp]
    exact z.property
  have hb (x : X) : ‖T.toLinearMap x‖ ≤ piNorm p T * ‖e x‖ := by
    let g := NormingSet.evaluation K x
    have hp0 := zero_lt_one.trans_le hp
    have hne := (ENNReal.ofReal_pos.mpr hp0).ne'
    change ‖T x‖ ≤ piNorm p T * ‖j g‖
    rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := 𝕜)
      (p := ENNReal.ofReal p) μ g), toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hne ENNReal.ofReal_ne_top
        (ContinuousMap.memLp μ 𝕜 g (p := ENNReal.ofReal p)).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← one_div]
    exact h.2.2.2.2.2 x
  let U := T.toLinearMap.extendOfNorm e
  have he (x : X) : U (e x) = T x :=
    LinearMap.extendOfNorm_eq hd ⟨_, hb⟩ x
  refine ⟨U, le_antisymm (LinearMap.opNorm_extendOfNorm_le hd h.2.2.1 hb) ?_, he⟩
  have hv (x : X) : ‖NormingSet.evaluation K x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul, NormingSet.norm_evaluation K h.1 x]
  let V := (NormingSet.evaluation K).mkContinuous 1 hv
  have hV : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one hv
  obtain ⟨hj, hj1⟩ := toLp_summing 𝕜 μ hp
  apply (isLeast_piNorm p T hT).2
  refine ⟨norm_nonneg U, fun m a => ?_⟩
  have hw := (weakNorm_bounds 𝕜 hp a).2.2.2.1
  have hwV := (weakNorm_comp hp V a).trans (mul_le_of_le_one_left hw hV)
  have hjV : listNorm p (j ∘ (V ∘ a)) ≤ weakNorm 𝕜 p a :=
    ((isLeast_piNorm p j hj).1.2 m (V ∘ a)).trans
      ((mul_le_of_le_one_left (weakNorm_bounds 𝕜 hp (V ∘ a)).2.2.2.1 hj1).trans hwV)
  refine (scale hp (norm_nonneg U) (j ∘ (V ∘ a)) (T ∘ a) ?_).trans
    (mul_le_mul_of_nonneg_left hjV (norm_nonneg U))
  intro i
  change ‖T (a i)‖ ≤ ‖U‖ * ‖e (a i)‖
  rw [← he]
  exact U.le_opNorm _

end JointAnalysis.AN08.Summing
