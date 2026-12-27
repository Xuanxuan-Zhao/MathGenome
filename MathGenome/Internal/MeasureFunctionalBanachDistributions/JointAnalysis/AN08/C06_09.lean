import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_09
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.ApproxInjectivity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.TraceWitness

namespace JointAnalysis.AN08.C06_09
open AN07 C06_01 C06_03 TensorFunctors TensorTrace

universe u v w

theorem forward : C06_09Spec.forward.{u,v,w} := ApproxInjectivity.injectivity

variable (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- Any contraction specified by the identity on finite tensors is the comparison map. -/
theorem comparison_test (Z : Type w) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] :
    C06_09Spec.injectiveComparison 𝕜 X Z ↔ Function.Injective (comparison 𝕜 Z X) := by
  constructor
  · rintro ⟨c, h, P, _, hP, hi⟩
    have eq : P = comparison 𝕜 Z X := by
      apply DFunLike.coe_injective
      apply (dense_inclusion true 𝕜 Z X).equalizer P.continuous (comparison 𝕜 Z X).continuous
      funext t
      exact (hP t).trans (comparison_inclusion 𝕜 Z X t).symm
    exact eq ▸ hi
  · intro hi
    exact ⟨fun b => D03_02.tensorCore b 𝕜 Z X, fun b => D03_02.tensorTopology_eq b 𝕜 Z X,
      comparison 𝕜 Z X, norm_comparison_le 𝕜 Z X, comparison_inclusion 𝕜 Z X, hi⟩

variable [CompleteSpace X]

theorem trace_of_injective (hi : Function.Injective (projectiveJ 𝕜 X X)) :
    ∀ t, projectiveJ 𝕜 X X t = 0 → trace 𝕜 X t = 0 := by
  intro t ht
  have hz : t = 0 := hi (ht.trans (map_zero _).symm)
  rw [hz, map_zero]

theorem ap_iff_trace :
    Specs.HasApproximationProperty 𝕜 X ↔
      ∀ t, projectiveJ 𝕜 X X t = 0 → trace 𝕜 X t = 0 := by
  constructor
  · intro h
    exact trace_of_injective 𝕜 X ((injectiveJ 𝕜 X X).injective.comp
      (ApproxInjectivity.comparison_injective (Z := X →L[𝕜] 𝕜) h))
  · intro h
    by_contra hn
    obtain ⟨t, ht, he⟩ := TraceWitness.exists_trace_one 𝕜 X hn
    exact zero_ne_one ((h t ht).symm.trans he)

theorem ap_iff_injective :
    Specs.HasApproximationProperty 𝕜 X ↔ Function.Injective (projectiveJ 𝕜 X X) := by
  constructor
  · intro h
    exact (injectiveJ 𝕜 X X).injective.comp
      (ApproxInjectivity.comparison_injective (Z := X →L[𝕜] 𝕜) h)
  · exact fun hi => (ap_iff_trace 𝕜 X).mpr (trace_of_injective 𝕜 X hi)

theorem criteria : C06_09Spec.criteria.{u,v} := by
  intro K E _ _ _ _
  refine ⟨D03_02.tensorCore true K (E →L[K] K) E,
    D03_02.tensorTopology_eq true K (E →L[K] K) E,
    projectiveJ K E E, trace K E, projectiveJ_inclusion K E E, trace_tmul K E,
    ⟨fun h => forward K E h, ?_⟩, ap_iff_injective K E, ap_iff_trace K E⟩
  intro h
  have hi := (comparison_test K E (E →L[K] K)).mp (h (E →L[K] K))
  exact (ap_iff_injective K E).mpr ((injectiveJ K E E).injective.comp hi)

end JointAnalysis.AN08.C06_09
