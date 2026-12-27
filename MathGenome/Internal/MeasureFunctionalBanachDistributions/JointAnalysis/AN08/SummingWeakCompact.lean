import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SummingWeakCompact
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.OptimalFactor
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SummingInclusion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C01_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C01_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.VectorLpReflexive
import Mathlib.Analysis.LocallyConvex.WeakSpace

open MeasureTheory ExpandedFA.PartIV.VectorLpReflexive
namespace JointAnalysis.AN08.Summing
universe u v w

private theorem compactInducedImage {A B : Type*} [t : TopologicalSpace B] (f : A → B)
    {s : Set A} (h : @IsCompact A (TopologicalSpace.induced f t) s) : IsCompact (f '' s) := by
  let _ := TopologicalSpace.induced f t
  exact h.image continuous_induced_dom

private theorem compactImage {𝕜 : Type} [RCLike 𝕜] {E : Type w} {Y : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hE : ExpandedFA.P1.C04CanonicalMap.Spec.IsReflexiveValue 𝕜 E) (U : E →L[𝕜] Y) :
    IsCompact (toWeakSpace 𝕜 Y '' (U '' {x : E | ‖x‖ ≤ 1})) := by
  have hb := (C01_01.goldstine_and_reflexive_ball.2.1 𝕜 E).mp hE
  rw [AN07.WeakModels.weak 𝕜 E] at hb
  have hc : IsCompact (toWeakSpace 𝕜 E '' {x : E | ‖x‖ ≤ 1}) :=
    compactInducedImage (toWeakSpace 𝕜 E) hb
  rw [Set.image_image]
  have hi := hc.image (WeakSpace.map U).continuous
  rw [Set.image_image] at hi
  exact hi

theorem weakCompact {𝕜 : Type} [RCLike 𝕜] {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {p : ℝ} (hp : 1 ≤ p) (T : X →L[𝕜] Y) (hT : AbsolutelySumming p T) :
    IsCompact (closure (toWeakSpace 𝕜 Y '' (T '' Metric.closedBall (0 : X) 1))) := by
  let q := max p 2
  have hq : 1 < q := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _)
  have ht : AbsolutelySumming q T := Set.Nonempty.mono (constants_mono hp (le_max_left p 2) T) hT
  let K := {φ : WeakDual 𝕜 X | ‖φ.toStrongDual‖ ≤ 1}
  have hK : NormingSet.IsNorming K := Pietsch.fullBall 𝕜 X
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  obtain ⟨μ, hμ⟩ := Pietsch.optimalMeasure hK hq.le ht
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.2.1
  let : IsProbabilityMeasure μ := hμ.2.2.2.1
  have hr : 1 < ENNReal.ofReal q := ENNReal.one_lt_ofReal.mpr hq
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨hr.le⟩
  let j := ContinuousMap.toLp (E := 𝕜) (ENNReal.ofReal q) μ 𝕜
  let F := j.toLinearMap.comp (NormingSet.evaluation K)
  let E := (LinearMap.range F).topologicalClosure
  have hclosed : IsClosed (E : Set (Lp 𝕜 (ENNReal.ofReal q) μ)) :=
    (LinearMap.range F).isClosed_topologicalClosure
  let : CompleteSpace E := hclosed.completeSpace_coe
  have hLp := lp_reflexive 𝕜 (endpoint_counterexamples 𝕜).1 μ _ hr ENNReal.ofReal_ne_top
  have hE := (C01_04.subspaceAndQuotient 𝕜 _ hLp E hclosed).1
  obtain ⟨U, _, hu⟩ := optimalFactor K T μ ht hμ
  have hc := compactImage hE U
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  apply Set.image_mono
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨⟨F x, (LinearMap.range F).le_topologicalClosure ⟨x, rfl⟩⟩, ?_, hu x⟩
  change ‖j (NormingSet.evaluation K x)‖ ≤ 1
  have hj := toLp_summing 𝕜 μ hq.le
  have hj' : ‖j‖ ≤ 1 := (norm_le_piNorm hq.le j hj.1).trans hj.2
  refine (j.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hj').trans ?_)
  rw [NormingSet.norm_evaluation K hK x]
  simpa using hx

end JointAnalysis.AN08.Summing
