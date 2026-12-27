import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.LpMAP
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.ContinuousMAP
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_COMPACT
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C04_CANONICAL
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C01ExamplesComplete
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_07

open ExpandedFA.P1 ExpandedFA.P1.C01SequenceSpaces Filter Topology
namespace JointAnalysis.AN08
universe u v

theorem hilbertNet : Specs.hilbertNet.{u,v} := by
  intro 𝕜 H _ _ _ _ K D hD δ cover
  let V := Submodule.span 𝕜 D
  let : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 hD
  refine ⟨V.starProjection, ?_, V.starProjection_norm_le, ?_, ?_⟩
  · change FiniteDimensional 𝕜 V.starProjection.toLinearMap.range
    rw [V.range_starProjection]
    infer_instance
  · rw [V.range_starProjection]
    exact finrank_span_le_ncard D hD
  · intro x hx
    obtain ⟨z, hz, he⟩ := cover x hx
    rw [norm_sub_rev, V.starProjection_minimal]
    let y : V := ⟨z, Submodule.subset_span hz⟩
    exact (ciInf_le (show BddBelow (Set.range fun w : V => ‖x - (w : H)‖) from
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩) y).trans he

theorem hilbertMAP : Specs.hilbertMAP.{u,v} := by
  intro 𝕜 H _ _ _ _
  apply (hasLambdaBAP_iff_finite 𝕜 H 1 le_rfl).mpr
  intro S hS ε hε
  obtain ⟨F, hf, hn, _, he⟩ := hilbertNet 𝕜 H S S hS 0
    (fun x hx => ⟨x, hx, by simp⟩)
  exact ⟨F, hf, hn, fun x hx => (he x hx).trans_lt hε⟩

theorem schauderBAP : Specs.schauderBAP.{u,v} := by
  intro 𝕜 E _ _ _ _ e h
  obtain ⟨P, ha, hb, _, hf, hr, hu⟩ := Bases.compactApproximants h
  refine ⟨P, ha, fun n => ⟨hf n, hr n, hb n⟩, hu, ?_⟩
  let M := C15PartialSums.Spec.basisConstant P
  have ht (x : E) : Tendsto (fun n => P n x) atTop (𝓝 x) := by
    simp only [ha]
    exact C15Basis.rawPartialSum_tendsto h x
  have hM : 1 ≤ M := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (h.1 0))
    rw [one_mul]
    exact le_of_tendsto (ht (e 0)).norm (Eventually.of_forall fun n =>
      ((P n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)))
  exact hasLambdaBAP_of_net 𝕜 E M hM ℕ P (fun n => ⟨hf n, hb n⟩) ht

private theorem mapOfConstantOne {𝕜 E : Type u} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {e : ℕ → E}
    (h : C15Basis.IsRawSchauderBasis (𝕜 := 𝕜) e)
    (hc : C15Canonical.Spec.ConstantOne h) : Specs.HasMetricApproximationProperty 𝕜 E := by
  obtain ⟨P, hp, _, _, hB⟩ := schauderBAP h
  obtain ⟨T, ht, _, _, _, hT⟩ := hc
  have eq : P = T := funext fun n => ContinuousLinearMap.ext fun x =>
    (hp n x).trans (ht n x).symm
  rw [eq, C15PartialSums.Spec.basisConstant, hT] at hB
  exact hB

theorem sequenceLpMAP : Specs.sequenceLpMAP.{u} := by
  intro 𝕜 _ p _ hp
  obtain ⟨h, _⟩ := (Canonical.lpBasis 𝕜 p hp).1
  exact mapOfConstantOne h (C15Canonical.canonical_lp_basis_constant 𝕜 p hp h)

theorem sequenceC0MAP : Specs.sequenceC0MAP.{u} := by
  intro 𝕜 _
  let : CompleteSpace (SequenceC0 𝕜) :=
    (C01ExamplesComplete.sequence_c0_closed 𝕜).isComplete.completeSpace_coe
  obtain ⟨h, _⟩ := (Canonical.c0Basis 𝕜).1
  exact mapOfConstantOne h (C15Canonical.canonical_c0_basis_constant 𝕜 h)

theorem functionSpacesMAP : Specs.functionSpacesMAP.{u,v} :=
  ⟨lpMAP, continuousMap_MAP⟩

end JointAnalysis.AN08
