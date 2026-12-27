import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_03

namespace JointAnalysis.AN07.C01_04

open UniformSpace

private theorem norm_class {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (M : Submodule 𝕜 E) (x : E) :
    ‖M.mkQ x‖ = Metric.infDist x (M : Set E) :=
  QuotientAddGroup.norm_mk (S := M.toAddSubgroup) x

theorem completing_quotient : Spec.CompletingQuotient := by
  intro 𝕜 E _ _ _ M hM i N
  have hN : IsClosed (N : Set (Completion E)) :=
    (M.map i.toLinearMap).isClosed_topologicalClosure
  have hcomp : CompleteSpace (Completion E ⧸ N) :=
    C01_03.quotient_complete 𝕜 (Completion E) N
  let f := M.mapQ N i.toLinearMap
    (Submodule.map_le_iff_le_comap.mp (M.map i.toLinearMap).le_topologicalClosure)
  have hf : ∀ z, ‖f z‖ = ‖z‖ := by
    intro z
    obtain ⟨x, rfl⟩ := M.mkQ_surjective z
    change ‖N.mkQ (i x)‖ = ‖M.mkQ x‖
    rw [norm_class, norm_class]
    change Metric.infDist (i x) (closure (i '' (M : Set E))) = _
    rw [Metric.infDist_closure, Metric.infDist_image i.isometry]
  let j : (E ⧸ M) →ₗᵢ[𝕜] (Completion E ⧸ N) := ⟨f, hf⟩
  have hj : DenseRange j := by
    have hq : Function.Surjective N.mkQL := N.mkQ_surjective
    have hi : DenseRange i := Completion.denseRange_coe
    have hd := hq.denseRange.comp hi N.mkQL.continuous
    have hs : Set.range (N.mkQL ∘ i) ⊆ Set.range j := by
      rintro _ ⟨x, rfl⟩
      exact ⟨M.mkQ x, rfl⟩
    exact Dense.mono hs hd
  obtain ⟨U, hU, hu⟩ := C01_02.completion_uniqueness 𝕜 (E ⧸ M)
    (Completion (E ⧸ M)) (Completion E ⧸ N) Completion.toComplₗᵢ j
    Completion.denseRange_coe hj
  refine ⟨U, fun x => hU (M.mkQ x), ?_⟩
  intro V hV
  apply hu V
  intro z
  obtain ⟨x, rfl⟩ := M.mkQ_surjective z
  exact hV x

end JointAnalysis.AN07.C01_04
