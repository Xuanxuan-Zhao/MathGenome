import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_16
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.DiagonalLCS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearCompact
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D01_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C05_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BaireBarrels

namespace JointAnalysis.AN07.D01_16
open ExpandedFA.P1 Links DiagonalLCS Topology

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]

theorem compact_coordinate (hn : IsNuclearSpace 𝕜 E) (S : Set E) (hs : Bounded S)
    (p : Seminorm 𝕜 E) (hp : Continuous p) : IsCompact (closure (j p '' S)) := by
  obtain ⟨q, hq, h, hJ⟩ := (isNuclearSpace_iff 𝕜 E).mp hn p hp
  have hl : LCS 𝕜 E := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  obtain ⟨r, hr⟩ := (C02_03.bounded_iff_seminorm_bddAbove 𝕜 _ S
    (C02_01.converse 𝕜 E hl).1).mp hs ⟨q, hq⟩
  have hb : Bornology.IsBounded (j q '' S) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨r, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [norm_j]
    exact hr ⟨x, hx, rfl⟩
  have hc := nuclearCompact hJ _ hb
  rw [Set.image_image] at hc
  simpa only [J_j] using hc

theorem compact_closure (hc : TranslationComplete E) (hn : IsNuclearSpace 𝕜 E)
    (S : Set E) (hs : Bounded S) : IsCompact (closure S) := by
  have hl : LCS 𝕜 E := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hd : IsClosedEmbedding (diag 𝕜 E) :=
    ⟨embedding 𝕜 E hl, closed_range 𝕜 E hl hc⟩
  rw [hd.isEmbedding.isCompact_iff, ← hd.closure_image_eq]
  have hk := isCompact_univ_pi (fun p : {p : Seminorm 𝕜 E // Continuous p} =>
    compact_coordinate 𝕜 E hn S hs p.val p.property)
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  rintro _ ⟨x, hx, rfl⟩ p _
  exact subset_closure ⟨x, hx, rfl⟩

theorem frechet_montel (hf : FrechetSpace 𝕜 E) (hn : IsNuclearSpace 𝕜 E) :
    IsMontel 𝕜 E := by
  let := C05_01.fSpaceBaire 𝕜 E hf.1
  refine ⟨baireBarrelled 𝕜 E ⟨⟨inferInstance, inferInstance⟩, hf.2⟩, ?_⟩
  intro S hclosed hs
  obtain ⟨_, _, _, hc⟩ := hf.1
  exact hclosed.closure_eq ▸ compact_closure 𝕜 E hc hn S hs

end JointAnalysis.AN07.D01_16
