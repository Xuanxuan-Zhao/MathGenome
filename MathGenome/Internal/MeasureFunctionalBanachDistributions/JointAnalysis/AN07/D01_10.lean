import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Links
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearMap

namespace JointAnalysis.AN07

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- A Hausdorff locally convex space is nuclear when each continuous
seminorm admits a nuclear canonical link from a dominating seminorm. -/
def IsNuclearSpace : Prop := D01_10.Spec.NuclearSpaceValue 𝕜 E

theorem isNuclearSpace_iff :
    IsNuclearSpace 𝕜 E ↔ ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∃ h : p ≤ q, IsNuclearMap (Links.J h) := by
  constructor
  · rintro ⟨H, h⟩ p hp
    obtain ⟨q, hq, hpq, T, ht, _, hn⟩ := h p hp
    have he : T = Links.J hpq := Links.J_unique hpq T ht
    refine ⟨q, hq, hpq, ?_⟩
    rw [← he]
    exact hn
  · intro h
    refine ⟨fun p => NullQuotient.existsNormedCopy p, ?_⟩
    dsimp only
    intro p hp
    obtain ⟨q, hq, hpq, hn⟩ := h p hp
    exact ⟨q, hq, hpq, Links.J hpq, Links.J_j hpq, Links.norm_J_le hpq, hn⟩

end JointAnalysis.AN07
