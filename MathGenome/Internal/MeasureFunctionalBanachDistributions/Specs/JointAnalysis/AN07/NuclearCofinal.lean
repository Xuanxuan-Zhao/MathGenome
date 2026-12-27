import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_10

namespace JointAnalysis.AN07.NuclearCofinal.Spec
open JointAnalysis.AN07.NullQuotient UniformSpace ExpandedFA.P1.C01Norm

/-- Nuclearity of the unique link determined on the dense images. -/
def Link {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {p q : Seminorm 𝕜 E} (_h : p ≤ q) : Prop :=
  ∃ H : ∀ p : Seminorm 𝕜 E, NullQuotient.Spec.Realization p,
    letI _ng : ∀ p : Seminorm 𝕜 E, NormedAddCommGroup (V p) :=
      fun p => normedGroup (H p).choose (H p).choose_spec.choose
    letI _ns : ∀ p : Seminorm 𝕜 E, NormedSpace 𝕜 (V p) :=
      fun p => { norm_smul_le := fun a z => (map_smul_eq_mul (H p).choose a z).le }
    let j := fun p : Seminorm 𝕜 E =>
      (Completion.toComplₗᵢ : V p →ₗᵢ[𝕜] Completion (V p)).toLinearMap.comp (proj p)
    ∃ T : Completion (V q) →L[𝕜] Completion (V p),
      (∀ x, T (j q x) = j p x) ∧ ‖T‖ ≤ 1 ∧ Specs.JointAnalysis.AN07.IsNuclearMap T

def MonotoneLink : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {p a b q : Seminorm 𝕜 E} (ha : p ≤ a) (h : a ≤ b) (hb : b ≤ q),
    Link h → Link ((ha.trans h).trans hb)

def Cofinal : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]
    (S : Set (Seminorm 𝕜 E)),
    (∀ p ∈ S, Continuous p) →
    (∀ p : Seminorm 𝕜 E, Continuous p → ∃ a ∈ S, p ≤ a) →
    (∀ a ∈ S, ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∃ h : a ≤ q, Link h) →
    D01_10.Spec.NuclearSpaceValue 𝕜 E

end JointAnalysis.AN07.NuclearCofinal.Spec
