import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorTopology

open Filter ExpandedFA.P1
open scoped Topology
namespace JointAnalysis.AN07.EquicontinuousTestsSpec
open TensorTopologySpec D03_01Spec

def diskCriterion : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E],
    TVS 𝕜 E → ∀ A : Set (E →L[𝕜] 𝕜),
    Equicontinuous (fun φ : A => fun x => φ.val x) ↔
      ∃ p : Seminorm 𝕜 E, Continuous p ∧ A ⊆ dualDisk p

/-- The uniform estimate on each product holds eventually with one index
threshold for the entire product. Arbitrary filters characterize the topology. -/
def uniformConvergence : Prop :=
  ∀ {𝕜 E F I : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F],
    TVS 𝕜 E → TVS 𝕜 F → ∀ (l : Filter I) (v : I → Space false 𝕜 E F)
      (u : Space false 𝕜 E F),
    Tendsto v l (𝓝 u) ↔
      ∀ (A : Set (E →L[𝕜] 𝕜)) (B : Set (F →L[𝕜] 𝕜)),
        Equicontinuous (fun φ : A => fun x => φ.val x) →
        Equicontinuous (fun ψ : B => fun y => ψ.val y) →
        ∀ r : ℝ, 0 < r → ∀ᶠ i in l, ∀ φ ∈ A, ∀ ψ ∈ B,
          ‖productEvalValue φ ψ (v i) - productEvalValue φ ψ u‖ < r

def singleBound : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    (L : Space false 𝕜 E F →L[𝕜] 𝕜),
    ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (C : ℝ),
      Continuous p ∧ Continuous q ∧ 0 < C ∧ ∀ u, ‖L u‖ ≤ C * injectiveValue p q u

end JointAnalysis.AN07.EquicontinuousTestsSpec
