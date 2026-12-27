import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.ApproxInjectivity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.TraceWitness

open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.C06_09Spec
open AN07.TensorTopologySpec

universe u v w

/-- The contraction is characterized by its restriction to the dense tensor product. -/
def injectiveComparison (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (Z : Type w) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] : Prop :=
    letI _n (b : Bool) : Norm (Space b 𝕜 Z X) :=
      ⟨value b 𝕜 Z X (normSeminorm 𝕜 Z) (normSeminorm 𝕜 X)⟩
    ∃ (c : ∀ b, NormedSpace.Core 𝕜 (Space b 𝕜 Z X))
      (h : ∀ b, topology b 𝕜 Z X =
        (PseudoEMetricSpace.ofSeminormedSpaceCore (c b).toCore).toUniformSpace.toTopologicalSpace),
      letI _g (b : Bool) := NormedAddCommGroup.ofCoreReplaceTopology (c b) (h b)
      letI _s (b : Bool) : NormedSpace 𝕜 (Space b 𝕜 Z X) := ⟨fun a x => ((c b).norm_smul a x).le⟩
      let E := fun b => Completion (Space b 𝕜 Z X)
      let i : ∀ b, Space b 𝕜 Z X →ₗᵢ[𝕜] E b := fun _ => Completion.toComplₗᵢ
      ∃ P : E true →L[𝕜] E false, ‖P‖ ≤ 1 ∧
        (∀ t : Z ⊗[𝕜] X, P (i true t) = i false t) ∧ Function.Injective P

/-- No universe restriction on the auxiliary space in the forward implication. -/
def forward : Prop := ApproxInjectivitySpec.injectivity.{u,v,w}

/-- The universe of Z includes the dual of X. The same operator J occurs in both tests. -/
def criteria : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X],
    let D := X →L[𝕜] 𝕜
    letI : Norm (Space true 𝕜 D X) :=
      ⟨value true 𝕜 D X (normSeminorm 𝕜 D) (normSeminorm 𝕜 X)⟩
    ∃ (c : NormedSpace.Core 𝕜 (Space true 𝕜 D X))
      (h : topology true 𝕜 D X =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace),
      letI := NormedAddCommGroup.ofCoreReplaceTopology c h
      letI : NormedSpace 𝕜 (Space true 𝕜 D X) := ⟨fun a x => (c.norm_smul a x).le⟩
      let E := Completion (Space true 𝕜 D X)
      let i : Space true 𝕜 D X →ₗᵢ[𝕜] E := Completion.toComplₗᵢ
      ∃ (J : E →L[𝕜] Specs.approximable 𝕜 X X) (tr : E →L[𝕜] 𝕜),
        (∀ t : D ⊗[𝕜] X, (J (i t)).val = FiniteRankTensorSpec.mapValue 𝕜 X X t) ∧
        (∀ (f : D) x, tr (i (f ⊗ₜ[𝕜] x)) = f x) ∧
        (Specs.HasApproximationProperty 𝕜 X ↔
          ∀ (Z : Type (max u v)) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z],
            injectiveComparison 𝕜 X Z) ∧
        (Specs.HasApproximationProperty 𝕜 X ↔ Function.Injective J) ∧
        (Specs.HasApproximationProperty 𝕜 X ↔ ∀ u : E, J u = 0 → tr u = 0)

end JointAnalysis.AN08.C06_09Spec
