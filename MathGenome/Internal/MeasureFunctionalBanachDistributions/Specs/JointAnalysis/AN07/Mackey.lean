import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakModels
import Mathlib.Analysis.LocallyConvex.WithSeminorms

namespace JointAnalysis.AN07.Mackey.Spec

open ExpandedFA.P1.C12DualPairSpec
noncomputable section
universe u v w

variable {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Separation is unnecessary for the construction. Use the underlying real
space for convexity and the full scalar field for balancedness. -/
def DiskValue (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) : Type w :=
  letI := Module.restrictScalars ℝ 𝕜 F
  {K : Set F // 0 ∈ K ∧ Convex ℝ K ∧ Balanced 𝕜 K ∧
    @IsCompact F (DualPairTopologyValue 𝕜 F E B.flip) K}

def familyValue (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) : SeminormFamily 𝕜 E (DiskValue B) :=
  fun K => ⨆ f : K.val, (normSeminorm 𝕜 𝕜).comp (B f.val)

@[instance_reducible] def tauValue (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) : TopologicalSpace E :=
  (familyValue B).moduleFilterBasis.topology

def DiskType :=
  ∀ {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (_B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜), Type w

def familyType :=
  ∀ {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜), SeminormFamily 𝕜 E (DiskValue B)

def tauType :=
  ∀ {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (_B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜), TopologicalSpace E

def bounded : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) (K : DiskValue B) (x : E),
    BddAbove (Set.range fun f : K.val => ‖B f.val x‖)

def family_apply : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) (K : DiskValue B) (x : E),
    familyValue B K x = ⨆ f : K.val, ‖B f.val x‖

def generated : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜),
    letI := tauValue B
    WithSeminorms (familyValue B)

end
end JointAnalysis.AN07.Mackey.Spec
