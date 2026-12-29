import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C12DualPair
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-! R057-D16-106. Hausdorffness of the initial topology on X. -/
namespace NotesR057.D16.U106.Spec

open ExpandedFA.P1.C12DualPairSpec
universe u v w

def Necessity : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) (Y : Type w) [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    (B : Y →ₗ[𝕜] X →ₗ[𝕜] 𝕜),
    @T2Space X (DualPairTopologyValue 𝕜 X Y B) → B.SeparatingRight

def HausdorffIff : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) (Y : Type w) [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    (B : Y →ₗ[𝕜] X →ₗ[𝕜] 𝕜),
    @T2Space X (DualPairTopologyValue 𝕜 X Y B) ↔ B.SeparatingRight

end NotesR057.D16.U106.Spec
