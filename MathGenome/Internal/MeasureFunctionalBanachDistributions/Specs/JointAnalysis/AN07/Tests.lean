import MathGenome.Internal.FourierSobolev.Specs.P102.U4.CompactSupportExtension

/-! Shared Euclidean test and distribution spaces for AN07 and AN11.
Stages use ambient functions. The inclusion into a particular domain requires
containment of the compact. Smooth functions only require smoothness inside Ω. -/
noncomputable section
open TopologicalSpace P102.U4
namespace JointAnalysis.AN07.Expected

def SpaceType :=
  ℕ → Type

def SpaceValue : SpaceType := @P102.U4.Space

def TestSpaceType :=
  {d : ℕ} → (𝕜 : Type) → [RCLike 𝕜] → (Ω : Opens (Space d)) → Type

def TestSpaceValue : TestSpaceType := @P102.U4.TestSpace

def FixedSupportType :=
  (d : ℕ) → (𝕜 : Type) → [RCLike 𝕜] → (K : Compacts (Space d)) → Type

def FixedSupportValue : FixedSupportType := @P102.U4.FixedSupport

def stageInclusionType :=
  {d : ℕ} → (𝕜 : Type) → [RCLike 𝕜] → {Ω : Opens (Space d)} →
    {K : Compacts (Space d)} → (K : Set (Space d)) ⊆ Ω →
    FixedSupport d 𝕜 K →L[𝕜] TestSpace 𝕜 Ω

def stageInclusionValue : stageInclusionType := @P102.U4.stageInclusion

def zeroExtensionType :=
  {d : ℕ} → (𝕜 : Type) → [RCLike 𝕜] → {V Ω : Opens (Space d)} →
    V ≤ Ω → TestSpace 𝕜 V →L[𝕜] TestSpace 𝕜 Ω

def zeroExtensionValue : zeroExtensionType := @P102.U4.zeroExtension

def MultiIndexType :=
  ℕ → Type

def MultiIndexValue : MultiIndexType := @P102.U4.MultiIndex

def multiPartialType :=
  {d : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → 
    (Space d → 𝕜) → MultiIndex d → Space d → 𝕜

def multiPartialValue : multiPartialType := @P102.U4.multiPartial

def coordinateSupSeminormType :=
  {d : ℕ} → (𝕜 : Type) → [RCLike 𝕜] → (K : Compacts (Space d)) → 
    ℕ → Seminorm 𝕜 (FixedSupport d 𝕜 K)

def coordinateSupSeminormValue : coordinateSupSeminormType := @P102.U4.coordinateSupSeminorm

def SmoothFunctionsType :=
  {d : ℕ} → (𝕜 : Type) → [RCLike 𝕜] → (Ω : Opens (Space d)) → Submodule 𝕜 (Space d → 𝕜)

def SmoothFunctionsValue : SmoothFunctionsType := @P102.U4.SmoothFunctions

def smoothSeminormFamilyType :=
  {d : ℕ} → (𝕜 : Type) → [RCLike 𝕜] → (Ω : Opens (Space d)) → 
    SmoothSeminormIndex Ω → Seminorm 𝕜 (SmoothFunctions 𝕜 Ω)

def smoothSeminormFamilyValue : smoothSeminormFamilyType := @P102.U4.smoothSeminormFamily

def smoothFunctionsTopologyType :=
  {d : ℕ} → (𝕜 : Type) → [RCLike 𝕜] → (Ω : Opens (Space d)) → 
    TopologicalSpace (SmoothFunctions 𝕜 Ω)

def smoothFunctionsTopologyValue : smoothFunctionsTopologyType := @P102.U4.smoothFunctionsTopology

def DistributionSpaceType :=
  {d : ℕ} → (𝕜 : Type) → [RCLike 𝕜] → (Ω : Opens (Space d)) → Type

def DistributionSpaceValue : DistributionSpaceType := @P102.U4.DistributionSpace

def relativeSupportType :=
  {d : ℕ} → {𝕜 : Type} → [RCLike 𝕜] → {Ω : Opens (Space d)} →
    DistributionSpace 𝕜 Ω → Set (Space d)

def relativeSupportValue : relativeSupportType := @P102.U4.relativeSupport

end JointAnalysis.AN07.Expected
