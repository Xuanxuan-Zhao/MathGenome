import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

noncomputable section
open Set P102.U4
namespace FourVolumes.EQ01.ZeroExtendedDirichlet.Spec
open Spatial.Spec

def identification : Prop :=
  ∀ {n : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Domain n),
    ∃ E : H10 𝕜 Ω →ₗᵢ[𝕜] H 𝕜 (⊤ : Domain n) 1,
      (∀ u α, (E u).val α = lpZeroExtension Ω 2 (u.val.val α)) ∧
      Set.range E = closure {v | ∃ φ : Test 𝕜 Ω,
        P201.hUnderlying (⊤ : Domain n) 1 v = lpZeroExtension Ω 2 (testToDomainLp Ω 2 φ)} ∧
      closure (Set.range (fun u => P201.hUnderlying (⊤ : Domain n) 1 (E u))) =
        Set.range (lpZeroExtensionLI (𝕜 := 𝕜) Ω 2)

def projection : Prop :=
  ∀ {n : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Domain n),
    let K := LinearMap.range (lpZeroExtensionLI (𝕜 := 𝕜) Ω 2).toLinearMap
    ∃ _inst : CompleteSpace K, ∀ f : Lp 𝕜 (⊤ : Domain n) 2,
      ⇑(K.starProjection f) =ᵐ[MeasureTheory.volume] (Ω : Set (Spatial.Spec.Space n)).indicator f

end FourVolumes.EQ01.ZeroExtendedDirichlet.Spec
