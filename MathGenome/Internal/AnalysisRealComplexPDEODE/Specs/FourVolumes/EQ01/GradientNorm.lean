import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import MathGenome.Internal.FourierSobolev.P102.U4.SlabPoincare

noncomputable section
namespace FourVolumes.EQ01.GradientNorm.Spec
open FourVolumes.EQ01.Spatial.Spec

/-- The gradient model uses the inherited vector L² inner product.
The source pairing, linear in u, is Lean's inner product with u second. -/
def gradMap {n : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Domain n) :
    H10 𝕜 Ω →L[𝕜] MeasureTheory.Lp (EuclideanSpace 𝕜 (Fin n)) 2 (domainMeasure Ω) :=
  (P102.U4.SlabPoincareProof.sobolevGradientCLM (𝕜 := 𝕜) (Ω := Ω) (p := 2)).comp
    ((P201.hToW 𝕜 Ω 1).toContinuousLinearMap.comp (P201Specs.hZeroSubmodule 𝕜 Ω).subtypeL)

abbrev GradientSpace {n : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Domain n) :=
  ↥(gradMap 𝕜 Ω).range

def Poincare : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (𝕜 : Type) [RCLike 𝕜] (Ω : Domain n),
    Bornology.IsBounded (Ω : Set (Space n)) →
    ∃ C : ℝ, 0 < C ∧ ∀ u : H10 𝕜 Ω,
      ‖P201.hZeroUnderlying Ω u‖ ≤ C * ‖P201.hGradient u.val‖ ∧
      ‖u‖ ≤ C * ‖P201.hGradient u.val‖

def GradientEquivalence : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (𝕜 : Type) [RCLike 𝕜] (Ω : Domain n),
    Bornology.IsBounded (Ω : Set (Space n)) →
    CompleteSpace (GradientSpace 𝕜 Ω) ∧
    ∃ E : H10 𝕜 Ω ≃L[𝕜] GradientSpace 𝕜 Ω,
      (∀ u, (E u).val = P201.hGradient u.val) ∧
      (∀ u, ‖E u‖ = ‖P201.hGradient u.val‖) ∧
      ∀ u v, inner 𝕜 (E v) (E u) = inner 𝕜 (P201.hGradient v.val) (P201.hGradient u.val)

end FourVolumes.EQ01.GradientNorm.Spec
