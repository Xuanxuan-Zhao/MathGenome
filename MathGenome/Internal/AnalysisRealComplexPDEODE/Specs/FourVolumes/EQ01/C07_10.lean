import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms

namespace FourVolumes.EQ01.C07_10.Spec
open FourVolumes.EQ01.Forms.Spec

/-- E is indexed by the test, so only the trial slot carries continuity. -/
def lionsType : Prop :=
  ∀ {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (i : W →ₗ[𝕜] V) (_ : Function.Injective i) (c α : ℝ) (_ : 0 < c) (_ : 0 < α)
    (_ : ∀ w, ‖i w‖ ≤ c * ‖w‖)
    (E : W →ₗ⋆[𝕜] (V →L[𝕜] 𝕜)) (_ : ∀ w, α * ‖w‖ ^ 2 ≤ ‖E w (i w)‖)
    (ℓ : Antidual 𝕜 W),
    (∃ u : V, (∀ w, E w u = ℓ w) ∧ ‖u‖ ≤ c / α * ‖ℓ‖) ∧
    ((∃! u : V, ∀ w, E w u = ℓ w) ↔ Function.Injective (fun u : V => fun w => E w u))

end FourVolumes.EQ01.C07_10.Spec
