import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Triple
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.MatrixTime

noncomputable section
namespace FourVolumes.EQ01.GalerkinPath
open Forms.Spec Triple.Spec MeasureTheory Set

variable {𝕜 V H : Type} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {m : ℕ}

/-- The solution and initial projection are written in V. The derivative is
taken in V, and the pivot pairing tests it on the entire finite span. -/
def Solution (i : HilbertTriple 𝕜 V H) (e : Fin m → V) (T : {t : ℝ // 0 < t})
    (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (f : ℝ → Antidual 𝕜 V) (g : H) (u : ℝ → V) : Prop :=
  u 0 = ∑ j, inner 𝕜 (i.val (e j)) g • e j ∧
  AbsolutelyContinuousOnInterval u 0 T.val ∧
  (∀ t ∈ Icc 0 T.val, u t ∈ Submodule.span 𝕜 (range e)) ∧
  ∀ᵐ t ∂Time.timeMeasure T, ∃ w, HasDerivAt u w t ∧
    ∀ z ∈ Submodule.span 𝕜 (range e), inner 𝕜 (i.val z) (i.val w) + a t (u t) z = f t z

/-- Coercivity is unnecessary for the finite ODE. -/
def Spec : Prop :=
  ∀ {𝕜 V H : Type} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {m : ℕ}
    (i : HilbertTriple 𝕜 V H) (e : Fin m → V), Orthonormal 𝕜 (fun j => i.val (e j)) →
    ∀ (T : {t : ℝ // 0 < t}) (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (M : ℝ),
    MeasurableFamily T a M → ∀ (f : ℝ → Antidual 𝕜 V),
    MemLp f 2 (Time.timeMeasure T) → ∀ g : H,
    ∃ u, Solution i e T a f g u ∧
      (∀ᵐ t ∂Time.timeMeasure T, deriv u t ∈ Submodule.span 𝕜 (range e)) ∧
      ∀ v, Solution i e T a f g v → EqOn v u (Icc 0 T.val)

end FourVolumes.EQ01.GalerkinPath
