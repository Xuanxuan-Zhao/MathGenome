import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.RCLike.Basic

open MeasureTheory Set
open scoped ENNReal

namespace FourVolumes.EQ01

/-- Matrices act as linear endomorphisms of the coordinate space. -/
def MatrixSolution {𝕜 : Type} [RCLike 𝕜] {m : ℕ} (T : ℝ)
    (A : ℝ → (Fin m → 𝕜) →L[𝕜] (Fin m → 𝕜)) (F : ℝ → Fin m → 𝕜)
    (v : Fin m → 𝕜) (d : ℝ → Fin m → 𝕜) : Prop :=
  d 0 = v ∧ AbsolutelyContinuousOnInterval d 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt d (F t - A t (d t)) t

def matrixTimeSpec : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {m : ℕ} {T : ℝ}, 0 ≤ T →
    ∀ (A : ℝ → (Fin m → 𝕜) →L[𝕜] (Fin m → 𝕜)) (F : ℝ → Fin m → 𝕜)
      (v : Fin m → 𝕜), MemLp A ∞ (volume.restrict (Icc 0 T)) →
      MemLp F 2 (volume.restrict (Icc 0 T)) →
      ∃ d, MatrixSolution T A F v d ∧
        ∀ e, MatrixSolution T A F v e → EqOn e d (Icc 0 T)

end FourVolumes.EQ01
