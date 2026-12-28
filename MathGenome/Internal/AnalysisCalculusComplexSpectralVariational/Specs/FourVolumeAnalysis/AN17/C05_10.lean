import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_09
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
namespace FourVolumeAnalysis.AN17
open Splitting
universe u

namespace SaddleExample
variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {Y Z : Submodule ℝ X} (h : Y.IsTopCompl Z)

def J (x : X) : ℝ := ‖PZ Y Z h x‖ ^ 2 - ‖PY Y Z h x‖ ^ 2

def K (x : X) : ℝ :=
  - (‖PY Y Z h x‖ ^ 2) + (1 / 2) * ‖PZ Y Z h x‖ ^ 2 - (1 / 4) * ‖PZ Y Z h x‖ ^ 4
end SaddleExample

open SaddleExample

def Expected.saddleAndSphere : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (Y Z : Submodule ℝ X) [FiniteDimensional ℝ Y] (h : Y.IsTopCompl Z),
    (∀ y : Y, ∀ z : Z, inner ℝ (y : X) (z : X) = 0) →
    1 ≤ Module.finrank ℝ Y →
    (∃ hJ : ContDiff ℝ 1 (J h), PalaisSmaleAt (J h) hJ 0 ∧
      ∀ R : ℝ, 0 < R → minimaxLevel (J h) (boundary Y (D Y R)) (inclusion Y (D Y R)) = 0) ∧
    (¬ FiniteDimensional ℝ Z →
      ∃ hK : ContDiff ℝ 1 (K h), (¬ PalaisSmaleAt (K h) hK (1 / 4)) ∧
        (∀ z : Z, ‖z‖ = 1 → K h z = 1 / 4 ∧ IsCriticalPoint (K h) hK z) ∧
        ∀ e : Z, ‖e‖ = 1 →
          minimaxLevel (K h) (boundary (plane Y e) (Q Y e 2))
            (inclusion (plane Y e) (Q Y e 2)) = 1 / 4)
end FourVolumeAnalysis.AN17
