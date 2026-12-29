import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Grid
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.RCLike.Basic

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace JointExpansions.AN13.Grid.Flat

variable {d : ℕ}

/-- The vertical axis may be any coordinate, including the last. -/
def cut (i : Fin d) (q : Cube d) : Prop :=
  (1/3 : ℝ) ∈ Set.Ico ((q.index i).val / (2 : ℝ)^q.level)
    (((q.index i).val + 1 : ℝ) / (2 : ℝ)^q.level)

def layer (i : Fin d) (J : ℕ) :=
  ⋃ q ∈ {q ∈ (fullGrid d J : Set (Cube d)) | cut i q}, box q

def sidesType : Prop := ∀ {d : ℕ} (i : Fin d) (q : Cube d), cut i q →
  volume (box q) / 3 ≤ volume {x ∈ box q | x i < 1/3} ∧
  volume (box q) / 3 ≤ volume {x ∈ box q | 1/3 < x i}

def layerType : Prop := ∀ {d : ℕ} (i : Fin d) (J : ℕ),
  volume (layer i J) = ENNReal.ofReal (1 / (2 : ℝ)^J)

def lowerType : Prop := ∀ {d : ℕ} (i : Fin d) (J : ℕ) (p : ℝ), 1 ≤ p →
  ∀ {K : Type} [RCLike K] (g : Point d → K),
  (∀ q ∈ fullGrid d J, ∃ c, ∀ᵐ x ∂volume.restrict (box q), g x = c) →
  ENNReal.ofReal ((1/2 : ℝ) * (3 : ℝ)^(-1/p) * (2 : ℝ)^(-(J : ℝ)/p)) ≤
    eLpNorm (fun x => (if 1/3 < x i then (1 : K) else 0) - g x)
      (ENNReal.ofReal p) (domainMeasure d)

end JointExpansions.AN13.Grid.Flat
