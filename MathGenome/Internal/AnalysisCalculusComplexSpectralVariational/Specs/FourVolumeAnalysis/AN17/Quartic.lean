import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PrimitiveSpace
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open MeasureTheory Filter
open scoped unitInterval

namespace FourVolumeAnalysis.AN17.Quartic
open PrimitiveSpace

def J (u : X) : ℝ := ‖u‖ ^ 2 / 2 - (∫ t, primitive u t ^ 4) / 4

namespace Specs

def regularity : Prop := ContDiff ℝ 1 J

def derivative : Prop :=
  ∀ u h : X, fderiv ℝ J u h =
    (∫ t, u.val t * h.val t) - ∫ t, primitive u t ^ 3 * primitive h t

def geometry : Prop :=
  J 0 = 0 ∧ (∀ u : X, ‖u‖ = 1 → 1 / 4 ≤ J u) ∧
  ∃ u : X, u ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ 1 < ‖t • u‖ ∧ J (t • u) < 1 / 4

end Specs
end FourVolumeAnalysis.AN17.Quartic
