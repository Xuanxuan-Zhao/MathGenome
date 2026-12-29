import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TransmissionData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SignInverse

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped ContDiff
namespace JointExpansions.AN19.D01_02
open Flat Transmission AN16

def multiplier (ξ : E 1) : ℂ :=
  -I * ↑(ξ 0 / Real.sqrt (1 + (ξ 0)^2))

def symbol : Sym 1 := fun z => multiplier z.2

namespace Expected

def classical : Prop := ClosedClassical (n := 0) 0 symbol

def principal : Prop := ∀ χ b, ClosedExpansion (n := 0) 0 symbol χ b →
  ∀ x ∈ Xclosed 0, ∀ ξ, ξ ≠ 0 → b 0 (x, ξ) = -I * signSymbol ξ

def failure : Prop := ¬ Transmitting (n := 0) 0 symbol

def logarithmic : Prop := ∀ u : E 1 → ℂ, compactSmoothUpTo (n := 0) u →
  (∀ᶠ x in 𝓝[Xclosed 0] (0 : E 1), u x = 1) →
  ∃ v : ↥(X 0) → ℂ, TruncatedAction (n := 0) symbol u v ∧
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ x : ↥(X 0), x.val 0 < δ →
      ‖v x - ↑(Real.log (x.val 0) / Real.pi)‖ ≤ C

end Expected
end JointExpansions.AN19.D01_02
