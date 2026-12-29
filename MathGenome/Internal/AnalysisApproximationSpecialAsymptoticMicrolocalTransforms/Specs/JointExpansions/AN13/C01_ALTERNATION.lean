import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_HAAR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.IntervalPoly

namespace JointExpansions.AN13.Expected
open Set

def intervalAlternation : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ (V : Submodule ℝ C(Icc a b, ℝ)) {d : ℕ},
    1 ≤ d → Module.finrank ℝ V = d → IsHaar V d →
    ∀ (f v : C(Icc a b, ℝ)), v ∈ V → 0 < ‖f - v‖ →
      (Specs.JointExpansions.AN13.IsBest f V v ↔ HasIntervalAlternant (f - v) (d + 1))

def intervalPoly_haar : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ n : ℕ, IsHaar (intervalPoly ℝ a b n) (n + 1)

def intervalPoly_alternation : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ (n : ℕ) (f v : C(Icc a b, ℝ)),
    v ∈ intervalPoly ℝ a b n → 0 < ‖f - v‖ →
      (Specs.JointExpansions.AN13.IsBest f (intervalPoly ℝ a b n) v ↔
        HasIntervalAlternant (f - v) (n + 2))

end JointExpansions.AN13.Expected
