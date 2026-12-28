import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HalfGrowth

noncomputable section
namespace FourVolumeAnalysis.AN04.HalfZeros
open HalfGrowth

def a (k : ℕ) : ℂ := ((Real.pi ^ 2 * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ)

namespace Specs

def zeros : Prop := Set.BijOn a Set.univ {z | F z = 0}

def nonzero : Prop := ∀ k, a k ≠ 0

def simple : Prop := ∀ z : ℂ, F z = 0 → deriv F z ≠ 0

def threshold : Prop := ∀ s : ℝ, 0 < s →
  (Summable (fun k : ℕ => ‖a k‖ ^ (-s)) ↔ 1 / 2 < s)

def exponent : Prop :=
  sInf {s : ℝ | 0 < s ∧ Summable (fun k : ℕ => ‖a k‖ ^ (-s))} = 1 / 2

end Specs
end FourVolumeAnalysis.AN04.HalfZeros
