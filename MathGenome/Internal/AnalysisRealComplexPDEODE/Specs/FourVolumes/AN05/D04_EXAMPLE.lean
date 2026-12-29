import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Capacity

open MeasureTheory TopologicalSpace
namespace FourVolumes.AN05.Expected

def radialNormalization : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (Ω : Opens (Cn n)) (a b : ℝ), 0 ≤ a →
    let u := fun z : Cn n => a * euclideanLength z ^ 2 + b
    (∀ z, formAt (hessianForm u) z = (a : ℂ) • beta n) ∧
    IsMongeAmpere Ω u
      (ENNReal.ofReal (2 ^ n * (n.factorial : ℝ) * a ^ n) •
        (lebesgueVolume n).restrict (Ω : Set _))

def betaVolume : Prop :=
  ∀ n : ℕ, topEvaluation (wedgePower (beta n) n) = (2 : ℂ) ^ n * n.factorial

end FourVolumes.AN05.Expected
