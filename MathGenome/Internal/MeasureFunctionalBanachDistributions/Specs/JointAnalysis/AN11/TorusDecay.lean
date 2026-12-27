import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TorusProduct

open ExpandedFA.PartIV.Periodic JointAnalysis.AN07.TorusProductSpec

namespace JointAnalysis.AN11.TorusDecaySpec

def decay : Prop := ∀ a b N : ℕ, ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
    ∀ h : Smooth ℂ (a+b),
    let w := fun p : Lattice a × Lattice b => 1 + frequencyNorm p.1 + frequencyNorm p.2
    let c := fun p => testFourierCoeff h ((blocks a b ℤ).symm p)
    Summable (fun p => w p ^ N * ‖c p‖) ∧
    (∑' p, w p ^ N * ‖c p‖) ≤ C * smoothPartialSeminorm ℂ (a+b) m h ∧
    ∀ p, ‖c p‖ ≤ C * smoothPartialSeminorm ℂ (a+b) m h / w p ^ N

def characterBound : Prop := ∀ d r : ℕ, ∀ k : Lattice d,
  smoothPartialSeminorm ℂ d r (character k) ≤
    (1 + 2 * Real.pi) ^ r * (1 + frequencyNorm k) ^ r

end JointAnalysis.AN11.TorusDecaySpec
