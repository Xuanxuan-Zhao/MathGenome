import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C04_04
import Mathlib.Analysis.InnerProductSpace.l2Space

open ExpandedFA.Unbounded

namespace FourVolumeAnalysis.AN09.WeightedSum

/-- Coordinate n represents the positive index n + 1. -/
noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

def exampleStatement : Prop :=
  ∃ A : Operator ℂ H ℂ,
    (∀ x : H, x ∈ A.domain ↔ (Function.support x).Finite) ∧
    (∀ x : A.domain, A x = ∑' n : ℕ, (n + 1 : ℂ) * (x : H) n) ∧
    Dense (A.domain : Set H) ∧
    (¬ ∃ B : Operator ℂ H ℂ, A ≤ B ∧ B.IsClosed) ∧
    A.adjoint.domain = ⊥

end FourVolumeAnalysis.AN09.WeightedSum
