import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RecursiveProduct

noncomputable section
open TopologicalSpace MeasureTheory
namespace FourVolumes.AN05

def compactSup {n : ℕ} (K : Set (Cn n)) (u : Cn n → ℝ) : ℝ :=
  sSup ((fun z => |u z|) '' K)

namespace Expected

def recursiveMass : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} (p q : ℕ), p + q ≤ n →
    ∀ L K : Set (Cn n), MeasurableSet L → IsCompact K → K ⊆ Ω →
    closure L ⊆ interior K →
    ∃ C : ℝ, 0 < C ∧ (q = 0 → C = 1) ∧
      ∀ {T S : Current Ω}, PositiveCurrent p T → ClosedCurrent T →
      ∀ us : List (Cn n → ℝ), us.length = q → (∀ u ∈ us, BoundedPSH Ω u) →
      RecursiveProduct T us S →
      ∀ τ σ, IsTraceMeasure p T τ → IsTraceMeasure (p+q) S σ →
      σ.real L ≤ C * (us.map (compactSup K)).prod * τ.real K

def products : Prop :=
  recursiveExists ∧ recursiveSmooth ∧ recursiveLocal ∧ recursiveCommute ∧
  (∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → ∃ τ, IsTraceMeasure p T τ) ∧ recursiveMass

end Expected
end FourVolumes.AN05
