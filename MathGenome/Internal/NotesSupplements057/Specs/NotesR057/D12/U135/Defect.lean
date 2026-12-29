import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch12.SchwarzChristoffel

namespace Specs.NotesR057.D12.U135

/-- R057-D12-135. The list counts only finite prevertices. The missing
angle at infinity has parameter β, including β = 1 on an open side. -/
def angleDefect : Prop :=
  ∀ (n : ℕ) (a α : Fin n → ℝ) (β : ℝ) (P : Set ℂ) (F G : ℂ → ℂ),
    _root_.D12Complex.SchwarzChristoffel.BoundaryData a α β P F G →
      (∑ j, (1 - α j)) = β + 1 ∧ (∑ j, (1 - α j)) + (1 - β) = 2

end Specs.NotesR057.D12.U135
