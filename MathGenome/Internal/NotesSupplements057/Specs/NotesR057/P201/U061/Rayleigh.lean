import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Objects

/-! R057-P2-01-061. Complex Dirichlet min–max notation. -/
noncomputable section
namespace Specs.NotesR057.P201.U061
open _root_.P201 P201Specs.Dirichlet Specs.NotesR057.P201.U059

abbrev QType := {n : ℕ} → (Ω : Domain n) → MatrixField n → Vℂ Ω → ℝ

/-- R057-P2-01-061. The denominator uses the image in L². -/
def Q : QType := fun Ω A u => (B Ω A u u).re / ‖Jℂ Ω u‖ ^ 2

abbrev MaximumCType := {n : ℕ} → (Ω : Domain n) → MatrixField n →
  Submodule ℂ (Vℂ Ω) → ℝ → Prop

/-- R057-P2-01-061. Attainment and the upper bound both exclude zero. -/
def MaximumC : MaximumCType := fun Ω A W r =>
  (∃ u ∈ W, u ≠ 0 ∧ Q Ω A u = r) ∧
  ∀ z ∈ W, z ≠ 0 → Q Ω A z ≤ r

abbrev WₖType := {n : ℕ} → (Ω : Domain n) → (ℕ → Vℂ Ω) → ℕ → Submodule ℂ (Vℂ Ω)

/-- R057-P2-01-061. Manuscript index j = k + 1, including j = 1. -/
def Wₖ : WₖType := fun _Ω v k =>
  Submodule.span ℂ (Set.range (fun i : Fin (k + 1) => v i.val))

end Specs.NotesR057.P201.U061
