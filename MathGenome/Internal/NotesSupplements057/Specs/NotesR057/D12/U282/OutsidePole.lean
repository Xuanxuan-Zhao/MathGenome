import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch07.Singularities

open D12Complex Metric

namespace Specs.NotesR057.D12.U282

/-- R057-D12-282. A simple pole beyond the rim obstructs the old global hypothesis. -/
def outsidePole_type : Prop :=
  let r : ℝ := 1
  let Ω := ball (0 : ℂ) (3 / 2)
  let A : Finset ℂ := ∅
  let f : ℂ → ℂ := fun z => 1 / (z - 2)
  0 < r ∧ IsOpen Ω ∧ closedBall (0 : ℂ) r ⊆ Ω ∧
    (∀ a ∈ A, ‖a‖ < r) ∧ HolomorphicOn (Ω \ (A : Set ℂ)) f ∧
    (2 : ℂ) ∉ closedBall (0 : ℂ) r ∧ PoleOfOrderAt f 2 1 ∧
    ∀ B : Finset ℂ, (∀ b ∈ B, ‖b‖ < r) →
      ¬ HolomorphicOn (Set.univ \ (B : Set ℂ)) f

end Specs.NotesR057.D12.U282
