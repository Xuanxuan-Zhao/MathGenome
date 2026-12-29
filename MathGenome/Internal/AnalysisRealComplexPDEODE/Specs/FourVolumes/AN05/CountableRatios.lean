import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Frames

open TopologicalSpace Set
universe u
namespace FourVolumes.AN05.Expected

/-- AN-05, polyhedral reduction, lines 4706–4741. The frame has k+1 entries.
The first coordinate is indexed by zero and the other coordinates by i.succ.
The same polynomials work for all levels on the prescribed neighborhood. -/
def countableRatios : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X) {n k : ℕ}, 1 ≤ n → n ≤ k →
    DimensionLE A n → ∀ {P V : Set X} (f : Fin (k+1) → Scalars A.ring ⊤),
    IsFrame A P f → IsOpen V → closure P ⊆ V → SecondCountableTopology V →
    ∀ η : ℝ, 0 < η →
    ∃ (v : X → Fin (k+1) → ℂ) (h : Fin k → Polynomial ℂ),
      (∀ x, HasTupleValue A f x (v x)) ∧
      (∀ i, ∀ x ∈ closure P, ‖(h i).eval (v x 0)‖ < η) ∧
      ∀ w : Fin k → ℂ, Set.Countable
        ((fun x => v x 0) '' {x | x ∈ V ∧ v x 0 ≠ 0 ∧
          ∀ i : Fin k, v x i.succ / v x 0 + (h i).eval (v x 0) = w i})

end FourVolumes.AN05.Expected
