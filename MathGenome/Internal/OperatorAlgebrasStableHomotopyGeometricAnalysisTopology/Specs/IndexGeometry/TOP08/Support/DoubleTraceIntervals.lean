import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DoubleTrace

noncomputable section
namespace IndexGeometry.TOP08.DoubleTraceIntervalsSpec
open DoubleTraceSpec
open scoped Classical

def intervals : Prop :=
  compactification → reversal →
  ∀ d : Data, Generic d →
      ∀ (fin : (drops d).Finite) r a, Represents d r a →
      let S := r.disjSum fin.toFinset
      let w := Sum.elim (fun p => term d (a p) (weight d p)) (fun _ : d.X => term d 1 1)
      ∃ τ : (d.P × d.P ⊕ d.X) → (d.P × d.P ⊕ d.X),
        ∀ p ∈ S, τ p ∈ S ∧ τ (τ p) = p ∧ τ p ≠ p ∧ w (τ p) = -w p

end IndexGeometry.TOP08.DoubleTraceIntervalsSpec
