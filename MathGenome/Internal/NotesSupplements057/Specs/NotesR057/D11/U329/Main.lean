import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U329.Edges

/-! R057-D11-329. Failure of finite additivity on compact sets. -/
open Set D11.Ch03 D11.Ch22.ContentNotMeasure

namespace Specs.NotesR057.D11.U329

def edge_counterexample_statement : Prop :=
  IsCompact (edgeValue 0) ∧ IsCompact (edgeValue 1) ∧
  Disjoint (edgeValue 0) (edgeValue 1) ∧
  unrestrictedContent 1 (edgeValue 0) = 1 ∧
  unrestrictedContent 1 (edgeValue 1) = 1 ∧
  unrestrictedContent 1 (edgeValue 0 ∪ edgeValue 1) ≤ ENNReal.ofReal (Real.sqrt 2) ∧
  ENNReal.ofReal (Real.sqrt 2) < 2 ∧
  2 = unrestrictedContent 1 (edgeValue 0) + unrestrictedContent 1 (edgeValue 1) ∧
  unrestrictedContent 1 (edgeValue 0 ∪ edgeValue 1) <
    unrestrictedContent 1 (edgeValue 0) + unrestrictedContent 1 (edgeValue 1)

def not_additive_statement : Prop :=
  ¬ ∀ A B : Set (Point 2), IsCompact A → IsCompact B → Disjoint A B →
    unrestrictedContent 1 (A ∪ B) = unrestrictedContent 1 A + unrestrictedContent 1 B

end Specs.NotesR057.D11.U329
