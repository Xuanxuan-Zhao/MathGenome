import MathGenome.Internal.RealAnalysis.D11.Ch22.ContentNotMeasure

/-! R057-D11-329. Horizontal edges in the Euclidean plane. -/
open Set D11.Ch03 D11.Ch22.ContentNotMeasure

namespace Specs.NotesR057.D11.U329

def edgeType := ℝ → Set (Point 2)

def edgeValue : edgeType :=
  fun b => (fun x : ℝ => (WithLp.toLp 2 ![x, b] : Point 2)) '' Icc 0 1

def edge_subset_square_statement : Prop :=
  ∀ b ∈ Icc (0 : ℝ) 1, edgeValue b ⊆ closedBox (0 : Fin 2 → ℝ) 1

def compact_edge_statement : Prop :=
  ∀ b : ℝ, IsCompact (edgeValue b)

def disjoint_edges_statement : Prop :=
  Disjoint (edgeValue 0) (edgeValue 1)

def content_edge_statement : Prop :=
  ∀ b : ℝ, unrestrictedContent 1 (edgeValue b) = 1

end Specs.NotesR057.D11.U329
