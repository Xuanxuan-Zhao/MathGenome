import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestSphere

noncomputable section
namespace IndexGeometry.TOP08.TestSphere
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology
universe u

def longitudeCoreType : Prop :=
  ∀ {d r : ℕ} {C : Region.{u} d} {H : Height C} (W : Window H 1 (r+1)),
    6 ≤ d+1 → ConnectedEnds C → IncomingIso C →
    ∀ F ∈ W.faces,
    let O := {x : C.A.X | ∃ y, W.lower (C.lo x) y}
    PathConnectedSpace O →
    (∀ x : O, ∃ u : C(O,C.W.X), (∀ z, W.lower (C.lo z.val) (u z)) ∧
      (∀ z, ∀ G ∈ W.faces, u z ∉ range G) ∧
      ∀ p : Path (u x) (u x), ∃ q : Path x x,
        (p.trans (q.map u.continuous)).Homotopic (Path.refl (u x))) →
    ∃ S : Sheet C 2 (r+1), Cross F S ∧
      (∀ G ∈ W.faces, G ≠ F → Disjoint (range (axis G)) (range (axis S))) ∧
      (∀ G ∈ W.nextFeet, Disjoint (range (axis G)) (range (axis S))) ∧
      ∃ e : IsEmbedding (axis S), range (axis S) ⊆ level H.h W.b ∧
        (∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) (axis S) z) ∧
        ∀ x, ∀ p : Path x x, (p.map e.continuous).Homotopic (Path.refl (axis S x))

end IndexGeometry.TOP08.TestSphere
