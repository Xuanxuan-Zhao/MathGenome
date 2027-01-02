import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestSphere

noncomputable section
namespace IndexGeometry.TOP08.TestSpanningChart
open JointTopology HandleData MorseData SideMorse TestSphere Topology
universe u

/-- A parametrized spanning disk with product normal coordinates in the upper cut. -/
def spanningChartType : Prop :=
  ∀ {d r : ℕ} {C : Region.{u} d} {H : Height C} (W : Window H 1 (r+1)),
    6 ≤ d+1 → ConnectedEnds C → IncomingIso C →
    ∀ F ∈ W.faces, ∀ u : C(HandleData.Sphere 2, level H.h W.c),
    IsEmbedding (Subtype.val ∘ u) →
    (∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) (Subtype.val ∘ u) z) →
    (∀ x (p : Path x x), (p.map u.continuous).Homotopic (Path.refl (u x))) →
    ∃ φ : V 2 × V r → level H.h W.c, openProduct (ambient id) (plotsOn C _) φ ∧
      ∀ s : HandleData.Sphere 2, φ (s.val,0) = u s

end IndexGeometry.TOP08.TestSpanningChart
