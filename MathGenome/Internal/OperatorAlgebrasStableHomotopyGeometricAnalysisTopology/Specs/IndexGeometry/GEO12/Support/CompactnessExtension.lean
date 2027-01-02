import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactnessEnergy

noncomputable section
open Set MeasureTheory
namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 Geometry Gauge Concentration

def extendExteriorType : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (dim : M.dim = 4) {g : RiemannianMetric M}
    {r : ℕ} {G : StructureGroup r} {S : ℕ → Solution g G} {I : Type}
    {C : I → LocalChart M} {q : ∀ i, GaugeSequence S (C i)} {H : AtlasLimit q}
    (E : Exterior H) (F : Finset M) (cover : (⋃ i, (C i).e.target) = (F : Set M)ᶜ),
    (∀ (c : LocalChart M) (R : ℝ) (pos : 0 < R)
      (src : c.e.source = Metric.ball 0 R) (inside : Disjoint c.e.target (M.model.boundary M)),
      c.e 0 ∈ F → ∀ (isolated : ∀ x ∈ c.e.target, x ∈ F → x = c.e 0),
      IntegrableOn (restrictExterior E F cover dim c R pos src inside isolated).energy
        (Metric.ball 0 R \ {0})) →
    ∃ L : Solution g G, Nonempty (Realizes H F L) ∧
      ∀ o : Orientation M, (∀ n, (S n).asd dim o) → L.asd dim o
end Specs.IndexGeometry.GEO12
