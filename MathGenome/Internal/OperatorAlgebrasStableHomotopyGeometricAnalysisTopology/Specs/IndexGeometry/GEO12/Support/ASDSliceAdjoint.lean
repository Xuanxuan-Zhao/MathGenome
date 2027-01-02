import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSlice

noncomputable section
open MeasureTheory Filter P102.U4 P102.Sobolev
open scoped ENNReal NNReal Topology Manifold ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.ASDSlice
open Gauge GaugeSpaces GaugeBundleAtlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

def adjointExistsStatement : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : ASD.Loc M r 1), ASD.AntiSelfDual B g o dim A →
    ∀ (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
    ∀ (P : Presentation B q) (a : Forms P), Background P A a →
    (∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D) →
    (∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef) →
    ∀ (C : Submodule ℝ (Forms P)) (Y : Submodule ℝ (Data P)),
    IsClosed (C : Set (Forms P)) → IsClosed (Y : Set (Data P)) →
    (∀ b, b ∈ C ↔ Connections P.pieces (a + b)) →
    (∀ z, z ∈ Y ↔ Target P g a z) →
    ∃ S : C →L[ℝ] Y, ∀ b : C, Adjoint P g a b.val (S b).val

def adjointUniqueStatement : Prop :=
  ∀ {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (P : Presentation B p) (g : RiemannianMetric M),
    (∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D) →
    (∀ i {x}, x ∈ (P.patch i).D → (metric P g i x).PosDef) →
    ∀ (a b : Forms P) (z w : Data P), Target P g a z → Target P g a w →
      Adjoint P g a b z → Adjoint P g a b w → z = w
end IndexGeometry.GEO12.ASDSlice
