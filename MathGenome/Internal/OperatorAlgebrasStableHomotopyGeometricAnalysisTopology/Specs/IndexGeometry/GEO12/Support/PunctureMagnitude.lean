import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureCutoff

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.YM
open _root_.IndexGeometry.GEO12.YM.CurvatureRegularityD0202

def punctureMagnitudeEq : Prop :=
  ∀ {n : ℕ} {G : StructureGroup n} {p : Patch} (d : Puncture.Data p G)
    (i : d.I) (x : p.M), x ∈ d.U i → d.magnitude x = size p.g (d.F i) G x

def punctureMagnitudeTransform : Prop :=
  ∀ {n : ℕ} {G : StructureGroup n} {p : Patch} (d : Puncture.Data p G)
    (i : d.I) {W : Set p.M} {B : Form p.M n 1} {H : Form p.M n 2} {u : p.M → Mat n},
    IsOpen W → W ⊆ d.U i → SmoothOnForm W B → Curvature W B H →
    SmoothMatrix W u → (∀ y ∈ W, u y ∈ G.carrier) →
    (∀ y ∈ W, ∀ v, part B y v = transform (d.A i) u y v) →
    ∀ x ∈ W, size p.g H G x = d.magnitude x

end Specs.IndexGeometry.GEO12
