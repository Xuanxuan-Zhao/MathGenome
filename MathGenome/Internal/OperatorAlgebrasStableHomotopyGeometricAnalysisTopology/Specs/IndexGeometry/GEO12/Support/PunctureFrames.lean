import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureCutoff

open Metric Filter
open scoped Topology
namespace IndexGeometry.GEO12.YM.Puncture
open Gauge CurvatureRegularityD0202

def Data.smallFrames {n : ℕ} {G : StructureGroup n} {p : Patch} (d : Data p G) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a ≤ p.R ∧ ∀ R : ℝ, 0 < R → R < a →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∃ A : Form p.M n 1,
      let W := p.e '' (ball 0 R \ {0})
      SmoothOnForm W A ∧ (∀ x ∈ W, ∀ v, part A x v ∈ G.lie) ∧
      d.exterior A R 0 ∧
      ∀ z : V, r/2 ≤ ‖z‖ → ‖z‖ ≤ r → ∀ k : Fin 4, ∀ i j : Fin n,
        r * ‖part A (p.e z) (p.push z (unitVec k)) i j‖ ≤ δ
end IndexGeometry.GEO12.YM.Puncture

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.YM
open _root_.IndexGeometry.GEO12.YM.CurvatureRegularityD0202

def punctureFrames : Prop :=
  ∀ {n : ℕ} {G : StructureGroup n} {p : Patch} (d : Puncture.Data p G),
    d.decay → d.smallFrames
end Specs.IndexGeometry.GEO12
