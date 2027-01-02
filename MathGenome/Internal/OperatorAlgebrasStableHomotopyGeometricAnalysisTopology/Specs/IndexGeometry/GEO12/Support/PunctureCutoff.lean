import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD02_02

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
namespace IndexGeometry.GEO12.YM.Puncture
open Gauge CurvatureRegularityD0202

variable {n : ℕ} {G : StructureGroup n} {p : Patch}

/-- An atlas on the deleted ball. No trivialization at the puncture or on
any prescribed annulus is part of the data. -/
structure Data (p : Patch) (G : StructureGroup n) where
  I : Type
  U : I → Set p.M
  opened : ∀ i, IsOpen (U i)
  cover : (⋃ i, U i) = p.e '' (ball 0 p.R \ {0})
  t : I → I → p.M → Mat n
  smooth : ∀ i j, SmoothMatrix (U i ∩ U j) (t i j)
  group : ∀ i j x, x ∈ U i ∩ U j → t i j x ∈ G.carrier
  diagonal : ∀ i x, x ∈ U i → t i i x = 1
  cocycle : ∀ i j k x, x ∈ U i ∩ U j ∩ U k → t i j x * t j k x = t i k x
  A : I → Form p.M n 1
  potential : ∀ i, SmoothOnForm (U i) (A i)
  lie : ∀ i x, x ∈ U i → ∀ v, part (A i) x v ∈ G.lie
  change : ∀ i j x, x ∈ U i ∩ U j → ∀ v,
    part (A j) x v = transform (A i) (t i j) x v
  ym : ∀ i, YangMillsOn (U i) p.g (A i)
  F : I → Form p.M n 2
  curv : ∀ i, Curvature (U i) (A i) (F i)

namespace Data
variable (d : Data p G)

open Classical in
def magnitude (x : p.M) : ℝ :=
  if h : ∃ i, x ∈ d.U i then size p.g (d.F h.choose) G x else 0

def energy (z : V) := p.density z * d.magnitude (p.e z) ^ 2

def decay : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ z : V, r/2 ≤ ‖z‖ → ‖z‖ ≤ 2*r → r^2 * d.magnitude (p.e z) < η

/-- Coordinates of a single frame in the original local frames. -/
def exterior (B : Form p.M n 1) (R r : ℝ) : Prop :=
  let W := p.e '' {z : V | r < ‖z‖ ∧ ‖z‖ < R}
  ∃ u : d.I → p.M → Mat n,
    (∀ i, SmoothMatrix (d.U i ∩ W) (u i)) ∧
    (∀ i x, x ∈ d.U i ∩ W → u i x ∈ G.carrier ∧
      ∀ v, part B x v = transform (d.A i) (u i) x v) ∧
    (∀ i j x, x ∈ d.U i ∩ d.U j ∩ W → d.t i j x * u j x = u i x)

def cutoff (R r ε η : ℝ) : Prop :=
  ∃ (B : Form p.M n 1) (H : Form p.M n 2),
    SmoothOnForm (p.domain R) B ∧
    (∀ x ∈ p.domain R, ∀ v, part B x v ∈ G.lie) ∧
    Curvature (p.domain R) B H ∧
    (∀ z : V, ‖z‖ ≤ r/2 → B (p.e z) = 0) ∧ d.exterior B R r ∧
    let E := fun z => p.density z * size p.g H G (p.e z) ^ 2
    IntegrableOn E (ball 0 R) ∧ (∫ z in ball 0 R, E z) < ε ∧
    (∫ z in {z : V | r/2 ≤ ‖z‖ ∧ ‖z‖ ≤ r}, E z) < η
end Data
end IndexGeometry.GEO12.YM.Puncture

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.YM
open _root_.IndexGeometry.GEO12.YM.CurvatureRegularityD0202

def punctureCutoff : Prop :=
  ∀ {n : ℕ} {G : StructureGroup n} {p : Patch} (d : Puncture.Data p G),
    IntegrableOn d.energy (ball 0 p.R) →
    d.decay ∧ ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ R < p.R ∧
      (∫ z in ball 0 R, d.energy z) < ε ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < R ∧ d.cutoff R r ε η
end Specs.IndexGeometry.GEO12
