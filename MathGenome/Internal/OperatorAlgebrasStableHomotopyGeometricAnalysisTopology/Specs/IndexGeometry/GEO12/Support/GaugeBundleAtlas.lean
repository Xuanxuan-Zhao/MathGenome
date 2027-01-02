import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeSpaces

noncomputable section
open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev Set
open scoped NNReal ENNReal ContDiff Manifold
namespace IndexGeometry.GEO12.GaugeBundleAtlas
open Gauge GaugeSpaces

def Ω : Opens X := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}

structure Patch (B : Principal M G) where
  frame : M
  param : X → M
  coord : M → X
  D : Set X
  W : Set M
  openD : IsOpen D
  openW : IsOpen W
  large : Metric.closedBall 0 1 ⊆ D
  sub : W ⊆ B.patch frame
  forward : MapsTo param D W
  backward : MapsTo coord W D
  left : LeftInvOn coord param D
  right : RightInvOn coord param W
  smooth : ContMDiffOn 𝓘(ℝ, X) M.model ∞ param D
  inverse : ContMDiffOn M.model 𝓘(ℝ, X) ∞ coord W

variable {B : Principal M G} (a b : Patch B)
def Patch.region := a.param '' (Ω : Set X)
def domain := (Ω : Set X) ∩ b.param ⁻¹' a.region
def transition := B.t a.frame b.frame ∘ b.param

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
def Represents (d : Overlap Ω p G) : Prop :=
  (d.V : Set X) ⊆ domain a b ∧
  EqOn d.c.toFun (a.coord ∘ b.param) d.V ∧
  ∀ᵐ x ∂volume.restrict (d.V : Set X), value d.t x = transition a b x ∧
    ∀ (i : I) u v, partialAt d.t i x u v =
      fderiv ℝ (fun y => transition a b y u v) x (coordinateVector 4 i)

structure Presentation (B : Principal M G) (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  n : ℕ
  patch : Fin n → Patch B
  opened : ∀ i, IsOpen (patch i).region
  cover : ∀ x : M, ∃ i, x ∈ (patch i).region
  pieces : Fin n → Fin n → Set (Overlap Ω p G)
  countable : ∀ i j, (pieces i j).Countable
  valid : ∀ i j, ∀ d ∈ pieces i j, Represents (patch i) (patch j) d
  covers : ∀ i j, ∀ x ∈ domain (patch i) (patch j), ∃ d ∈ pieces i j, x ∈ d.V
end IndexGeometry.GEO12.GaugeBundleAtlas

namespace Specs.IndexGeometry.GEO12.GaugeBundleAtlas
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Gauge
def existence : Prop :=
  ∀ {M : Manifold}, Closed M → M.dim = 4 → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 →
    Nonempty (_root_.IndexGeometry.GEO12.GaugeBundleAtlas.Presentation B p)
end Specs.IndexGeometry.GEO12.GaugeBundleAtlas
