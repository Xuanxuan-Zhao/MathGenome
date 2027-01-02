import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HCobordism
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.TOP08.Puncture
open Geometry

/-- Inverse coordinates defined on an open neighborhood of the closed unit disk. -/
structure Disk (n : ℕ) (M : Space) where
  chart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M
  contains : Metric.closedBall 0 1 ⊆ chart.source
  smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.model ∞ chart chart.source
  inverse : ContMDiffOn M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ chart.symm chart.target

variable {n : ℕ} {M : Space}

def Disk.body (D : Disk n M) : Set M := D.chart '' Metric.closedBall 0 1

def complement (D E : Disk n M) : Set M := (interior D.body ∪ interior E.body)ᶜ

def Realizes (D E : Disk n M) {B : IncomingManifold} (C : MarkedCobordism B)
    (j : C.W → M) : Prop :=
  C.W.dim = n ∧ GEO12.Embedding C.W M j ∧ Set.range j = complement D E ∧
  Set.range (j ∘ C.incoming.incl) = frontier D.body ∧
  Set.range (j ∘ C.outgoing.incl) = frontier E.body

def statement : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ M : Space, IsHomotopySphere n M →
    ∀ D E : Disk n M, Disjoint D.body E.body →
      ∃ (B : IncomingManifold) (C : MarkedCobordism B) (j : C.W → M),
        Realizes D E C j ∧ SimplyConnectedSpace C.W ∧ IsHCobordism C

end IndexGeometry.TOP08.Puncture
