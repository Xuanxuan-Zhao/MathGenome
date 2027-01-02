import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Forms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Bochner

noncomputable section
namespace IndexGeometry.GEO12.C02_05
open Geometry TensorCalculus Bochner

variable {M : Manifold} (g : RiemannianMetric M)

def NonnegativeRicci : Prop := ∀ x (v : Tangent M x), 0 ≤ ricci g x v v
def PositiveSomewhere : Prop := ∃ x, ∀ v : Tangent M x, v ≠ 0 → 0 < ricci g x v v
def Harmonic (α : OneForm M) : Prop :=
  CovectorFieldOn M Set.univ α ∧ ∀ x v, hodgeOne g α x v = 0
def Parallel (α : OneForm M) : Prop :=
  ∀ x v, leviCivita g (raised g α) x v = 0

/-- Vanishing of real degree-one de Rham cohomology, expressed as exactness. -/
def H1Zero (N : Manifold) : Prop :=
  ∀ α : OneForm N, CovectorFieldOn N Set.univ α →
    (∀ x u v, exterior α x u v = 0) →
    ∃ f : N → ℝ, ScalarOn N Set.univ f ∧ ∀ x v, α x v = d f x v

def identities : Prop := Specs.IndexGeometry.GEO12.Bochner.weitzenbock ∧
  Specs.IndexGeometry.GEO12.Bochner.scalarBochner

def parallelism : Prop := ∀ {N : Manifold}, Closed N → ConnectedSpace N →
  ∀ h : RiemannianMetric N, NonnegativeRicci h →
    ∀ α, Harmonic h α → Parallel h α ∧ (PositiveSomewhere h → α = 0)

def vanishing : Prop := ∀ {N : Manifold}, Closed N → ConnectedSpace N →
  ∀ h : RiemannianMetric N, NonnegativeRicci h → PositiveSomewhere h → H1Zero N

open Forms

/-- Exactness in the shared alternating-form complex, also after complexification. -/
def formsExact : Prop := ∀ {N : Manifold}, Closed N → ConnectedSpace N →
  ∀ h : RiemannianMetric N, NonnegativeRicci h → PositiveSomewhere h →
    (∀ α : ScalarForm N ℝ 1, DeRham α 0 → ∃ β : ScalarForm N ℝ 0, DeRham β α) ∧
    (∀ α : ScalarForm N ℂ 1, DeRham α 0 → ∃ β : ScalarForm N ℂ 0, DeRham β α)

end IndexGeometry.GEO12.C02_05
