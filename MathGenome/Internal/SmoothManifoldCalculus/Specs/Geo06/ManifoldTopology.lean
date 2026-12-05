import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldModels
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Separation.Regular

/-! Local topology and connected components for GEO-06 C01.01. -/

namespace Specs.Geo06.ManifoldTopology

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
open Set Topology

universe u

def locallyCompactSpaceType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (_A : TopologicalManifold n kind M), LocallyCompactSpace M

def locallyPathConnectedSpaceType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (_A : TopologicalManifold n kind M), LocallyPathConnectedSpace M

def countable_chart_coverType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (A : TopologicalManifold n kind M),
    ∃ C : Set (ModelChart n kind M), C.Countable ∧ C ⊆ A.atlas ∧
      ∀ p : M, ∃ c ∈ C, p ∈ c.source

def regularSpaceType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (_A : TopologicalManifold n kind M), RegularSpace M

def paracompactSpaceType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (_A : TopologicalManifold n kind M), ParacompactSpace M

def isOpen_connectedComponentType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (_A : TopologicalManifold n kind M) (p : M), IsOpen (connectedComponent p)

def isPathConnected_connectedComponentType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (_A : TopologicalManifold n kind M) (p : M), IsPathConnected (connectedComponent p)

def countable_connectedComponentsType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    (_A : TopologicalManifold n kind M), (range (connectedComponent (α := M))).Countable

/-- Relative coordinate balls can be shrunk inside any neighborhood, with their
closures still in the chart on both sides. Convexity is in the ambient coordinates. -/
def exists_chart_ballType : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    [T2Space M] (c : ModelChart n kind M) (p : M) (s : Set M),
    p ∈ c.source → s ∈ 𝓝 p →
    ∃ r : ℝ, 0 < r ∧
      let B := Metric.ball (c p).val r
      let V : Set (ModelSpace n kind) := Subtype.val ⁻¹' B
      let U : Set M := c.symm '' V
      Convex ℝ (B ∩ modelSet n kind) ∧
        IsCompact (closure V) ∧ closure V ⊆ c.target ∧
        IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) ∧ closure U ⊆ c.source ∩ s

def discreteTopology_zeroType : Prop :=
  ∀ {kind : ModelKind} {M : Type u} [TopologicalSpace M],
    TopologicalManifold 0 kind M → DiscreteTopology M

def countable_zeroType : Prop :=
  ∀ {kind : ModelKind} {M : Type u} [TopologicalSpace M],
    TopologicalManifold 0 kind M → Countable M

end Specs.Geo06.ManifoldTopology
