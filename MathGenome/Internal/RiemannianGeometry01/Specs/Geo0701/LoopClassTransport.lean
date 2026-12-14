import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FreeLoops
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.FundamentalGroupoid
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Free homotopy and the based loop classes used in D03.14, D03.10 and D03.11. -/
namespace Geo0701.LoopClassTransport.Specs

open Geo0701.FreeLoops.Specs P202Specs.Topology SmoothManifolds.AtlasData
open scoped unitInterval

universe u

def freelyHomotopicEquivalenceType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M],
    Equivalence (freelyHomotopic : Loop M → Loop M → Prop)

def nontrivial_iff_of_freelyHomotopicType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {α β : Loop M},
    freelyHomotopic α β → (nontrivial α ↔ nontrivial β)

/-- The trace runs in homotopy time from the basepoint of `α` to that of `β`. -/
def loopClass_eq_changeBasepointType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {α β : Loop M}
    (H : C(I × I, M)),
    (∀ t : I, H (0, t) = α.2 t) →
    (∀ t : I, H (1, t) = β.2 t) →
    (∀ s : I, H (s, 0) = H (s, 1)) →
    ∀ d : Path α.1 β.1, (∀ s : I, d s = H (s, 0)) →
      loopClass α.2 = changeBasepoint d (loopClass β.2)

def freelyHomotopic_constant_iffType : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] (α : Loop M),
    (∃ x : M, freelyHomotopic α (constant x)) ↔ loopClass α.2 = 1

def exists_nontrivial_of_not_simplyConnectedType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (_S : SmoothManifold n .euclidean M),
    ¬ SimplyConnectedSpace M → ∃ α : Loop M, nontrivial α

end Geo0701.LoopClassTransport.Specs
