import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Covers

/-! The homology Whitehead criterion for maps induced on actual based loop spaces. -/

open CategoryTheory P202.Cellular

universe u

namespace KTheoryFoundations.LoopHomologyWhiteheadSpec

open TopologyModelSpec

/-- The integral homology hypothesis and the weak equivalence conclusion both
refer to postcomposition on the endpoint-fixed compact-open loop spaces.
The CW models are equipped with based homotopy equivalences. -/
def loopMap_weakEquivalence_of_homologyIso : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : BasedMap x y)
    {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [CWStructure A] [CWStructure B] {a : A} {b : B}
    (_eX : BasedHomotopyEquiv (loopBasepoint x) a)
    (_eY : BasedHomotopyEquiv (loopBasepoint y) b),
    (∀ n : ℤ, IsIso ((integralHomology n).map (TopCat.ofHom (loopMap f).map))) →
    IsWeakEquivalence (loopMap f).map

end KTheoryFoundations.LoopHomologyWhiteheadSpec
