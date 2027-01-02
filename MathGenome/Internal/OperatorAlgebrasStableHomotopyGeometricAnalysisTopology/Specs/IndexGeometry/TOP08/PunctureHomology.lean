import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Chains

namespace IndexGeometry.TOP08.Puncture.Homology
open Geometry Set

def Acyclic {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ q : ℤ, Subsingleton (TOP05.Chains.relativeHomology ⟨TopCat.of X,A⟩ ℤ q)

def statement : Prop :=
  ∀ n, 3 ≤ n → ∀ M : Space, IsHomotopySphere n M →
    ∀ D E : Disk n M, Disjoint D.body E.body →
    ∀ (B : IncomingManifold) (C : MarkedCobordism B) (j : C.W → M), Realizes D E C j →
      Acyclic (range C.incoming.incl) ∧ Acyclic (range C.outgoing.incl)

end IndexGeometry.TOP08.Puncture.Homology
