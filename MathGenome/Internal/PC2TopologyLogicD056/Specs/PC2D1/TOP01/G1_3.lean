import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_1

open Set
open scoped Topology
universe u

namespace Specs.PC2D1.TOP01

def compactSpace_iff_ultrafilter_convergence : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], CompactSpace X ↔
    ∀ U : Ultrafilter X, ∃ x : X, U.toFilter ≤ 𝓝 x

def compactSpace_iff_ultraFamily_convergence : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], CompactSpace X ↔
    ∀ A : Set (Set X), ultraFamily A → ∃ x : X, converges A x

def compactSpace_iff_closed_fip : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], CompactSpace X ↔
    ∀ A : Set (Set X), (∀ F ∈ A, IsClosed F) → hasFIP A → (⋂₀ A).Nonempty

end Specs.PC2D1.TOP01
