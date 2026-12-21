import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff

namespace GeoEleven

/-- The torus condition on a standalone Lie group with its given topology. -/
def IsTorusGroup (T : Type*) [Group T] [TopologicalSpace T] : Prop :=
  CompactSpace T ∧ ConnectedSpace T ∧ ∀ x y : T, x * y = y * x

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A torus subgroup is compact and connected in the ambient topology and is abelian. -/
def IsTorus (T : Subgroup G) : Prop :=
  IsCompact (T : Set G) ∧ IsConnected (T : Set G) ∧ ∀ x y : T, x * y = y * x

/-- A maximal torus is a torus with no strictly larger torus subgroup. -/
def IsMaximalTorus (T : Subgroup G) : Prop :=
  IsTorus T ∧ ∀ U : Subgroup G, IsTorus U → T ≤ U → U = T

/-- The subgroup and standalone predicates agree for the subgroup topology. -/
theorem isTorus_iff_isTorusGroup (T : Subgroup G) : IsTorus T ↔ IsTorusGroup T := by
  rw [IsTorus, IsTorusGroup, isCompact_iff_compactSpace, isConnected_iff_connectedSpace]
  rfl

theorem isTorus_bot : IsTorus (⊥ : Subgroup G) := by
  refine ⟨?_, ?_, fun x y => Subsingleton.elim (x * y) (y * x)⟩
  · rw [Subgroup.coe_bot]
    exact isCompact_singleton
  · rw [Subgroup.coe_bot]
    exact isConnected_singleton

/-- A torus in a Hausdorff ambient group is closed and hence eligible for the
embedded Lie subgroup construction when the ambient group is a Lie group. -/
theorem IsTorus.isClosed [T2Space G] {T : Subgroup G} (hT : IsTorus T) :
    IsClosed (T : Set G) :=
  hT.1.isClosed

end GeoEleven
