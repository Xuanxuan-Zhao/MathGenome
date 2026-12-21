import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff

namespace Specs.GeoEleven.TorusDefs

def IsTorusGroupType : Type _ := ∀ (T : Type*) [Group T] [TopologicalSpace T], Prop

/-- For a standalone Lie group, its given topology is compact and connected
and its multiplication is commutative. -/
def IsTorusGroupValue (T : Type*) [Group T] [TopologicalSpace T] : Prop :=
  CompactSpace T ∧ ConnectedSpace T ∧ ∀ x y : T, x * y = y * x

def IsTorusType : Type _ := ∀ {G : Type*} [Group G] [TopologicalSpace G], Subgroup G → Prop

/-- A subgroup torus uses the topology inherited from the ambient Lie group. -/
def IsTorusValue {G : Type*} [Group G] [TopologicalSpace G] (T : Subgroup G) : Prop :=
  IsCompact (T : Set G) ∧ IsConnected (T : Set G) ∧ ∀ x y : T, x * y = y * x

def IsMaximalTorusType : Type _ := IsTorusType

/-- Maximality is by inclusion among all torus subgroups. -/
def IsMaximalTorusValue {G : Type*} [Group G] [TopologicalSpace G] (T : Subgroup G) : Prop :=
  IsTorusValue T ∧ ∀ U : Subgroup G, IsTorusValue U → T ≤ U → U = T

def isTorus_iff_isTorusGroupType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] (T : Subgroup G),
    IsTorusValue T ↔ IsTorusGroupValue T

def isTorus_botType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G], IsTorusValue (⊥ : Subgroup G)

/-- In the Hausdorff ambient group, a torus has closed image, so the
closed subgroup theorem supplies the embedded Lie structure. -/
def IsTorus.isClosedType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] {T : Subgroup G},
    IsTorusValue T → IsClosed (T : Set G)

end Specs.GeoEleven.TorusDefs
