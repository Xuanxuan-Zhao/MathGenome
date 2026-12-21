import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SmoothActions
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Topology.Connected.Basic

open scoped Pointwise

namespace Specs.GeoEleven.OrbitTypes

section Subgroups

variable {G : Type*} [Group G]

def stabilizerConjugateType : Type _ :=
  ∀ {G : Type*} [Group G], Subgroup G → Subgroup G → Prop

/-- Conjugacy by a group element. The action of the inner automorphism on a
subgroup is the image of that subgroup under the automorphism. -/
def stabilizerConjugateValue (H K : Subgroup G) : Prop :=
  ∃ g : G, MulAut.conj g • H = K

def subgroupSubconjugateType : Type _ :=
  ∀ {G : Type*} [Group G], Subgroup G → Subgroup G → Prop

/-- The subgroup on the left is conjugate to a subgroup of the one on the right. -/
def subgroupSubconjugateValue (H K : Subgroup G) : Prop :=
  ∃ g : G, MulAut.conj g • H ≤ K

private def subgroupConjugacy (G : Type*) [Group G] : Setoid (Subgroup G) where
  r := stabilizerConjugateValue
  iseqv := by
    constructor
    · intro H
      exact ⟨1, by rw [map_one, one_smul]⟩
    · rintro H K ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [map_inv, inv_smul_smul]⟩
    · rintro H K L ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, by rw [map_mul, mul_smul]⟩

def OrbitTypeType.{u} : Type _ := ∀ (G : Type u) [Group G], Type u

/-- A subgroup conjugacy class, used for stabilizer types. -/
def OrbitTypeValue (G : Type*) [Group G] : Type _ :=
  Quotient (subgroupConjugacy G)

def orbitTypeOfSubgroupType : Type _ :=
  ∀ {G : Type*} [Group G], Subgroup G → OrbitTypeValue G

def orbitTypeOfSubgroupValue (H : Subgroup G) : OrbitTypeValue G :=
  Quotient.mk (subgroupConjugacy G) H

def orbitTypeSubconjugateType : Type _ :=
  ∀ {G : Type*} [Group G], OrbitTypeValue G → OrbitTypeValue G → Prop

/-- Subconjugacy of subgroup representatives, expressed on their conjugacy classes. -/
def orbitTypeSubconjugateValue (a b : OrbitTypeValue G) : Prop :=
  ∃ H K : Subgroup G, orbitTypeOfSubgroupValue H = a ∧
    orbitTypeOfSubgroupValue K = b ∧ subgroupSubconjugateValue H K

def orbitTypeOfSubgroup_eq_iffType : Prop :=
  ∀ {G : Type*} [Group G] (H K : Subgroup G),
    orbitTypeOfSubgroupValue H = orbitTypeOfSubgroupValue K ↔ stabilizerConjugateValue H K

def orbitTypeSubconjugate_iffType : Prop :=
  ∀ {G : Type*} [Group G] (H K : Subgroup G),
    orbitTypeSubconjugateValue (orbitTypeOfSubgroupValue H) (orbitTypeOfSubgroupValue K) ↔
      subgroupSubconjugateValue H K

end Subgroups

section Action

open Specs.GeoEleven.SmoothActions

variable {G M : Type*} [Group G] [MulAction G M]

def orbitTypeType.{g,m} : Type _ :=
  ∀ {G : Type g} {M : Type m} [Group G] [MulAction G M], M → OrbitTypeValue G

/-- The conjugacy class of the stabilizer of a point. -/
def orbitTypeValue (x : M) : OrbitTypeValue G :=
  orbitTypeOfSubgroupValue (leftStabilizerValue x)

def quotientOrbitTypeType.{g,m} : Type _ :=
  ∀ {G : Type g} {M : Type m} [Group G] [MulAction G M], LeftOrbitSpaceValue G M → OrbitTypeValue G

/-- All representatives of an orbit give the same stabilizer conjugacy class. -/
def quotientOrbitTypeValue : LeftOrbitSpaceValue G M → OrbitTypeValue G :=
  Quotient.lift orbitTypeValue (by
    intro x y h
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    apply Quotient.sound
    refine ⟨g⁻¹, ?_⟩
    change MulAut.conj g⁻¹ • MulAction.stabilizer G (g • y) = MulAction.stabilizer G y
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    change MulAut.conj g⁻¹ • (MulAut.conj g • MulAction.stabilizer G y) =
      MulAction.stabilizer G y
    rw [map_inv, inv_smul_smul])

def quotientOrbitType_projectionType : Prop :=
  ∀ {G M : Type*} [Group G] [MulAction G M] (x : M),
    quotientOrbitTypeValue (leftOrbitProjectionValue (G := G) x) = orbitTypeValue x

def orbitTypeLocusType.{g,m} : Type _ :=
  ∀ {G : Type g} {M : Type m} [Group G] [MulAction G M], OrbitTypeValue G → Set (LeftOrbitSpaceValue G M)

/-- The locus of one stabilizer type in the orbit space. -/
def orbitTypeLocusValue (a : OrbitTypeValue G) : Set (LeftOrbitSpaceValue G M) :=
  {q | quotientOrbitTypeValue q = a}

variable [TopologicalSpace M]

def quotientOrbitStratumType.{g,m} : Type _ :=
  ∀ {G : Type g} {M : Type m} [Group G] [MulAction G M] [TopologicalSpace M],
    LeftOrbitSpaceValue G M → Set (LeftOrbitSpaceValue G M)

/-- The connected component of an orbit inside its type locus in the quotient topology. -/
noncomputable def quotientOrbitStratumValue (q : LeftOrbitSpaceValue G M) :
    Set (LeftOrbitSpaceValue G M) :=
  connectedComponentIn (orbitTypeLocusValue (quotientOrbitTypeValue q)) q

def quotientOrbitStrataType.{g,m} : Type _ :=
  ∀ (G : Type g) (M : Type m) [Group G] [MulAction G M] [TopologicalSpace M],
    Set (Set (LeftOrbitSpaceValue G M))

noncomputable def quotientOrbitStrataValue (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace M] : Set (Set (LeftOrbitSpaceValue G M)) :=
  Set.range quotientOrbitStratumValue

def orbitStrataType.{g,m} : Type _ :=
  ∀ (G : Type g) (M : Type m) [Group G] [MulAction G M] [TopologicalSpace M], Set (Set M)

/-- The full inverse images of the quotient strata. -/
noncomputable def orbitStrataValue (G M : Type*) [Group G] [MulAction G M]
    [TopologicalSpace M] : Set (Set M) :=
  (fun S => leftOrbitProjectionValue ⁻¹' S) '' quotientOrbitStrataValue G M

end Action

section Frontier

variable {X : Type*} [TopologicalSpace X]

def orbitFrontierType : Type _ :=
  ∀ {X : Type*} [TopologicalSpace X], Set X → Set X → Prop

/-- The subset S meets the closure of T in the ambient space. -/
def orbitFrontierValue (S T : Set X) : Prop :=
  (S ∩ closure T).Nonempty

def strictOrbitFrontierType : Type _ :=
  ∀ {X : Type*} [TopologicalSpace X], Set X → Set X → Prop

def strictOrbitFrontierValue (S T : Set X) : Prop :=
  S ≠ T ∧ orbitFrontierValue S T

end Frontier

end Specs.GeoEleven.OrbitTypes
