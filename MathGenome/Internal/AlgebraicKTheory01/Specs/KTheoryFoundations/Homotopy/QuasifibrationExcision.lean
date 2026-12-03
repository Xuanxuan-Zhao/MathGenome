import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

open scoped unitInterval Topology

namespace KTheoryFoundations.QuasifibrationExcisionSpec

open TopologyModelSpec

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- The point-set fiber with the subspace topology. -/
abbrev StrictFiber (p : C(E, B)) (b : B) := {e : E // p e = b}

/-- The map from the point-set fiber to the path fiber given by constant paths. -/
def strictFiberInclusion (p : C(E, B)) (b : B) :
    C(StrictFiber p b, HomotopyFiber p b) :=
  ⟨fun e ↦ ⟨(e.val, ContinuousMap.const I b), e.property.symm, rfl⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

/-- The quasifibration condition applies at every point, including points with
empty point-set fiber. -/
def IsQuasifibration (p : C(E, B)) : Prop :=
  ∀ b, IsWeakEquivalence (strictFiberInclusion p b)

/-- Restrict a map to the inverse image of a base subspace. -/
def restrictProjection (p : C(E, B)) (U : Set B) : C(p ⁻¹' U, U) :=
  ⟨fun e ↦ ⟨p e.val, e.property⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩

def strictFiberInclusionType := type_of% (@strictFiberInclusion)
def isQuasifibrationType := type_of% (@IsQuasifibration)
def restrictProjectionType := type_of% (@restrictProjection)

/-- Quasifibration excision for a cover by two open sets. -/
def isQuasifibration_of_openCover : Prop :=
  ∀ {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B))
    (U V : Set B), IsOpen U → IsOpen V → U ∪ V = Set.univ →
    IsQuasifibration (restrictProjection p U) →
    IsQuasifibration (restrictProjection p V) →
    IsQuasifibration (restrictProjection p (U ∩ V)) →
    IsQuasifibration p

end KTheoryFoundations.QuasifibrationExcisionSpec
