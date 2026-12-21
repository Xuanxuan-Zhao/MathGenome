import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ReductiveDefs

open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven

open Specs.GeoEleven.ReductiveDefs

/-- The Lie algebra subspace of a closed subgroup in the ambient identity tangent. -/
abbrev subgroupLieSubmodule : subgroupLieSubmoduleType := @subgroupLieSubmoduleValue

/-- A closed subgroup together with an adjoint-invariant complement to its Lie algebra. -/
abbrev ReductivePresentation {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] (H : Subgroup G) :=
  ReductivePresentationValue (E := E) H

namespace ReductivePresentation

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] {H : Subgroup G}

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G

abbrev projH (P : ReductivePresentation (E := E) H) :
    𝔤 →ₗ[ℝ] subgroupLieSubmodule (E := E) H :=
  projHValue P

abbrev projM (P : ReductivePresentation (E := E) H) : 𝔤 →ₗ[ℝ] P.m :=
  projMValue P

abbrev bracketH (P : ReductivePresentation (E := E) H) (x y : P.m) :
    subgroupLieSubmodule (E := E) H :=
  bracketHValue P x y

abbrev bracketM (P : ReductivePresentation (E := E) H) (x y : P.m) : P.m :=
  bracketMValue P x y

abbrev adjointOnComplement (P : ReductivePresentation (E := E) H) (h : H) : P.m →ₗ[ℝ] P.m :=
  adjointOnComplementValue P h

abbrev IsInvariantInnerProduct (P : ReductivePresentation (E := E) H)
    (B : LinearMap.BilinForm ℝ P.m) : Prop :=
  IsInvariantInnerProductValue P B

abbrev IsNaturallyReductive (P : ReductivePresentation (E := E) H)
    (B : LinearMap.BilinForm ℝ P.m) : Prop :=
  IsNaturallyReductiveValue P B

end ReductivePresentation

theorem subgroupLieSubmodule_eq_directions : subgroupLieSubmodule_eq_directionsType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, hL, _⟩ := closedSubgroup.{_, _, 0, 0, 0} (E := E) H hH
  change (subgroupLieSubmodule (E := E) H : Set (GroupLieAlgebra 𝓘(ℝ, E) G)) = _
  have hSpan : subgroupLieSubmodule (E := E) H = L.toSubmodule := by
    change Submodule.span ℝ (Specs.GeoEleven.ClosedDirections.directionsValue H) = L.toSubmodule
    rw [← hL]
    exact Submodule.span_eq L.toSubmodule
  rw [hSpan]
  exact hL

theorem subgroupLieSubmodule_adjoint_mem : subgroupLieSubmodule_adjoint_memType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H hH h x hx
  let 𝔤 := GroupLieAlgebra 𝓘(ℝ, E) G
  change x ∈ (subgroupLieSubmodule (E := E) H : Set 𝔤) at hx
  change (show 𝔤 from adjointLinear (E := E) (h : G) x) ∈
    (subgroupLieSubmodule (E := E) H : Set 𝔤)
  rw [subgroupLieSubmodule_eq_directions (E := E) H hH] at hx ⊢
  exact ClosedDirections.adjoint_mem_directions (E := E) H h h.property x hx

end GeoEleven
