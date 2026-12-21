import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeilLift
import Mathlib.Topology.Algebra.ProperAction.Basic

open MeasureTheory
open scoped CompactlySupported

namespace Specs.GeoEleven.C06.WeilNecessity

open Specs.D11.Ch18.RadonPredicates (isRadonValue)
open Specs.D11.Ch21.HaarDefinition (leftHaarValue)
open Specs.D11.Ch21.ModularFunction (modularFunction_value)
open Specs.GeoEleven.C06.WeilTest (IsFiberAverage)

local instance (priority := 2000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X

/-- Invariance uses the canonical left action on the space of left cosets. -/
def IsInvariantRadon {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [T2Space (G ⧸ H)] [LocallyCompactSpace (G ⧸ H)]
    (ν : @Measure (G ⧸ H) (borel (G ⧸ H))) : Prop :=
  isRadonValue ν ∧ ∀ a : G, ν.map (fun x : G ⧸ H => a • x) = ν

/-- The lift of a quotient measure is represented by left Haar on the ambient
group, with a strictly positive scalar relative to the prescribed left Haar. -/
def existsHaarLiftType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)),
    letI := hH
    letI : LocallyCompactSpace H := hH.locallyCompactSpace
    ∀ (μG : @Measure G (borel G)) (μH : @Measure H (borel H)), leftHaarValue μG →
    leftHaarValue μH →
    ∀ (T : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ)), IsFiberAverage μH T →
    ∀ (ν : @Measure (G ⧸ H) (borel (G ⧸ H))), ν ≠ 0 → IsInvariantRadon ν →
    ∃ (ρ : @Measure G (borel G)), leftHaarValue ρ ∧
      (∀ f : C_c(G, ℝ), (∫ g, f g ∂ρ) = ∫ x, T f x ∂ν) ∧
      ∃ c : ℝ, 0 < c ∧ ρ = ENNReal.ofReal c • μG ∧
        ∀ f : C_c(G, ℝ), (∫ x, T f x ∂ν) = c * ∫ g, f g ∂μG

/-- The modular characters agree on the subgroup whenever an invariant
nonzero Radon measure exists. The convention is the scaling of right images. -/
def modular_eq_of_invariantRadonType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)),
    letI := hH
    letI : LocallyCompactSpace H := hH.locallyCompactSpace
    ∀ (μG : @Measure G (borel G)) (μH : @Measure H (borel H)), leftHaarValue μG →
    leftHaarValue μH →
    ∀ (ν : @Measure (G ⧸ H) (borel (G ⧸ H))), ν ≠ 0 → IsInvariantRadon ν →
    ∀ a : H, modularFunction_value μG (a : G) = modularFunction_value μH a

/-- Equality of the integrated fiber averages determines a Radon measure on
the quotient. -/
def eq_of_equalLiftsType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)),
    letI := hH
    letI : LocallyCompactSpace H := hH.locallyCompactSpace
    ∀ (μH : @Measure H (borel H)), leftHaarValue μH →
    ∀ (T : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ)), IsFiberAverage μH T →
    ∀ (ν₁ ν₂ : @Measure (G ⧸ H) (borel (G ⧸ H))),
    isRadonValue ν₁ → isRadonValue ν₂ →
    (∀ f : C_c(G, ℝ), (∫ x, T f x ∂ν₁) = ∫ x, T f x ∂ν₂) → ν₁ = ν₂

/-- Any two nonzero invariant Radon measures on the quotient differ by a
strictly positive multiple. -/
def invariantRadon_uniqueType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)),
    letI := hH
    ∀ (ν₁ ν₂ : @Measure (G ⧸ H) (borel (G ⧸ H))), ν₁ ≠ 0 → IsInvariantRadon ν₁ →
    ν₂ ≠ 0 → IsInvariantRadon ν₂ → ∃ c : ℝ, 0 < c ∧ ν₂ = ENNReal.ofReal c • ν₁

end Specs.GeoEleven.C06.WeilNecessity
