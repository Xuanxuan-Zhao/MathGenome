import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CompactSimpleRoots

open scoped Classical ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.D02.SimplyConnectedPeriods

open _root_.GeoEleven.D02
open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs
open Specs.GeoEleven.CharacterDefs Specs.GeoEleven.PeriodNormalization
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.Complexification (space)
open Specs.GeoEleven.C05.RealRootComparison (cartanPoint)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)

local notation "τ" => (2 * Real.pi)
local notation "κ" => ((τ : ℂ) * Complex.I)

open Specs.GeoEleven.D02.CompactSimpleRoots (Comparison)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The period lattice of each maximal torus of a simply connected compact
connected semisimple Lie group is generated over ℤ by its period coroots.
The datum uses the torus adjoint characters and the full-turn normalization
of the coroots in the complex Cartan. -/
def simplyConnectedPeriodsType : Prop :=
  ∀ {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    [CompactSpace G] [ConnectedSpace G] [SimplyConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, V) G
    letI := TangentLie.tangentLieRingValue (E := V) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
    let D := LieAlgebra.derivedSeries ℝ L 1
    letI : FiniteDimensional ℝ D :=
      FiniteDimensional.of_injective
        ((tangentSpaceCastModel 𝓘(ℝ, V) (1 : G)).toLinearEquiv.toLinearMap.comp D.incl.toLinearMap)
        ((tangentSpaceCastModel 𝓘(ℝ, V) (1 : G)).injective.comp Subtype.val_injective)
    letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
    LieAlgebra.radical ℝ L = ⊥ →
    ∀ (T : Subgroup G) (hT : TorusDefs.IsMaximalTorusValue T),
      letI : CommGroup T := { Subgroup.toGroup T with mul_comm := hT.1.2.2 }
      ∃ A : LieSubalgebra ℝ L,
        (A : Set L) = ClosedDirections.directionsValue T ∧
        let C := A.comap D.incl
        let H := complexSubalgebra C
        let U : Submodule ℝ V := A.toSubmodule
        ∃ atlas : ChartedSpace U T,
          letI := atlas
          ∃ grpT : LieGroup 𝓘(ℝ, U) ∞ T,
            letI := grpT
            GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, V) (T.subtype : T → G) ∧
            ∃ e : U ≃ₗ[ℝ] A,
              (∀ x, (e x : L) = LieGroups.groupHomDifferentialValue T.subtype x) ∧
              ∃ core : InnerProductSpace.Core ℂ (space L),
                letI := core.toNormedAddCommGroup
                letI := InnerProductSpace.ofCore core.toCore
                ∃ ρ : AN06.Groups.UnitaryRepresentation T (space L),
                  (∀ (t : T) (z : ℂ) (x : L),
                    ρ t (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] Adjoint.adjointLinearValue (E := V) (t : G) x) ∧
                  let W := characterWeightSpaceValue (E := U) (unitaryToRepresentation ρ)
                  let R := {χ : SmoothCharacterValue U T | χ ≠ 0 ∧ W χ ≠ ⊥}
                  let Λ := periodLatticeValue U T
                  ∃ (c : SmoothCocharacterValue U T ≃+ Λ)
                    (a : SmoothCharacterValue U T ≃+ Module.Dual ℤ Λ)
                    (p : IntegralRootDatum.Realification Λ ≃ₗ[ℝ] U)
                    (datum : IntegralRootDatum Λ),
                    ∃ (r : datum.roots ≃ rootSet_value H)
                      (q : corootSpan datum.coroots ≃ₗ[ℝ] C),
                    (∀ x : U, x ∈ Λ ↔ Exponential.expValue (G := T) x = 1) ∧
                    (∀ (cochar : SmoothCocharacterValue U T) (t : ℝ),
                      cocharacterHomValue (E := U) (G := T) cochar (Circle.exp (τ * t)) =
                        Exponential.expValue (G := T) (t • (c cochar : U))) ∧
                    (∀ (t : ℝ) (x : Λ), p (t ⊗ₜ[ℤ] x) = t • (x : U)) ∧
                    (∀ (χ : SmoothCharacterValue U T) (x : Λ),
                      realCharacterValue χ (x : U) = (a χ x : ℝ)) ∧
                    datum.roots = a '' R ∧
                    (∀ x : corootSpan datum.coroots,
                      ((q x : D) : L) = (e (p x.val) : L)) ∧
                    let j := (cartanPoint C 1).comp q.toLinearMap
                    Comparison r j ∧ corootLatticeValue datum = ⊤

end Specs.GeoEleven.D02.SimplyConnectedPeriods
