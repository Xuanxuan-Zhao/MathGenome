import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactRootDatum
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumSimpleBases
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.IntegrableHighestWeightQuotient

open scoped Classical ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.D02.CompactSimpleRoots

open _root_.GeoEleven.D02
open IntegralRootDatum IntegralDatumSpecs DatumSimpleBasesSpecs
open Specs.GeoEleven.CharacterDefs Specs.GeoEleven.PeriodNormalization
open Specs.GeoEleven.C05.AdjointWeights (complexSubalgebra)
open Specs.GeoEleven.C05.Complexification (space)
open Specs.GeoEleven.C05.RealRootComparison (cartanPoint)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.VermaModules (Direction Regular)
open Specs.LieAlgebrasAndRepresentations.SerreRelations (positive simple)
open Specs.LieAlgebrasAndRepresentations.IntegrableHighestWeightQuotient (IsDominant)
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)

local notation "τ" => (2 * Real.pi)
local notation "κ" => ((τ : ℂ) * Complex.I)

section Ordering

variable {Λ M : Type*} [AddCommGroup Λ] [Module ℤ Λ]
  [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
  {datum : IntegralRootDatum Λ} {H : LieSubalgebra ℂ M}

/-- The two orderings have the same evaluations up to the positive factor
from the full-turn normalization. -/
def Matches (r : datum.roots ≃ rootSet_value H)
    (x : {x // isRegularValue datum x}) (φ : Direction H) : Prop :=
  ∀ α : datum.roots, φ (r α).val = τ * realRoot α.val x.val

/-- The positive and simple sets match, and the coordinates dual to the
simple period coroots extend to dominant integral weights on the Cartan. -/
def SimpleWeights (r : datum.roots ≃ rootSet_value H)
    (j : corootSpan datum.coroots →ₗ[ℝ] H)
    (x : {x // isRegularValue datum x}) (φ : Direction H) : Prop :=
  (fun α : datum.roots => (r α).val) '' {α | α.val ∈ positiveRootsValue datum x}
    = positive H φ ∧
  (fun α : datum.roots => (r α).val) '' {α | α.val ∈ Simple datum x}
    = simple H φ ∧
  ∃ b : Module.Basis (Simple datum x) ℝ (corootSpan datum.coroots),
    (∀ i, b i = corootVector datum (simpleRoot datum i)) ∧
    ∃ μ : Simple datum x → Module.Dual ℂ H,
      (∀ i y, μ i (j y) = κ * (b.coord i y : ℂ)) ∧
      (∀ i k : Simple datum x,
        μ i (coroot_value H (r (simpleRoot datum k)).val) = if i = k then 1 else 0) ∧
      ∀ i, IsDominant H φ (μ i)

/-- The normalized root and coroot identities, both directions of the ordering
correspondence, and the weight conclusion for each pair of matching orderings. -/
def Comparison (r : datum.roots ≃ rootSet_value H)
    (j : corootSpan datum.coroots →ₗ[ℝ] H) : Prop :=
  (∀ α : datum.roots, ∀ y : corootSpan datum.coroots,
    (r α).val (j y) = κ * (restrictRoot datum.coroots α.val y : ℂ)) ∧
  (∀ α : datum.roots,
    j (corootVector datum α) = κ • coroot_value H (r α).val) ∧
  (∀ x : {x // isRegularValue datum x},
    ∃ y : corootSpan datum.coroots,
      let φ : Direction H :=
        Complex.imLm.comp ((Module.Dual.eval ℂ H (j y)).restrictScalars ℝ)
      Regular H φ ∧ Matches r x φ) ∧
  (∀ φ : Direction H, Regular H φ →
    ∃ x : {x // isRegularValue datum x}, Matches r x φ) ∧
  ∀ (x : {x // isRegularValue datum x}) (φ : Direction H),
    Matches r x φ → SimpleWeights r j x φ

end Ordering

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compatible orderings and fundamental weights for the period datum of an
actual maximal torus, with its adjoint characters and derived Cartan. -/
def compactSimpleRootsType : Prop :=
  ∀ {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, V) G
    letI := TangentLie.tangentLieRingValue (E := V) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
    let D := LieAlgebra.derivedSeries ℝ L 1
    letI : FiniteDimensional ℝ D :=
      FiniteDimensional.of_injective
        ((tangentSpaceCastModel 𝓘(ℝ, V) (1 : G)).toLinearEquiv.toLinearMap.comp D.incl.toLinearMap)
        ((tangentSpaceCastModel 𝓘(ℝ, V) (1 : G)).injective.comp Subtype.val_injective)
    letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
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
                    Comparison r j

end Specs.GeoEleven.D02.CompactSimpleRoots
