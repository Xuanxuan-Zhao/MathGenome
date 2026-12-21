import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactCoroot
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.RealRootComparison
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.IntegralDatum
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.PeriodNormalization

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.C05.CompactRootDatum

open _root_.GeoEleven.D02
open CharacterDefs PeriodNormalization
open AdjointWeights (complexSubalgebra)
open Complexification (space ofReal)
open ComplexLieBaseChange (map)
open D03.ComplexActions (unitaryToRepresentation)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.RealRootSpace (realCartan)

local notation "τ" => (2 * Real.pi)

section Normalizer

variable {U G : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [Group G] [TopologicalSpace G] (T : Subgroup G)
  [ChartedSpace U T] [LieGroup 𝓘(ℝ, U) ∞ T]

/-- Conjugation acts on the datum by pushforward on cocharacters and inverse
pullback on characters. The isomorphism preserves the root-coroot matching. -/
def NormalizerPreserves (comm : ∀ x y : T, x * y = y * x) :
    letI : CommGroup T := { Subgroup.toGroup T with mul_comm := comm }
    (SmoothCocharacterValue U T ≃+ periodLatticeValue U T) →
    (SmoothCharacterValue U T ≃+ Module.Dual ℤ (periodLatticeValue U T)) →
    IntegralRootDatum (periodLatticeValue U T) → Prop := by
  letI : CommGroup T := { Subgroup.toGroup T with mul_comm := comm }
  intro c a datum
  exact ∀ g : G, g ∈ Subgroup.normalizer (T : Set G) →
    ∃ f : IntegralRootDatum.Iso datum datum,
      (∀ (cochar : SmoothCocharacterValue U T) (z : Circle),
        ((cocharacterHomValue (E := U) (G := T) (c.symm (f.latticeEquiv (c cochar))) z : T) : G) =
          g * (cocharacterHomValue (E := U) (G := T) cochar z : G) * g⁻¹) ∧
      (∀ (χ : SmoothCharacterValue U T) (t t' : T),
        (t' : G) = g⁻¹ * (t : G) * g →
        characterHomValue
          (a.symm (IntegralRootDatum.transportRoot f.latticeEquiv (a χ))) t =
          characterHomValue χ t') ∧
      ∀ (χ : SmoothCharacterValue U T) (cochar : SmoothCocharacterValue U T),
        characterPairingValue (E := U) (G := T) (a.symm (IntegralRootDatum.transportRoot f.latticeEquiv (a χ)))
          (c.symm (f.latticeEquiv (c cochar))) = characterPairingValue (E := U) (G := T) χ cochar

end Normalizer

set_option backward.isDefEq.respectTransparency false in
/-- The reduced integral datum on the full period lattice of a maximal torus.
The roots are the actual adjoint characters and the paired periods are the
full-turn velocities of the compact coroot circles. -/
def compactRootDatumType : Prop :=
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
                    (datum : IntegralRootDatum Λ) (r : R ≃ rootSet_value H),
                    (∀ x : U, x ∈ Λ ↔ Exponential.expValue (G := T) x = 1) ∧
                    (∀ (q : ℝ) (x : Λ), p (q ⊗ₜ[ℤ] x) = q • (x : U)) ∧
                    (∀ (cochar : SmoothCocharacterValue U T) (t : ℝ),
                      cocharacterHomValue (E := U) (G := T) cochar (Circle.exp (τ * t)) =
                        Exponential.expValue (G := T) (t • (c cochar : U))) ∧
                    (∀ (χ : SmoothCharacterValue U T) (x : Λ),
                      realCharacterValue χ (x : U) = (a χ x : ℝ)) ∧
                    (∀ (χ : SmoothCharacterValue U T) (cochar : SmoothCocharacterValue U T),
                      a χ (c cochar) = characterPairingValue (E := U) (G := T) χ cochar) ∧
                    ∃ hroots : datum.roots = a '' R,
                    (∀ χ : R,
                      (∀ y : C,
                        (r χ).val (RealRootComparison.cartanPoint C 1 y) =
                          (τ : ℂ) * Complex.I *
                            (realCharacterValue χ.val (e.symm ⟨(y : D), y.property⟩) : ℂ)) ∧
                      let x := (datum.pairing ⟨a χ.val, by
                        rw [hroots]
                        exact ⟨χ.val, χ.property, rfl⟩⟩).val
                      ofReal L (e (x : U) : L) =
                        ((τ : ℂ) * Complex.I) • map D.incl (coroot_value H (r χ).val : space D)) ∧
                    (IntegralRootDatum.corootSpan datum.coroots).map
                      (A.incl.toLinearMap.comp (e.toLinearMap.comp p.toLinearMap)) =
                        D.toSubmodule ⊓ A.toSubmodule ∧
                    (IntegralRootDatum.rootKernel datum.roots).map
                      (A.incl.toLinearMap.comp (e.toLinearMap.comp p.toLinearMap)) =
                        (LieAlgebra.center ℝ L).toSubmodule ∧
                    NormalizerPreserves T hT.1.2.2 c a datum

end Specs.GeoEleven.C05.CompactRootDatum
