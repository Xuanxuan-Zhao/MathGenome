import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactRootDatum
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.DatumCompactForm

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.D02.CompactDatumRealization

open _root_.GeoEleven.D02
open IntegralRootDatum
open DatumCompactFormSpecs (periodScalar)
open CharacterDefs PeriodNormalization
open C05.AdjointWeights (complexSubalgebra)
open C05.Complexification (space ofReal)
open C05.ComplexLieBaseChange (map)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)

universe u

/-- The nontrivial adjoint characters of a marked torus in a Lie group. -/
def AdjointRootCharacters {B C G Q : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [Group G] [TopologicalSpace G]
    [ChartedSpace B G] [LieGroup 𝓘(ℝ, B) ∞ G]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [Group Q] [TopologicalSpace Q]
    [ChartedSpace C Q] (t : Q →* G) :=
  { χ : SmoothCharacterValue C Q //
    χ ≠ 0 ∧ ∃ v : space (GroupLieAlgebra 𝓘(ℝ, B) G), v ≠ 0 ∧
      ∀ q : Q, ((Adjoint.adjointLinearValue (E := B) (t q)).toLinearMap.baseChange ℂ) v =
        (characterHomValue χ q : ℂ) • v }

set_option backward.isDefEq.respectTransparency false in
/-- Every reduced integral root datum is realized by a compact connected Lie
group with an embedded maximal torus. The lattice identifications use
full-turn cocharacters and the differentials of the actual adjoint characters. -/
def realizationFor {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]
    (D : IntegralRootDatum Λ) : Prop :=
  ∃ (B C G Q : Type u)
    (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : FiniteDimensional ℝ B)
    (_ : Group G) (_ : TopologicalSpace G) (_ : T2Space G)
    (_ : SecondCountableTopology G) (_ : ChartedSpace B G)
    (_ : IsManifold 𝓘(ℝ, B) ∞ G) (_ : LieGroup 𝓘(ℝ, B) ∞ G)
    (_ : CompactSpace G) (_ : ConnectedSpace G)
    (_ : NormedAddCommGroup C) (_ : NormedSpace ℝ C) (_ : FiniteDimensional ℝ C)
    (_ : CommGroup Q) (_ : TopologicalSpace Q) (_ : T2Space Q)
    (_ : SecondCountableTopology Q) (_ : ChartedSpace C Q)
    (_ : IsManifold 𝓘(ℝ, C) ∞ Q) (_ : LieGroup 𝓘(ℝ, C) ∞ Q)
    (_ : CompactSpace Q) (_ : ConnectedSpace Q),
    let L := GroupLieAlgebra 𝓘(ℝ, B) G
    letI := TangentLie.tangentLieRingValue (E := B) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := B) (G := G)
    let S := LieAlgebra.derivedSeries ℝ L 1
    ∃ (t : Q →* G) (A : LieSubalgebra ℝ L)
      (d : Realification Λ ≃ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, C) Q),
      GeoEleven.SmoothEmbedding 𝓘(ℝ, C) 𝓘(ℝ, B) t ∧
      TorusDefs.IsMaximalTorusValue t.range ∧
      (A : Set L) = Set.range (LieGroups.groupHomDifferentialValue (E := C) (F := B) t) ∧
      let H := complexSubalgebra (A.comap S.incl)
      ∃ (c : SmoothCocharacterValue C Q ≃+ Λ)
        (a : SmoothCharacterValue C Q ≃+ Module.Dual ℤ Λ)
        (r : D.roots ≃ AdjointRootCharacters (B := B) (C := C) t)
        (s : D.roots ≃ rootSet_value H),
        (∀ x : Realification Λ, Exponential.expValue (d x) = 1 ↔ x ∈ toReal.range) ∧
        (∀ κ : SmoothCocharacterValue C Q, ∀ u : ℝ,
          cocharacterHomValue κ (Circle.exp (2 * Real.pi * u)) =
            Exponential.expValue (u • d (toReal (c κ)))) ∧
        (∀ χ : SmoothCharacterValue C Q, ∀ x : Realification Λ,
          realCharacterValue χ (d x) = realRoot (a χ) x) ∧
        (∀ χ κ, characterPairingValue χ κ = a χ (c κ)) ∧
        (∀ α : D.roots, a (r α).val = α.val) ∧
        (∀ (α : D.roots) (x : Realification Λ),
          characterDifferentialValue (r α).val (d x) =
            periodScalar * (realRoot α.val x : ℂ)) ∧
        (∀ (α : D.roots) (y : A.comap S.incl) (x : Realification Λ),
          ((y : S) : L) = LieGroups.groupHomDifferentialValue (E := C) (F := B) t (d x) →
            (s α).val (C05.RealRootComparison.cartanPoint (A.comap S.incl) 1 y) =
              characterDifferentialValue (r α).val (d x)) ∧
        (∀ α : D.roots,
          ofReal L (LieGroups.groupHomDifferentialValue (E := C) (F := B) t (d (toReal (D.pairing α).val))) =
            periodScalar • map S.incl (coroot_value H (s α).val : space S))

/-- Existence for every finite free integral root datum. -/
def realizationType : Prop :=
  ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ] (D : IntegralRootDatum Λ),
    realizationFor D

end Specs.GeoEleven.D02.CompactDatumRealization
