import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactRootDatum
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.MaximalToriConjugate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.TransportLieRoots

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.D02.CompactDatumFunctor

open _root_.GeoEleven.D02
open IntegralRootDatum
open C05.AdjointWeights (complexSubalgebra)
open C05.Complexification (space ofReal)
open C05.ComplexLieBaseChange (map)
open C05.RealRootComparison (cartanPoint)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.MaximalTori (IsMaximalToral_value)
open Specs.LieAlgebrasAndRepresentations.SolvableRadical (IsSemisimple_value)

universe u v g h

local notation "𝔡" L => LieAlgebra.derivedSeries ℝ L 1
local notation "ζ" => ((2 * (Real.pi : ℂ)) * Complex.I)

/-- A realization of a torus datum in the ambient algebra. The lattice consists
of the full periods. The integral roots are the real forms of the complex
adjoint roots on the derived torus, extended by zero on the center.
The paired periods are the compact Killing-normalized coroots. -/
structure Marking {L : Type u} [LieRing L] [LieAlgebra ℝ L]
    {G : Type g} [Group G] (exp : L → G) (torusDirections : Set L)
    (Λ : Type v) [AddCommGroup Λ] [Module ℤ Λ] where
  torus : LieSubalgebra ℝ L
  torus_eq : (torus : Set L) = torusDirections
  realify : Realification Λ ≃ₗ[ℝ] torus
  datum : IntegralRootDatum Λ
  lattice_injective : Function.Injective (toReal (Λ := Λ))
  periods : ∀ X : torus, exp X = 1 ↔ ∃ x : Λ, realify (toReal x) = X
  semisimple : IsSemisimple_value ℂ (space (𝔡 L))
  maximal_toral : ∀ [FiniteDimensional ℂ (space (𝔡 L))], IsMaximalToral_value (complexSubalgebra (torus.comap (𝔡 L).incl))
  rootEquiv : datum.roots ≃ rootSet_value (complexSubalgebra (torus.comap (𝔡 L).incl))
  root_eval : ∀ (α : datum.roots) (y : torus.comap (𝔡 L).incl),
    (rootEquiv α).val (cartanPoint _ 1 y) =
      ζ * (realRoot α.val (realify.symm ⟨(y : 𝔡 L), y.property⟩) : ℂ)
  coroot_eq : ∀ [FiniteDimensional ℂ (space (𝔡 L))] (α : datum.roots),
    ofReal L (realify (toReal (datum.pairing α).val) : L) =
      ζ • map (𝔡 L).incl (coroot_value _ (rootEquiv α).val : space (𝔡 L))
  coroot_span : (corootSpan datum.coroots).map
    (torus.incl.toLinearMap.comp realify.toLinearMap) =
      (𝔡 L).toSubmodule ⊓ torus.toSubmodule
  root_kernel : (rootKernel datum.roots).map
    (torus.incl.toLinearMap.comp realify.toLinearMap) =
      (LieAlgebra.center ℝ L).toSubmodule

local notation "𝔤[" E "," G "]" => GroupLieAlgebra 𝓘(ℝ, E) G

/-- Every chosen maximal torus has a realization of its datum. -/
def markingExistsType : Prop :=
  ∀ {E : Type u} {G : Type g} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [ConnectedSpace G],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    ∀ (T : Subgroup G), TorusDefs.IsMaximalTorusValue T →
      ∃ (Λ : Type u) (a : AddCommGroup Λ),
        letI := a
        ∃ m : Module ℤ Λ,
          letI := m
          Nonempty (Marking (L := 𝔤[E,G]) (Exponential.expValue (E := E))
            (ClosedDirections.directionsValue T) Λ)

/-- An isomorphism of compact connected Lie groups transports the paired integral
datum by the differential of the isomorphism followed by conjugation in the
target. The equation on periods specifies the inducing lattice map. -/
def compactDatumFunctorType : Prop :=
  ∀ {E : Type u} {G : Type g} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [ConnectedSpace G]
    {F : Type v} {H : Type h} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Group H] [TopologicalSpace H] [T2Space H]
    [SecondCountableTopology H] [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H]
    [LieGroup 𝓘(ℝ, F) ∞ H] [CompactSpace H] [ConnectedSpace H],
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    letI := TangentLie.tangentLieRingValue (E := F) (G := H)
    letI := TangentLie.tangentLieAlgebraValue (E := F) (G := H)
    ∀ (f : LieGroups.SmoothGroupIsoValue (E := E) (F := F) G H)
      (T : Subgroup G) (S : Subgroup H),
      TorusDefs.IsMaximalTorusValue T → TorusDefs.IsMaximalTorusValue S →
      ∀ {Λ : Type u} [AddCommGroup Λ] [Module ℤ Λ]
        {Μ : Type v} [AddCommGroup Μ] [Module ℤ Μ]
        (A : Marking (L := 𝔤[E,G]) (Exponential.expValue (E := E))
          (ClosedDirections.directionsValue T) Λ)
        (B : Marking (L := 𝔤[F,H]) (Exponential.expValue (E := F))
          (ClosedDirections.directionsValue S) Μ),
      ∃ k : H,
        let q := f.val.trans (MulAut.conj k)
        T.map q.toMonoidHom = S ∧
        ∃ e : Iso A.datum B.datum, ∀ x : Λ,
          (B.realify (toReal (e.latticeEquiv x)) : 𝔤[F,H]) =
            LieGroups.groupHomDifferentialValue (E := E) (F := F) q.toMonoidHom
              (A.realify (toReal x) : 𝔤[E,G])

end Specs.GeoEleven.D02.CompactDatumFunctor
