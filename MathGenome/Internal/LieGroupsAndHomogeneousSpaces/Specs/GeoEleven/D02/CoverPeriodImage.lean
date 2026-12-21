import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.TorusCoverLie

open scoped ContDiff Manifold

namespace Specs.GeoEleven.D02.CoverPeriodImage

open ClosedDirections (directionsValue)
open Exponential (expValue)

/-- For the full torus lift `U = 𝔷 × T_K`, express its
exponential on the base torus algebra using the covering differential.
The inverse image of the covering kernel is the base period lattice, whose
image under this exponential is the whole covering kernel. -/
def coverPeriodImageType : Prop :=
  ∀ {Z F E K G : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ChartedSpace F K] [IsManifold 𝓘(ℝ, F) ∞ K] [LieGroup 𝓘(ℝ, F) ∞ K]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G],
    let A := Multiplicative Z
    letI : ChartedSpace Z A := VectorGroup.chartedSpaceValue Z
    letI : ChartedSpace (Z × F) (A × K) := prodChartedSpace Z A F K
    ∀ [IsManifold 𝓘(ℝ, Z × F) ∞ (A × K)] [LieGroup 𝓘(ℝ, Z × F) ∞ (A × K)]
      (p : (A × K) →* G), ContMDiff 𝓘(ℝ, Z × F) 𝓘(ℝ, E) ∞ p →
    ∀ (T : Subgroup G) (TK : Subgroup K), TorusDefs.IsTorusValue TK →
    let U := (⊤ : Subgroup A).prod TK
    let tU := directionsValue (E := Z × F) U
    let t := directionsValue (E := E) T
    let d := LieGroups.groupHomDifferentialValue (E := Z × F) (F := E) p
    T.comap p = U → IsConnected (U : Set (A × K)) → ∀ hBij : Set.BijOn d tU t,
    let Λ : Set t := {x | expValue (E := E) x.val = 1}
    let Γ : Set U := {u | u.val ∈ p.ker}
    ∃ expLift : t → U,
      (∀ v : tU, (expLift ⟨d v.val, hBij.mapsTo v.property⟩).val =
        expValue (E := Z × F) v.val) ∧
      Function.Surjective expLift ∧ expLift ⁻¹' Γ = Λ ∧
      Subtype.val '' (expLift '' Λ) = (p.ker : Set (A × K))

end Specs.GeoEleven.D02.CoverPeriodImage
