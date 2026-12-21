import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.FormIntegrals
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DeRhamAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarProbability

open MeasureTheory Set
open scoped ContDiff Manifold

namespace Specs.GeoEleven.FormAverage

open Specs.GeoEleven.Forms Specs.GeoEleven.FormIntegrals Specs.GeoEleven.DeRhamAlgebra
open Specs.AN06.Groups.Haar (compactHaar_expected)

noncomputable section

variable {E F H G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [T2Space G] [SecondCountableTopology G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SecondCountableTopology M]
  [MulAction G M] (I : ModelWithCorners ℝ F H) [IsManifold I ∞ M]
  [ContMDiffSMul 𝓘(ℝ, E) I ∞ G M]


/-- Normalized Haar average in the alternating cotangent fiber at each base point. -/
def averageValue {q : ℕ} (α : FormValue (M := M) I q ℝ) : FormValue (M := M) I q ℝ :=
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  integralFormValue I (compactHaar_expected G)
    (fun g : G => pullbackValue I I (fun x : M => g • x) α)

set_option linter.checkUnivs false in
def averageType := type_of% @averageValue

/-- The linear chain retraction has the specified Haar integral as its underlying map. -/
structure ChainProjection (C : Construction I (actionMaps (M := M) G)) where
  project : ∀ q, C.full.forms q →ₗ[ℝ] C.invariant.forms q
  project_eq : ∀ q (α : C.full.forms q), (project q α).val = averageValue (E := E) (G := G) I α.val
  chain : ∀ q (α : C.full.forms q), project (q + 1) (C.full.d q α) =
    C.invariant.d q (project q α)
  retract : ∀ q (α : C.invariant.forms q), project q (C.inclusion.forms q α) = α
  idempotent : ∀ q (α : C.full.forms q),
    C.inclusion.forms q (project q (C.inclusion.forms q (project q α))) =
      C.inclusion.forms q (project q α)

/-- Averaging on a smooth manifold without boundary. No connectedness of the
group and no compactness of the acted-on manifold are needed. -/
def exists_chainProjectionType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [T2Space G] [CompactSpace G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    {I : ModelWithCorners ℝ F H} [IsManifold I ∞ M] [I.Boundaryless]
    [ContMDiffSMul 𝓘(ℝ, E) I ∞ G M],
    ∀ C : Construction I (actionMaps (M := M) G), Nonempty (ChainProjection (E := E) I C)

/-- Averaging in the ambient smoothness convention, including ordinary boundary
charts. The joint action is smooth in the product manifold's charts. -/
def exists_chainProjection_ambientType : Prop :=
  ∀ {E F H G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [T2Space G] [CompactSpace G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    {I : ModelWithCorners ℝ F H},
    _root_.GeoEleven.HasAmbientSmoothAtlas I M →
    _root_.GeoEleven.AmbientSmooth (𝓘(ℝ, E).prod I) I (fun p : G × M => p.1 • p.2) →
    ∀ C : Construction I (actionMaps (M := M) G), Nonempty (ChainProjection (E := E) I C)

end
end Specs.GeoEleven.FormAverage
