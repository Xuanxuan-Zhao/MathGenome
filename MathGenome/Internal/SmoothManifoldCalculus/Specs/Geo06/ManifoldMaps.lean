import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothAtlases
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.SmoothMaps

/-! Coordinate smoothness, restriction, gluing, composition and diffeomorphisms
for the ordinary models of GEO-06 C01.04. -/
namespace Specs.Geo06.ManifoldMaps

set_option linter.checkUnivs false

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (chartToHalfSpace ModelTransitionContDiff
  IsMixedAtlas IsMixedContDiffAtlas)
open Set

universe u v w

abbrev LocalCoordinateExtensionType := Specs.SmoothManifolds.Foundations.SmoothMaps.LocalCoordinateExtensionType.{u}
def LocalCoordinateExtensionValue : LocalCoordinateExtensionType.{u} := @Specs.SmoothManifolds.Foundations.SmoothMaps.LocalCoordinateExtensionValue.{u}

abbrev ChartContDiffAtType := Specs.SmoothManifolds.Foundations.SmoothMaps.ChartContDiffAtType.{u,v}
def ChartContDiffAtValue : ChartContDiffAtType.{u,v} := @Specs.SmoothManifolds.Foundations.SmoothMaps.ChartContDiffAtValue.{u,v}

abbrev ManifoldContDiffAtType := Specs.SmoothManifolds.Foundations.SmoothMaps.ManifoldContDiffAtType.{u,v}
def ManifoldContDiffAtValue : ManifoldContDiffAtType.{u,v} := @Specs.SmoothManifolds.Foundations.SmoothMaps.ManifoldContDiffAtValue.{u,v}

abbrev ManifoldContDiffOnType := Specs.SmoothManifolds.Foundations.SmoothMaps.ManifoldContDiffOnType.{u,v}
def ManifoldContDiffOnValue : ManifoldContDiffOnType.{u,v} := @Specs.SmoothManifolds.Foundations.SmoothMaps.ManifoldContDiffOnValue.{u,v}

abbrev ManifoldContDiffType := Specs.SmoothManifolds.Foundations.SmoothMaps.ManifoldContDiffType.{u,v}
def ManifoldContDiffValue : ManifoldContDiffType.{u,v} := @Specs.SmoothManifolds.Foundations.SmoothMaps.ManifoldContDiffValue.{u,v}

abbrev LocalChartTestOnType := Specs.SmoothManifolds.Foundations.SmoothMaps.LocalChartTestOnType.{u,v}
def LocalChartTestOnValue : LocalChartTestOnType.{u,v} := @Specs.SmoothManifolds.Foundations.SmoothMaps.LocalChartTestOnValue.{u,v}

abbrev ContDiffDiffeomorphType := Specs.SmoothManifolds.Foundations.SmoothMaps.ContDiffDiffeomorphType.{u,v}
def ContDiffDiffeomorphValue : ContDiffDiffeomorphType.{u,v} := @Specs.SmoothManifolds.Foundations.SmoothMaps.ContDiffDiffeomorphValue.{u,v}

abbrev toHomeomorphType := Specs.SmoothManifolds.Foundations.SmoothMaps.toHomeomorphType.{u,v}
def toHomeomorphValue : toHomeomorphType.{u,v} := @Specs.SmoothManifolds.Foundations.SmoothMaps.toHomeomorphValue.{u,v}

abbrev openSubsetAtlasType := Specs.SmoothManifolds.Foundations.SmoothMaps.openSubsetAtlasType.{u}
noncomputable def openSubsetAtlasValue : openSubsetAtlasType.{u} := @Specs.SmoothManifolds.Foundations.SmoothMaps.openSubsetAtlasValue.{u}

abbrev transportAtlasType := Specs.SmoothManifolds.Foundations.SmoothMaps.transportAtlasType.{u,v}
def transportAtlasValue : transportAtlasType.{u,v} := @Specs.SmoothManifolds.Foundations.SmoothMaps.transportAtlasValue.{u,v}

abbrev chartContDiffAt_iff_modelExtensionType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.chartContDiffAt_iff_modelExtensionType.{u,v}
abbrev manifoldContDiffAt_iff_oneChartType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.manifoldContDiffAt_iff_oneChartType.{u,v}
abbrev manifoldContDiffOn_iff_localChartTestType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.manifoldContDiffOn_iff_localChartTestType.{u,v}
abbrev manifoldContDiff_maximalExtension_iffType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.manifoldContDiff_maximalExtension_iffType.{u,v}
abbrev manifoldContDiffOn_glueType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.manifoldContDiffOn_glueType.{u,v,w}
abbrev manifoldContDiffOn_of_local_eqType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.manifoldContDiffOn_of_local_eqType.{u,v}
abbrev manifoldContDiff_compType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.manifoldContDiff_compType.{u,v,w}
abbrev manifoldContDiffOn_compType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.manifoldContDiffOn_compType.{u,v,w}
abbrev manifoldContDiff_idType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.manifoldContDiff_idType.{u}
abbrev manifoldContDiff_restrict_openType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.manifoldContDiff_restrict_openType.{u,v}
abbrev exists_unique_manifoldContDiff_gluingType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.exists_unique_manifoldContDiff_gluingType.{u,v,w}
abbrev transportAtlas_isContDiffAtlasType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.transportAtlas_isContDiffAtlasType.{u,v}
abbrev transportAtlas_mapsType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.transportAtlas_mapsType.{u,v}
abbrev diffeomorph_transport_chartsType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.diffeomorph_transport_chartsType.{u,v}
abbrev contDiffDiffeomorph_transportAtlasType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.contDiffDiffeomorph_transportAtlasType.{u,v}

/-- The supplementary example on the real line in P1-04, following M01.05. -/
abbrev cubic_smooth_bijectionType :=
  Specs.SmoothManifolds.Foundations.SmoothMaps.cubic_smooth_bijectionType

section Mixed
variable {n m : ℕ} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]

/-- The all-chart test when the model kind can vary from chart to chart. -/
def mixedManifoldContDiffAtValue (r : ℕ∞) (A : Set (MixedModelChartValue n M))
    (B : Set (MixedModelChartValue m N)) (f : M → N) (x : M) : Prop :=
  ContinuousAt f x ∧ ∀ e ∈ A, ∀ d ∈ B,
    x ∈ e.2.source → f x ∈ d.2.source → ChartContDiffAt r e.2 d.2 f x

def mixedManifoldContDiffAtType := type_of% @mixedManifoldContDiffAtValue

/-- The coordinate test is preserved under the actual chart conversion, for
each source and target atlas and for every map germ. -/
def mixedManifoldContDiffAt_iff_halfSpaceType :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞) (A : Set (MixedModelChartValue n M)) (B : Set (MixedModelChartValue m N))
    (e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace))
    (d : OpenPartialHomeomorph (ModelSpace m .euclidean) (ModelSpace m .halfSpace)),
    e.source = univ → ModelTransitionContDiff r e →
    d.source = univ → ModelTransitionContDiff r d →
    ∀ (f : M → N) (x : M),
      mixedManifoldContDiffAtValue r A B f x ↔
        ManifoldContDiffAt r (chartToHalfSpace e '' A) (chartToHalfSpace d '' B) f x

/-- For mixed atlases as well, one pair of original charts on an actual open
neighborhood suffices. -/
def mixedManifoldContDiffOn_iff_localChartTestType :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞) (A : Set (MixedModelChartValue n M)) (B : Set (MixedModelChartValue m N)),
    Specs.Geo06.SmoothAtlases.IsMixedContDiffAtlas r A →
    Specs.Geo06.SmoothAtlases.IsMixedContDiffAtlas r B →
    ∀ (f : M → N) (s : Set M) (_hs : IsOpen s) (_hf : ContinuousOn f s),
      (∀ x ∈ s, mixedManifoldContDiffAtValue r A B f x) ↔
        ∀ x ∈ s, ∃ e ∈ A, ∃ d ∈ B, ∃ V : Set M,
          IsOpen V ∧ x ∈ V ∧ V ⊆ e.2.source ∧ MapsTo f V d.2.source ∧
            ∀ y ∈ V, ChartContDiffAt r e.2 d.2 f y

/-- Restrict each mixed chart to the open subspace, preserving its model kind. -/
def mixedOpenSubsetAtlasType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
  Set (MixedModelChartValue n M) → (s : Set M) → IsOpen s → Set (MixedModelChartValue n s)

noncomputable def mixedOpenSubsetAtlasValue : mixedOpenSubsetAtlasType.{u} :=
  fun {_} {_} _ A s hs =>
    {e | ∃ hne : Nonempty s, ∃ d ∈ A, e = ⟨d.1, d.2.subtypeRestr (s := ⟨s, hs⟩) hne⟩}

def mixedManifoldContDiff_restrict_openType :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞) (A : Set (MixedModelChartValue n M)) (B : Set (MixedModelChartValue m N))
    (f : M → N) (s : Set M) (hs : IsOpen s),
      (∀ x ∈ s, mixedManifoldContDiffAtValue r A B f x) ↔
        ∀ x : s, mixedManifoldContDiffAtValue r (mixedOpenSubsetAtlasValue A s hs) B
          (fun y : s => f y.val) x

end Mixed

def mixedManifoldContDiff_idType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (r : ℕ∞) (A : Set (MixedModelChartValue n M)),
    IsMixedContDiffAtlas r A → ∀ x : M, mixedManifoldContDiffAtValue r A A id x

def mixedManifoldContDiffOn_compType :=
  ∀ {n m l : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (r : ℕ∞) (A : Set (MixedModelChartValue n M)) (B : Set (MixedModelChartValue m N))
    (C : Set (MixedModelChartValue l P)),
    IsMixedAtlas B →
    ∀ (f : M → N) (g : N → P) (s : Set M) (t : Set N),
      MapsTo f s t →
      (∀ x ∈ s, mixedManifoldContDiffAtValue r A B f x) →
      (∀ y ∈ t, mixedManifoldContDiffAtValue r B C g y) →
      ∀ x ∈ s, mixedManifoldContDiffAtValue r A C (g ∘ f) x

def exists_unique_mixedManifoldContDiff_gluingType :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞) (A : Set (MixedModelChartValue n M)) (B : Set (MixedModelChartValue m N))
    {ι : Type w} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (_hcover : ∀ x : M, ∃ i, x ∈ U i) (F : ∀ i, U i → N),
    (∀ i j (x : M) (hi : x ∈ U i) (hj : x ∈ U j), F i ⟨x, hi⟩ = F j ⟨x, hj⟩) →
    (∀ i (x : U i), mixedManifoldContDiffAtValue r (mixedOpenSubsetAtlasValue A (U i) (hU i))
      B (F i) x) →
    ∃! f : M → N, (∀ x, mixedManifoldContDiffAtValue r A B f x) ∧ Continuous f ∧
      ∀ i (x : M) (hx : x ∈ U i), f x = F i ⟨x, hx⟩

end Specs.Geo06.ManifoldMaps
