import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiniteRegularityTangent
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary

/-! The boundary inverse assertion of GEO-06 C06.01(c). -/
namespace Specs.Geo06.BoundaryInverseFunction

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas)
open Specs.Geo06.ManifoldMaps (mixedManifoldContDiffAtValue)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue)
open Set Filter
open scoped Topology

universe u v

/-- Boundary local inversion for ordinary atlases allowing both kinds of chart.
The ambient chart derivative acts on the full tangent coordinates, including
the normal coordinate. The inverse is defined on an open target neighborhood. -/
def mixed_boundary_inverseType : Prop :=
  ∀ {n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (MixedModelChartValue n M)} {B : Set (MixedModelChartValue n N)},
    IsMixedContDiffAtlas r A → IsMixedContDiffAtlas r B →
    ∀ (f : M → N), (∀ x, mixedManifoldContDiffAtValue r A B f x) →
    ∀ (p : M), p ∈ mixedIntrinsicBoundaryValue A → f p ∈ mixedIntrinsicBoundaryValue B →
    (∀ᶠ x in 𝓝 p, x ∈ mixedIntrinsicBoundaryValue A → f x ∈ mixedIntrinsicBoundaryValue B) →
    ∀ (e : MixedModelChartValue n M) (d : MixedModelChartValue n N),
    e ∈ A → d ∈ B → p ∈ e.2.source → f p ∈ d.2.source →
    Function.Bijective (chartDerivative e.2 d.2 f p) →
    ∃ h : OpenPartialHomeomorph M N,
      p ∈ h.source ∧ f p ∈ h.target ∧ EqOn h f h.source ∧
      (∀ x ∈ h.source, mixedManifoldContDiffAtValue r A B f x) ∧
      (∀ y ∈ h.target, mixedManifoldContDiffAtValue r B A h.symm y)

/-- Boundary local inversion expressed using the canonical differential on
the finite-regularity tangent fibers of uniform-model atlases. -/
def boundary_inverseType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (ModelChart n a M)} {B : Set (ModelChart n b N)}
      (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B),
    let A' := (fun e => (⟨a, e⟩ : MixedModelChartValue n M)) '' A
    let B' := (fun d => (⟨b, d⟩ : MixedModelChartValue n N)) '' B
    ∀ (f : M → N), ManifoldContDiff r A B f →
    ∀ (p : M), p ∈ mixedIntrinsicBoundaryValue A' → f p ∈ mixedIntrinsicBoundaryValue B' →
    (∀ᶠ x in 𝓝 p, x ∈ mixedIntrinsicBoundaryValue A' → f x ∈ mixedIntrinsicBoundaryValue B') →
    ∀ (S : FiberModel A p) (T : FiberModel B (f p)),
      letI := S.group; letI := S.module; letI := T.group; letI := T.module
      Function.Bijective (coordinateDifferential hA.1 hB.1 f p S T) →
      ∃ h : OpenPartialHomeomorph M N,
        p ∈ h.source ∧ f p ∈ h.target ∧ EqOn h f h.source ∧
        ManifoldContDiffOn r A B f h.source ∧
        ManifoldContDiffOn r B A h.symm h.target

end Specs.Geo06.BoundaryInverseFunction
