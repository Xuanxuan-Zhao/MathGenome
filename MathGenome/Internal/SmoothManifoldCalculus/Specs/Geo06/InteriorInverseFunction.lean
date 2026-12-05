import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiniteRegularityTangent
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary

/-! The interior inverse assertion of GEO-06 C06.01(a). -/
namespace Specs.Geo06.InteriorInverseFunction

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas)
open Specs.Geo06.ManifoldMaps (mixedManifoldContDiffAtValue)
open Specs.Geo06.IntrinsicBoundary (mixedManifoldInteriorValue)
open Set

universe u v

/-- The chart formulation permits both model kinds in each atlas. The two
interior chart witnesses express the interior hypotheses, and the Jacobian
in these charts represents the full differential at the given point. -/
def mixed_interior_inverseType : Prop :=
  ∀ {m n : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (MixedModelChartValue m M)} {B : Set (MixedModelChartValue n N)},
    IsMixedContDiffAtlas r A → IsMixedContDiffAtlas r B →
    ∀ (f : M → N), (∀ x, mixedManifoldContDiffAtValue r A B f x) →
    ∀ (p : M) (e : MixedModelChartValue m M) (d : MixedModelChartValue n N),
    e ∈ A → d ∈ B → p ∈ e.2.source → f p ∈ d.2.source →
    (e.2 p).val ∈ interior (modelSet m e.1) →
    (d.2 (f p)).val ∈ interior (modelSet n d.1) →
    Function.Bijective (chartDerivative e.2 d.2 f p) →
    ∃ h : OpenPartialHomeomorph M N,
      p ∈ h.source ∧ f p ∈ h.target ∧
      h.source ⊆ mixedManifoldInteriorValue A ∧
      h.target ⊆ mixedManifoldInteriorValue B ∧
      EqOn h f h.source ∧
      (∀ x ∈ h.source, mixedManifoldContDiffAtValue r A B f x) ∧
      (∀ y ∈ h.target, mixedManifoldContDiffAtValue r B A h.symm y)

/-- The same assertion for the canonical coordinate differential on the
finite-regularity tangent fibers of uniform-model atlases. -/
def interior_inverseType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
      (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B),
    let A' := (fun e => (⟨a, e⟩ : MixedModelChartValue m M)) '' A
    let B' := (fun d => (⟨b, d⟩ : MixedModelChartValue n N)) '' B
    ∀ (f : M → N), ManifoldContDiff r A B f →
    ∀ (p : M), p ∈ mixedManifoldInteriorValue A' → f p ∈ mixedManifoldInteriorValue B' →
    ∀ (S : FiberModel A p) (T : FiberModel B (f p)),
      letI := S.group; letI := S.module; letI := T.group; letI := T.module
      Function.Bijective (coordinateDifferential hA.1 hB.1 f p S T) →
      ∃ h : OpenPartialHomeomorph M N,
        p ∈ h.source ∧ f p ∈ h.target ∧
        h.source ⊆ mixedManifoldInteriorValue A' ∧
        h.target ⊆ mixedManifoldInteriorValue B' ∧
        EqOn h f h.source ∧
        ManifoldContDiffOn r A B f h.source ∧
        ManifoldContDiffOn r B A h.symm h.target

end Specs.Geo06.InteriorInverseFunction
