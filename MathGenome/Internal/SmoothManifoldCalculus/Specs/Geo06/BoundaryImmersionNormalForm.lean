import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiniteRegularityTangent
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary

/-! The boundary-to-interior immersion normal form, GEO-06 C06.01(b). -/

namespace Specs.Geo06.BoundaryImmersionNormalForm

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.FiniteRegularityTangent (coordinateDifferential)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue mixedManifoldInteriorValue)
open Specs.Geo06.ManifoldMaps (mixedManifoldContDiffAtValue)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas)
open Set

universe u v

/-- An open neighborhood in the source manifold carries the original relative
half-space coordinates. The target chart changes the ambient interior
coordinates by a two-sided C^r map. -/
def HasBoundaryImmersionCoordinates {m n : ℕ} {a b : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞) (f : M → N) (p : M) (e : ModelChart m a M) (d : ModelChart n b N) : Prop :=
  m ≤ n ∧ 0 < m ∧ a = .halfSpace ∧
  ∃ c : OpenPartialHomeomorph N (Euclidean m × Euclidean (n - m)),
    f p ∈ c.source ∧
    c.source ⊆ {y | y ∈ d.source ∧ (d y).val ∈ interior (modelSet n b)} ∧
    ∃ h : OpenPartialHomeomorph (Euclidean n) (Euclidean m × Euclidean (n - m)),
      ContDiffOn ℝ r h h.source ∧ ContDiffOn ℝ r h.symm h.target ∧
      (∀ y ∈ c.source, (d y).val ∈ h.source ∧ c y = h (d y).val) ∧
      (∀ z ∈ c.target, h.symm z = (d (c.symm z)).val) ∧
      ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ e.source ∧
        ∀ x ∈ V, f x ∈ c.source ∧ c (f x) = ((e x).val, 0)

/-- The atlas may contain both ordinary model kinds. The face and interior
conditions are expressed by their chart witnesses, and the ambient chart
Jacobian acts on the full coordinate tangent space. -/
def mixed_boundary_immersionType : Prop :=
  ∀ {m n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (MixedModelChartValue m M)} {B : Set (MixedModelChartValue n N)},
    IsMixedContDiffAtlas r A → IsMixedContDiffAtlas r B →
    ∀ (f : M → N), (∀ x, mixedManifoldContDiffAtValue r A B f x) →
    ∀ (p : M) (e : MixedModelChartValue m M) (d : MixedModelChartValue n N),
    e ∈ A → d ∈ B → p ∈ e.2.source → f p ∈ d.2.source →
    (e.2 p).val ∈ modelFace m e.1 →
    (d.2 (f p)).val ∈ interior (modelSet n d.1) →
    Function.Injective (chartDerivative e.2 d.2 f p) →
    HasBoundaryImmersionCoordinates r f p e.2 d.2

/-- The same assertion in uniform atlases, expressed with the canonical
differential on the full finite-regularity tangent fibers. -/
def boundary_immersionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)}
      (hA : IsContDiffAtlas r A) (hB : IsContDiffAtlas r B),
    let A' := (fun e => (⟨a, e⟩ : MixedModelChartValue m M)) '' A
    let B' := (fun d => (⟨b, d⟩ : MixedModelChartValue n N)) '' B
    ∀ (f : M → N), ManifoldContDiff r A B f →
    ∀ (p : M), p ∈ mixedIntrinsicBoundaryValue A' → f p ∈ mixedManifoldInteriorValue B' →
    ∀ (S : FiberModel A p) (T : FiberModel B (f p)),
      letI := S.group; letI := S.module; letI := T.group; letI := T.module
      Function.Injective (coordinateDifferential hA.1 hB.1 f p S T) →
      ∃ e ∈ A, ∃ d ∈ B, p ∈ e.source ∧ f p ∈ d.source ∧
        (e p).val ∈ modelFace m a ∧ (d (f p)).val ∈ interior (modelSet n b) ∧
        HasBoundaryImmersionCoordinates r f p e d

end Specs.Geo06.BoundaryImmersionNormalForm
