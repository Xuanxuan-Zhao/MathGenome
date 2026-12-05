import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary

/-! GEO-06 C01.04. Diffeomorphisms of ordinary real manifolds preserve
the intrinsic boundary and the manifold interior at every regularity r ≥ 1. -/

namespace Specs.Geo06.DiffeomorphismsPreserveBoundary

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas)
open Specs.Geo06.ManifoldMaps (ContDiffDiffeomorphValue mixedManifoldContDiffAtValue)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue mixedManifoldInteriorValue)


/-- Both charts in either atlas may use either ordinary model. -/
def mixedDiffeomorph_boundary_iffType.{u,v} : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {r : ℕ∞}, 1 ≤ r →
    ∀ {A : Set (MixedModelChartValue n M)} {B : Set (MixedModelChartValue m N)},
      IsMixedContDiffAtlas r A → IsMixedContDiffAtlas r B →
      ∀ (e : M ≃ N),
        (∀ p, mixedManifoldContDiffAtValue r A B e p) →
        (∀ q, mixedManifoldContDiffAtValue r B A e.symm q) →
        ∀ p, e p ∈ mixedIntrinsicBoundaryValue B ↔ p ∈ mixedIntrinsicBoundaryValue A

def mixedDiffeomorph_interior_iffType.{u,v} : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {r : ℕ∞}, 1 ≤ r →
    ∀ {A : Set (MixedModelChartValue n M)} {B : Set (MixedModelChartValue m N)},
      IsMixedContDiffAtlas r A → IsMixedContDiffAtlas r B →
      ∀ (e : M ≃ N),
        (∀ p, mixedManifoldContDiffAtValue r A B e p) →
        (∀ q, mixedManifoldContDiffAtValue r B A e.symm q) →
        ∀ p, e p ∈ mixedManifoldInteriorValue B ↔ p ∈ mixedManifoldInteriorValue A

/-- The same assertion for the canonical diffeomorphism structure on uniform
atlases, whose boundary is obtained by tagging each chart with its model kind. -/
def diffeomorph_boundary_iffType.{u,v} : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞}, 1 ≤ r →
    ∀ {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
      IsContDiffAtlas r A → IsContDiffAtlas r B →
      ∀ (e : ContDiffDiffeomorphValue r A B) (p : M),
        e.toEquiv p ∈ mixedIntrinsicBoundaryValue ((fun d => ⟨b, d⟩) '' B) ↔
          p ∈ mixedIntrinsicBoundaryValue ((fun c => ⟨a, c⟩) '' A)

def diffeomorph_interior_iffType.{u,v} : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {r : ℕ∞}, 1 ≤ r →
    ∀ {A : Set (ModelChart n a M)} {B : Set (ModelChart m b N)},
      IsContDiffAtlas r A → IsContDiffAtlas r B →
      ∀ (e : ContDiffDiffeomorphValue r A B) (p : M),
        e.toEquiv p ∈ mixedManifoldInteriorValue ((fun d => ⟨b, d⟩) '' B) ↔
          p ∈ mixedManifoldInteriorValue ((fun c => ⟨a, c⟩) '' A)

end Specs.Geo06.DiffeomorphismsPreserveBoundary
