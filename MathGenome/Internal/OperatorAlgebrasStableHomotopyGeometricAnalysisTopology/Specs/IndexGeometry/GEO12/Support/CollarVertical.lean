import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CollarTransport
noncomputable section
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.MapClassData
open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData SmoothManifolds.TangentData
open Specs.Geo06.TubularParametrizations Set Filter
open scoped Classical

open IndexGeometry.GEO12.Support.CollarTransport
namespace IndexGeometry.GEO12.Support.CollarVertical

def correctedVerticalType : Prop :=
  ∀ {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} [CompactSpace s] (S : SmoothManifold n a s) (T : SmoothManifold m b Y)
    (D : SmoothCollar S) (B : SmoothCollar T)
    (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S),
    IsSmoothEmbedding S T Subtype.val →
    (∀ p t, (D.toHomeomorph (p,t)).val.val =
      (B.toHomeomorph (⟨p.val.val, show p.val ∈ Subtype.val ⁻¹' intrinsicBoundary T from
        h.symm ▸ p.property⟩,t)).val) →
    n < m → (intrinsicBoundary S).Nonempty →
    ∀ α : CollarTime → CollarTime, (∀ t, α t ≤ t) → (∀ t, 2/3 ≤ t.val → α t = t) →
    ∀ r : s → s, ManifoldSmooth S.smoothStructure.val S.smoothStructure.val r →
    (∀ x, x ∉ D.neighborhood → r x = x) →
    (∀ p t, r (D.toHomeomorph (p,t)).val = (D.toHomeomorph (p,α t)).val) →
    ∀ F : Y → Y, (∀ y ∈ B.neighborhood,
      ManifoldSmoothAt T.smoothStructure.val T.smoothStructure.val F y) →
    (∀ q t, F (B.toHomeomorph (q,t)).val = (B.toHomeomorph (q,α t)).val) →
    ∀ N : NormalBundle S T Subtype.val,
    letI := normalTopology N
    ∀ P : ∀ x, NormalFiber N x ≃ₗ[ℝ] NormalFiber N (r x),
    Induces D r F N P →
    ∀ u : s → ℝ, (∀ x, x ∉ D.neighborhood → u x = 0) →
    (∀ p t, u (D.toHomeomorph (p,t)).val = t.val - (α t).val) →
    ∀ H : ℝ → Y → Y, (∀ y, H 0 y = y) →
    (∀ q (t : CollarTime) (d : ℝ) (hd : t.val + d ∈ Ico (0:ℝ) 1),
      H d (B.toHomeomorph (q,t)).val = (B.toHomeomorph (q,⟨_,hd⟩)).val) →
    ∀ (τ : NormalizedTube N) (x : s) (v : NormalFiber N x),
    ∃ w, CurveRepresentsDerivation T x.val .twoSided
      (fun a : ℝ => H (u x) (τ.tube.map ⟨r x,a • P x v⟩)) w ∧ normalProjection N x w = v

end IndexGeometry.GEO12.Support.CollarVertical
