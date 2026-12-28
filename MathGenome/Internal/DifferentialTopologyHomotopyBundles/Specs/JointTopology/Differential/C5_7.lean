import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCompressField

noncomputable section
namespace JointTopology.CompressData
open SmoothManifolds ModelData TangentData DifferentialData DoubleData
open scoped RealInnerProductSpace ContDiff


def compressionType : Prop :=
  ∀ {m : ℕ}, 2 ≤ m → ∀ {a : ModelKind} {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold m a M) (T : Manifold (m+m) .euclidean (Euclidean (m+m))),
    EmbeddedData.euclideanChart (m+m) ∈ T.smoothStructure.val →
    ∀ (f : M → Euclidean (m+m)), IsSmoothImmersion S T f → TripleFree f →
    (∀ x y, DoublePair f x y → TransverseDouble S T f x y) →
    ∀ α : M → Space (m+m), IsSmooth S T (fun x => WithLp.ofLp (α x)) →
    (∀ x, α x ≠ 0) →
    (∀ x (L : TangentSpace S x →ₗ[ℝ] TangentSpace T (f x)),
      IsDifferential S T f x L →
      ∀ D : TangentSpace T (f x) ≃ₗ[ℝ] Euclidean (m+m),
      IsChartCoordinates T (f x) (EmbeddedData.euclideanChart (m+m)) D →
      ∀ w, ⟪WithLp.toLp 2 (D (L w)), α x⟫ = 0) →
    ∀ U : Manifold (m+m-1) .euclidean (Euclidean (m+m-1)),
      EmbeddedData.euclideanChart (m+m-1) ∈ U.smoothStructure.val →
      ∃ g : M → Euclidean (m+m-1), IsSmoothImmersion S U g

end JointTopology.CompressData
