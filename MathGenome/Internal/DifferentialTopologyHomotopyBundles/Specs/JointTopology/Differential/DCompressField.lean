import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DProperDouble
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.EmbeddedComparison
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace JointTopology.CompressData
open SmoothManifolds ModelData TangentData DifferentialData DoubleData
open scoped RealInnerProductSpace ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def fieldType : Prop :=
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
    let β := fun x => ‖α x‖⁻¹ • α x
    (∀ x, ‖β x‖ = 1) ∧
    ∃ (v : Space (m+m)) (X : Space (m+m) → Space (m+m))
      (K : Set (Space (m+m))) (c B : ℝ),
      ‖v‖ = 1 ∧ (∀ x, v ≠ -β x) ∧
      (∀ x y, DoublePair f x y → v ∉ Submodule.span ℝ {β x, β y}) ∧
      ContDiff ℝ ∞ X ∧ IsCompact K ∧ (∀ z, z ∉ K → X z = v) ∧
      0 < c ∧ (∀ z, c ≤ ⟪X z, v⟫) ∧ (∀ z, ‖X z‖ ≤ B) ∧
      ∀ x, 0 < ⟪X (WithLp.toLp 2 (f x)), β x⟫
end JointTopology.CompressData
