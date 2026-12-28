import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DTransversality

namespace JointTopology.TransverseContracts
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData
universe u

/-- P104-M04.06. Boundary transversality is vacuous off the intrinsic boundary.
The tangent identification uses the differential of the actual inclusion. -/
def preimageType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N}
    (R : Manifold k c s) (f : M → N),
    IsBoundaryless T → IsBoundaryless R → IsSmoothEmbedding R T Subtype.val →
    IsSmooth A T f → IsTransverse A T R f → IsBoundaryTransverse A T R f →
    (m < n - k → f ⁻¹' s = ∅) ∧
    ((f ⁻¹' s ∩ boundary A).Nonempty → 0 < m ∧ n - k ≤ m - 1) ∧
    ∃ P : Manifold (m - (n - k)) a (f ⁻¹' s),
      IsSmoothEmbedding P A Subtype.val ∧
      boundary P = Subtype.val ⁻¹' boundary A ∧
      ((f ⁻¹' s).Nonempty → k ≤ n ∧ n - k ≤ m ∧ (m - (n - k)) + (n - k) = m) ∧
      ∀ p : f ⁻¹' s,
      ∃ (L : TangentSpace A p.val →ₗ[ℝ] TangentSpace T (f p.val))
        (I : TangentSpace R ⟨f p.val, p.property⟩ →ₗ[ℝ] TangentSpace T (f p.val))
        (K : TangentSpace P p →ₗ[ℝ] TangentSpace A p.val),
        IsDifferential A T f p.val L ∧
        IsDifferential R T Subtype.val ⟨f p.val, p.property⟩ I ∧
        IsDifferential P A Subtype.val p K ∧
        Function.Injective K ∧ LinearMap.range K = (LinearMap.range I).comap L

/-- P104-M03.05 on a boundaryless domain. -/
def regularLevelType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) (f : M → N),
    IsBoundaryless A → IsBoundaryless T → IsSmooth A T f →
    ∀ y, MapClassData.IsRegularValue A T f y →
    (m < n → f ⁻¹' {y} = ∅) ∧
    ∃ P : Manifold (m - n) .euclidean (f ⁻¹' {y}),
      IsSmoothEmbedding P A Subtype.val ∧ IsBoundaryless P ∧
      ((f ⁻¹' {y}).Nonempty → (m - n) + n = m) ∧
      ∀ p : f ⁻¹' {y},
      ∃ (L : TangentSpace A p.val →ₗ[ℝ] TangentSpace T (f p.val))
        (K : TangentSpace P p →ₗ[ℝ] TangentSpace A p.val),
        IsDifferential A T f p.val L ∧ IsDifferential P A Subtype.val p K ∧
        Function.Injective K ∧ LinearMap.range K = LinearMap.ker L

end JointTopology.TransverseContracts
