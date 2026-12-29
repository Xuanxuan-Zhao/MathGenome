import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegerFlatMetric

noncomputable section
open TopologicalSpace
namespace A056.CubicalRigidity

def center {N k : ℕ} (δ : ℝ) (z : Fin N → ℤ) (a : Fin k ↪ Fin N) : E N :=
  WithLp.toLp 2 fun i => gridVertex δ z i + if i ∈ Set.range a then δ / 2 else 0

namespace Spec

def rigidity : Prop :=
  ∀ {N k : ℕ} {δ : ℝ}, 0 < δ → k ≤ N → ∀ A : PolyhedralChain N k,
    currentSupport A.val ⊆ gridSkeleton N δ k →
    currentSupport (currentBoundary A.val) ⊆ gridSkeleton N δ ((k : ℤ)-1) →
    IsCubical δ A

def vertices : Prop :=
  ∀ {N : ℕ} {δ : ℝ}, 0 < δ → ∀ A : PolyhedralChain N 0,
    currentSupport A.val ⊆ gridSkeleton N δ 0 →
    IsCubical δ A ∧ currentBoundary A.val = 0

def tests : Prop :=
  ∀ {N k : ℕ} {δ : ℝ}, 0 < δ → ∀ (z : Fin N → ℤ) (a : Fin k ↪ Fin N)
    (r : ℝ), 0 < r → ∃ α : TestForm (⊤ : Opens (E N)) k,
      tsupport α ⊆ Metric.ball (center δ z a) r ∧ gridFaceCurrent δ z k a α = 1 ∧
      ∀ (w : Fin N → ℤ) (b : Fin k ↪ Fin N), gridFace δ w b ≠ gridFace δ z a →
        Disjoint (tsupport α) (gridFace δ w b) ∧ gridFaceCurrent δ w k b α = 0

def stabilization : Prop :=
  ∀ {N k : ℕ} {δ : ℝ}, 0 < δ → k ≤ N → ∀ {K : Set (E N)}, IsChainBox K →
    ∀ A : ℕ → PolyhedralChain N k, (∀ i, IsCubical δ (A i)) →
    (∀ i, currentSupport (A i).val ⊆ K) →
    (∀ ε : ℝ, 0 < ε → ∃ l : ℕ, ∀ i ≥ l, ∀ j ≥ l,
      (polyhedralFlat (A i - A j)).toReal < ε) →
    ∃ l : ℕ, ∀ i ≥ l, A i = A l

end Spec
end A056.CubicalRigidity
