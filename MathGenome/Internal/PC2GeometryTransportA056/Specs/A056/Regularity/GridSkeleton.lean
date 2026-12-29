import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMaps

noncomputable section
open MeasureTheory
namespace A056.GridSkeleton.Spec

def slabs {N : ℕ} (δ η : ℝ) (v : E N) (m : ℤ) (K : Set (E N)) : Prop :=
  ∀ x ∈ K, ∃ s : Finset (Fin N), (s.card : ℤ) ≤ m ∧
    ∀ i, i ∉ s → ∀ j : ℤ, η * δ < |x i - (v i + j * δ)|

def support : Prop :=
  ∀ {N : ℕ} {m : ℤ} (A : PolyhedralChain N m) {δ : ℝ}, 0 < δ →
    ∀ᵐ v ∂gridLaw N δ, ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, gridWidthOK η → η < η₀ →
      slabs δ η v m (currentSupport A.val) ∧
      slabs δ η v (m-1) (currentSupport (currentBoundary A.val)) ∧
      ∃ S : AmbientCurrent N m, IsPushLimit A.val (gridCompression δ η v) S ∧
        currentSupport S ⊆ gridSkeleton N δ m ∧
        currentSupport (currentBoundary S) ⊆ gridSkeleton N δ (m-1)

end A056.GridSkeleton.Spec
