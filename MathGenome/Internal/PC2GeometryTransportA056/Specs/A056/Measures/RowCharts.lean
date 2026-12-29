import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C02_AFFINE_PIECES
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData
import Mathlib.Analysis.InnerProductSpace.ProdL2

open Set Function
namespace A056.RowChartsSpec

def row_charts : Prop :=
  ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
  ∀ {U : Set (E n)} {f : E n → E k}, IsOpen U → LocallyLipschitzOn U f →
  ∀ {L : ℝ}, 1 < L →
  ∃ P : ℕ → Set (E n), (∀ i, MeasurableSet (P i)) ∧ Pairwise (Disjoint on P) ∧
    (⋃ i, P i) = (U ∩ {x | DifferentiableAt ℝ f x}) ∩
      {x | Surjective (fderiv ℝ f x)} ∧
    ∀ i, (P i).Nonempty →
    ∃ (σ : Fin (n-k) ↪ Fin n) (p : E n →L[ℝ] E (n-k))
      (T : E n ≃L[ℝ] EProd k (n-k)) (A : E n →L[ℝ] E k) (h : E n → E n),
      (∀ x j, p x j = x (σ j)) ∧ (∀ x, A x = (T x).ofLp.1) ∧ Surjective A ∧
      (∀ x, h x = T.symm (WithLp.toLp 2 (f x, p x))) ∧ (∀ x, f x = A (h x)) ∧
      (∀ x ∈ P i, DifferentiableAt ℝ h x ∧ Bijective (fderiv ℝ h x) ∧
        ∀ v, L⁻¹ * ‖v‖ ≤ ‖fderiv ℝ h x v‖ ∧ ‖fderiv ℝ h x v‖ ≤ L * ‖v‖) ∧
      ∀ x ∈ P i, ∀ y ∈ P i,
        L⁻¹ * ‖x-y‖ ≤ ‖h x - h y‖ ∧ ‖h x - h y‖ ≤ L * ‖x-y‖

end A056.RowChartsSpec
