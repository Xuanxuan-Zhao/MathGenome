import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BorelRemainders

open Set Function
namespace A056.AffinePiecesSpec

/-- Empty entries allow finite partitions, including the empty partition. -/
def affine_pieces : Prop :=
  ∀ {d q : ℕ} {U : Set (E d)} {f : E d → E q}, IsOpen U → LocallyLipschitzOn U f →
  ∀ {S : Set (E d)}, MeasurableSet S → S ⊆ U ∩ {x | DifferentiableAt ℝ f x} →
  ∀ {ι : Type} (A : ι → E d →L[ℝ] E q) (ε : ι → ℝ), (∀ i, 0 < ε i) →
  (∀ x ∈ S, ∃ i, ‖fderiv ℝ f x - A i‖ < ε i / 2) →
  ∃ P : ℕ → Set (E d), (∀ n, MeasurableSet (P n)) ∧ Pairwise (Disjoint on P) ∧
    (⋃ n, P n) = S ∧ ∀ n, (P n).Nonempty → ∃ i,
      (∀ x ∈ P n, ‖fderiv ℝ f x - A i‖ ≤ ε i) ∧
      ∀ x ∈ P n, ∀ y ∈ P n, ‖f x - f y - A i (x - y)‖ ≤ ε i * ‖x - y‖

def full_rank_pieces : Prop :=
  ∀ {d q : ℕ} {U : Set (E d)} {f : E d → E q}, IsOpen U → LocallyLipschitzOn U f →
  ∀ {L : ℝ}, 1 < L →
  ∃ P : ℕ → Set (E d), (∀ n, MeasurableSet (P n)) ∧ Pairwise (Disjoint on P) ∧
    (⋃ n, P n) = (U ∩ {x | DifferentiableAt ℝ f x}) ∩
      {x | Function.Injective (fderiv ℝ f x)} ∧
    ∀ n, (P n).Nonempty → ∃ A : E d →L[ℝ] E q, Function.Injective A ∧
      (∀ x ∈ P n, ∀ v, L⁻¹ * ‖A v‖ ≤ ‖fderiv ℝ f x v‖ ∧ ‖fderiv ℝ f x v‖ ≤ L * ‖A v‖) ∧
      ∀ x ∈ P n, ∀ y ∈ P n,
        L⁻¹ * ‖A (x-y)‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ L * ‖A (x-y)‖

end A056.AffinePiecesSpec
