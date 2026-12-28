import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHessian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace JointTopology.Contracts
open SmoothManifolds ModelData MorseData MeasureTheory Set
universe u

/-- TOP02-3.4. Spanning is witnessed by a subfamily whose differentials
in a common chart are the entire coordinate dual basis. -/
def finitePerturbationsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (K U : Set M), IsCompact K → IsOpen U → K ⊆ U →
    U ⊆ (boundary S)ᶜ →
    ∃ (l : ℕ) (h : Fin l → M → ℝ) (V : Set M),
      (K = ∅ → l = 0 ∧ V = ∅) ∧
      (∀ i, IsSmoothReal S (h i) ∧ IsCompact (tsupport (h i)) ∧ tsupport (h i) ⊆ U) ∧
      IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      (∀ p ∈ V, ∃ (c : ModelChart n a M) (e : Fin n ↪ Fin l),
        c ∈ S.smoothStructure.val ∧ p ∈ c.source ∧
        ∀ j, ∃ f, IsChartExtension S (h (e j)) p c f ∧
          ∀ v, fderiv ℝ f (c p).val v = v j) ∧
      ∀ g : M → ℝ, IsSmoothReal S g →
        ∀ᵐ ξ : Euclidean l ∂volume, ∀ p ∈ V,
          let f := fun x => g x + ∑ i, ξ i * h i x
          IsCritical S f p → IsNondegenerateCritical S f p

end JointTopology.Contracts
