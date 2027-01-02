import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.Instances.Real.Lemmas

namespace Specs.PC2D1.TOP01

/-- TOP-01, Lemma 2.9. Subfamilies are indexed by the original indices. -/
def generalPosition : Prop :=
  ∀ {N : ℕ} (_ : 1 ≤ N) {ι : Type*} [Finite ι] (O : ι → Set (Fin N → ℝ)),
    (∀ i, IsOpen (O i)) → (∀ i, (O i).Nonempty) →
    ∃ v : ι → Fin N → ℝ, (∀ i, v i ∈ O i) ∧
      (∀ s : Finset ι, s.card ≤ N → LinearIndepOn ℝ v (s : Set ι)) ∧
      (∀ s : Finset ι, s.card ≤ N + 1 → AffineIndepOn ℝ v (s : Set ι))

end Specs.PC2D1.TOP01
