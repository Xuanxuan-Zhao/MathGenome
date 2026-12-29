import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Algebra.Group.Basic

namespace FourVolumes.AN05

open TopologicalSpace

/-- The difference operator and the projections from compatible tuples.
Only the additive group and complete metrizability of the Fréchet spaces are needed. -/
def DenseInverseSpec : Prop :=
  ∀ (X : ℕ → Type*) [∀ i, AddCommGroup (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, IsTopologicalAddGroup (X i)] [∀ i, IsCompletelyMetrizableSpace (X i)]
    (r : ∀ i, X (i+1) → X i), (∀ i, Continuous (r i)) → (∀ i, DenseRange (r i)) →
    Function.Surjective (fun b : ∀ i, X i => fun i => b i - r i (b (i+1))) ∧
    ∀ j, DenseRange (fun b : {b : ∀ i, X i // ∀ i, b i = r i (b (i+1))} => b.val j)

end FourVolumes.AN05
