import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.Submodule.Ker

namespace Specs.NotesR057.D05.U135

/-- R057-D05-135. Infinite coordinate constraints on finitely supported sequences. -/
def infiniteCoordinates : Prop :=
  ∀ (K : Type*) [Field K],
    let f : ℕ → Module.Dual K (ℕ →₀ K) := fun i => Finsupp.lapply i
    let g : Module.Dual K (ℕ →₀ K) := Finsupp.linearCombination K (fun _ : ℕ => (1 : K))
    (⨅ i, LinearMap.ker (f i)) = ⊥ ∧
    g ∉ Submodule.span K (Set.range f) ∧
    (∀ x : ℕ →₀ K, g x = ∑ i ∈ x.support, x i) ∧
    ∀ s : Finset ℕ, ∃ j ∉ s,
      (∀ i ∈ s, f i (Finsupp.single j 1) = 0) ∧ g (Finsupp.single j 1) = 1

end Specs.NotesR057.D05.U135
