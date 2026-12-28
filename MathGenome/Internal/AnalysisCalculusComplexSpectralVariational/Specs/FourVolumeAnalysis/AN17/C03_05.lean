import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

universe u

namespace Specs.FourVolumeAnalysis.AN17

def polarDecomposition : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : Set H) (_ : IsClosed K) (_ : Convex ℝ K) (_ : (0 : H) ∈ K)
    (_ : ∀ t : ℝ, 0 ≤ t → ∀ k ∈ K, t • k ∈ K),
    let polar := fun S : Set H => {q : H | ∀ k ∈ S, inner ℝ q k ≤ 0}
    let decomposes := fun z p q : H =>
      z = p + q ∧ p ∈ K ∧ q ∈ polar K ∧ inner ℝ p q = 0
    let nearest := fun (S : Set H) (z p : H) =>
      p ∈ S ∧ ∀ v ∈ S, ‖z - p‖ ≤ ‖z - v‖
    (∀ z : H, ∃! w : H × H, decomposes z w.1 w.2) ∧
    (∀ z p q : H, decomposes z p q → nearest K z p ∧ nearest (polar K) z q) ∧
    polar (polar K) = K

end Specs.FourVolumeAnalysis.AN17
