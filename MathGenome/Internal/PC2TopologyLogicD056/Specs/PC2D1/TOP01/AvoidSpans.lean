import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.GDelta.Basic

namespace Specs.PC2D1.TOP01

def smallLinearSpan : Prop :=
  ∀ {N : ℕ} (_ : 1 ≤ N) {ι : Type*} (v : ι → Fin N → ℝ) (s : Finset ι),
    s.card ≤ N - 1 →
    let L := Submodule.span ℝ (v '' (s : Set ι))
    Module.finrank ℝ L ≤ s.card ∧ L ≠ ⊤ ∧
      IsClosed (L : Set (Fin N → ℝ)) ∧ IsNowhereDense (L : Set (Fin N → ℝ))

def smallAffineSpan : Prop :=
  ∀ {N : ℕ} {ι : Type*} (v : ι → Fin N → ℝ) (s : Finset ι),
    s.Nonempty → s.card ≤ N →
    let A := affineSpan ℝ (v '' (s : Set ι))
    Module.finrank ℝ A.direction ≤ s.card - 1 ∧ A ≠ ⊤ ∧
      IsClosed (A : Set (Fin N → ℝ)) ∧ IsNowhereDense (A : Set (Fin N → ℝ))

def avoidSpans : Prop :=
  ∀ {N : ℕ} (_ : 1 ≤ N) {ι : Type*} [Finite ι] (v : ι → Fin N → ℝ)
    (O : Set (Fin N → ℝ)), IsOpen O → O.Nonempty →
    ∃ x ∈ O, x ≠ 0 ∧
      (∀ s : Finset ι, s.card ≤ N - 1 → x ∉ Submodule.span ℝ (v '' (s : Set ι))) ∧
      (∀ s : Finset ι, s.Nonempty → s.card ≤ N → x ∉ affineSpan ℝ (v '' (s : Set ι)))

end Specs.PC2D1.TOP01
