import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.FormIndex
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace Specs.Geo0702.Index.InertiaCrossing

open Filter
open scoped Topology
open FormIndex (index radical)

universe u

/-- A negative-definite crossing of the radical gives the one-sided index jump.
The time set allows one-sided derivatives and conclusions at an endpoint. -/
def CrossingType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : ℝ → LinearMap.BilinForm ℝ V) (D : LinearMap.BilinForm ℝ V)
    (s : Set ℝ) (t₀ : ℝ), t₀ ∈ s →
    (∀ t ∈ s, (Q t).IsSymm) →
    (∀ x y, ContDiffOn ℝ 1 (fun t => Q t x y) s) →
    (∀ x y, HasDerivWithinAt (fun t => Q t x y) (D x y) s t₀) →
    (∀ x ∈ radical (Q t₀), x ≠ 0 → D x x < 0) →
    ∀ᶠ t in 𝓝[s] t₀,
      (t ≠ t₀ → radical (Q t) = ⊥) ∧
      (t < t₀ → index (Q t) = index (Q t₀)) ∧
      (t₀ < t → index (Q t) = index (Q t₀) + (Module.finrank ℝ (radical (Q t₀)) : ℕ∞))

end Specs.Geo0702.Index.InertiaCrossing
