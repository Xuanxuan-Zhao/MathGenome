import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import Mathlib.Data.Finset.Card

open Function Set Filter

namespace Specs.YeChenExp.DenseOrbit

abbrev backwardOrbit_type := ℂ → ℂ → Set ℂ

/-- All points mapping to the target in finitely many steps, including time zero. -/
def backwardOrbit : backwardOrbit_type := fun c p =>
  ⋃ j : ℕ, (Exp.f c)^[j] ⁻¹' {p}

def backward_orbit_properties_type : Prop :=
  ∀ {c p : ℂ}, c ≠ 0 → Exp.Repelling c 1 p → p ∉ range (Exp.a c) →
    (backwardOrbit c p).Countable ∧ 0 ∉ backwardOrbit c p ∧
      backwardOrbit c p ⊆ Julia.J c ∧ closure (backwardOrbit c p) = Julia.J c

/-- The finite sets contain the fixed point and its indicated translate at each stage. -/
def backward_orbit_exhaustion_type : Prop :=
  ∀ {c p : ℂ}, c ≠ 0 → Exp.f c p = p →
    ∃ Z : ℕ → Finset ℂ, Monotone Z ∧
      (∀ n, p ∈ Z n ∧ p + 2 * Real.pi * Complex.I ∈ Z n ∧
        2 ≤ (Z n).card ∧ MapsTo (Exp.f c) (↑(Z n)) (↑(Z n))) ∧
      (⋃ n, (↑(Z n) : Set ℂ)) = backwardOrbit c p ∧
      (Julia.J c = univ → Dense (⋃ n, (↑(Z n) : Set ℂ)))

/-- A Julia disk contains a point whose orbit lands at the fixed point
but never returns to its initial point at a positive time. -/
def nonperiodic_preimage_in_disk_type : Prop :=
  ∀ {c p : ℂ}, c ≠ 0 → Exp.f c p = p →
    ∀ (w : ℂ) (r : ℝ), (Base.disk w r ∩ Julia.J c).Nonempty →
      ∃ x ∈ Base.disk w r, x ∈ backwardOrbit c p ∧
        ∀ n : ℕ, 0 < n → (Exp.f c)^[n] x ≠ x

/-- Even pointwise convergence to the identity on a Julia disk is impossible. -/
def no_identity_limit_on_julia_disk_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ (w : ℂ) (r : ℝ),
    (Base.disk w r ∩ Julia.J c).Nonempty →
    ∀ m : ℕ → ℕ, (∀ n, 0 < m n) →
      ¬ ∀ x ∈ Base.disk w r, Tendsto (fun n => (Exp.f c)^[m n] x) atTop (nhds x)

end Specs.YeChenExp.DenseOrbit
