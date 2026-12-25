import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card

open Filter Metric Polynomial Topology

namespace JointGeometry.RootMatchingSpecs

universe u

/-- Every prescribed positive-radius disk about a distinct complex root is hit
simultaneously near the base point. The parameter space may be a subtype of
a finite real coordinate space. Nonzero degree-zero fibers are allowed. -/
def DiskPersistence : Prop :=
  ∀ {A : Type u} [TopologicalSpace A] (p : A → Polynomial ℝ) (d : ℕ),
    (∀ x, p x ≠ 0) → (∀ x, (p x).natDegree = d) →
    (∀ n, Continuous fun x => (p x).coeff n) →
    ∀ (x₀ : A) (radius : (p x₀).rootSet ℂ → ℝ),
    (∀ z, 0 < radius z) →
    ∀ᶠ x in 𝓝 x₀, ∀ z : (p x₀).rootSet ℂ, ∃ w : (p x).rootSet ℂ,
      dist (w : ℂ) (z : ℂ) < radius z

/-- For separated disks, constant distinct count gives a bijection with
exactly one root in each disk. Disks avoiding the real axis at nonreal
centers make this bijection preserve the real locus in both directions. -/
def ComplexDiskMatching : Prop :=
  ∀ {A : Type u} [TopologicalSpace A] (p : A → Polynomial ℝ) (d : ℕ),
    (∀ x, p x ≠ 0) → (∀ x, (p x).natDegree = d) →
    (∀ n, Continuous fun x => (p x).coeff n) →
    ∀ (x₀ : A), (∀ x, ((p x).rootSet ℂ).ncard = ((p x₀).rootSet ℂ).ncard) →
    ∀ (radius : (p x₀).rootSet ℂ → ℝ), (∀ z, 0 < radius z) →
    (∀ z v : (p x₀).rootSet ℂ, z ≠ v →
      Disjoint (ball (z : ℂ) (radius z)) (ball (v : ℂ) (radius v))) →
    (∀ z : (p x₀).rootSet ℂ, (z : ℂ).im ≠ 0 →
      ∀ t : ℝ, (t : ℂ) ∉ ball (z : ℂ) (radius z)) →
    ∀ᶠ x in 𝓝 x₀, ∃ e : (p x₀).rootSet ℂ ≃ (p x).rootSet ℂ,
      (∀ z, dist (e z : ℂ) (z : ℂ) < radius z) ∧
      (∀ (z : (p x₀).rootSet ℂ) (w : (p x).rootSet ℂ), dist (w : ℂ) (z : ℂ) < radius z → w = e z) ∧
      ∀ z, (e z : ℂ).im = 0 ↔ (z : ℂ).im = 0

/-- The nearby increasing lists of distinct real roots agree to arbitrary
precision, expressed by a pointwise-close order isomorphism. -/
def OrderedRealMatching : Prop :=
  ∀ {A : Type u} [TopologicalSpace A] (p : A → Polynomial ℝ) (d : ℕ),
    (∀ x, p x ≠ 0) → (∀ x, (p x).natDegree = d) →
    (∀ n, Continuous fun x => (p x).coeff n) →
    ∀ (x₀ : A), (∀ x, ((p x).rootSet ℂ).ncard = ((p x₀).rootSet ℂ).ncard) →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x in 𝓝 x₀, ∃ e : (p x₀).rootSet ℝ ≃o (p x).rootSet ℝ,
      ∀ t, dist (e t : ℝ) (t : ℝ) < ε

end JointGeometry.RootMatchingSpecs
