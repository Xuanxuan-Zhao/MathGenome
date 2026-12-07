import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Exact.Basic

/-! The graded finite free resolution in COH07-GRADED. -/

noncomputable section

universe u v

namespace Specs.SchemeFoundations.GradedPolynomialFreeResolution

abbrev PolynomialRing (k : Type u) [Field k] (n : ℕ) :=
  MvPolynomial (Fin (n + 1)) k

/-- An internal integer grading, described by the projections onto its
summands. The orthogonality and finite sum conditions give a direct sum,
and multiplication by a polynomial of degree `a` shifts degrees by `a`. -/
structure Grading {k : Type u} [Field k] {n : ℕ}
    (M : Type v) [AddCommGroup M] [Module (PolynomialRing k n) M] where
  proj : ℤ → M →+ M
  orthogonal : ∀ (d e : ℤ) (x : M), proj d (proj e x) = if d = e then proj e x else 0
  sum_proj : ∀ x : M, ∃ s : Finset ℤ, ∑ d ∈ s, proj d x = x
  proj_smul : ∀ (a : ℕ) (p : PolynomialRing k n), p.IsHomogeneous a →
    ∀ (d : ℤ) (x : M), proj d (p • x) = p • proj (d - a) x

/-- The degree-`d` projection on the finite direct sum of shifted copies
of the standard polynomial ring. The `j`-th unit vector has degree `s j`. -/
def shiftedProject {k : Type u} [Field k] {n r : ℕ}
    (s : Fin r → ℤ) (d : ℤ) (f : Fin r → PolynomialRing k n) :
    Fin r → PolynomialRing k n :=
  fun j => if 0 ≤ d - s j then MvPolynomial.homogeneousComponent (d - s j).toNat (f j) else 0

/-- A resolution with explicit free terms and shifts. The augmentation and
differentials preserve the degree projections, so the exactness equations
also hold on the individual homogeneous summands. -/
def HasGradedFreeResolution {k : Type u} [Field k] {n : ℕ}
    {M : Type v} [AddCommGroup M] [Module (PolynomialRing k n) M]
    (g : Grading (k := k) (n := n) M) (length : ℕ) : Prop :=
  ∃ (rank : ℕ → ℕ) (shift : ∀ i, Fin (rank i) → ℤ)
    (ε : (Fin (rank 0) → PolynomialRing k n) →ₗ[PolynomialRing k n] M)
    (d : ∀ i, (Fin (rank (i + 1)) → PolynomialRing k n) →ₗ[PolynomialRing k n]
      (Fin (rank i) → PolynomialRing k n)),
    (∀ i, length < i → rank i = 0) ∧
    Function.Surjective ε ∧
    Function.Exact (d 0) ε ∧
    (∀ i, Function.Exact (d (i + 1)) (d i)) ∧
    (∀ a x, ε (shiftedProject (shift 0) a x) = g.proj a (ε x)) ∧
    (∀ i a x, d i (shiftedProject (shift (i + 1)) a x) = shiftedProject (shift i) a (d i x))

def gradedFreeResolutionType : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ)
    (M : Type v) [AddCommGroup M] [Module (PolynomialRing k n) M]
    [Module.Finite (PolynomialRing k n) M] (g : Grading (k := k) (n := n) M),
    HasGradedFreeResolution g (n + 1)

end Specs.SchemeFoundations.GradedPolynomialFreeResolution
