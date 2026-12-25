import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! The additive comparison used in GEO13-D01-A06. Page index `r`
denotes the cohomological page of length `r + 2`. -/

open scoped TensorProduct

universe u v

namespace JointGeometry.ComparisonPages

variable (k : Type u) [Field k]

def length (r : ℕ) : ℤ := (r : ℤ) + 2

/-- A first-quadrant spectral sequence from page two. The surjective map on
cycles presents the next term as the quotient by incoming boundaries. -/
structure Pages where
  term : ℕ → ℤ → ℤ → ModuleCat.{v} k
  zeroOutside : ∀ r p q, p < 0 ∨ q < 0 → Subsingleton (term r p q)
  d : ∀ r p q a b, term r p q →ₗ[k] term r a b
  shape : ∀ r p q a b, (a ≠ p + length r ∨ b ≠ q + 1 - length r) →
    d r p q a b = 0
  next : ∀ r p q,
    LinearMap.ker (d r p q (p + length r) (q + 1 - length r)) →ₗ[k] term (r+1) p q
  next_surjective : ∀ r p q, Function.Surjective (next r p q)
  boundary_is_cycle : ∀ r p q (y : term r (p - length r) (q - 1 + length r)),
    d r p q (p + length r) (q + 1 - length r)
      (d r (p - length r) (q - 1 + length r) p q y) = 0
  next_eq_zero : ∀ r p q x, next r p q x = 0 ↔
    ∃ y : term r (p - length r) (q - 1 + length r),
      d r (p - length r) (q - 1 + length r) p q y = x.val

variable {k}

namespace Pages

abbrev outgoing (E : Pages.{u,v} k) (r : ℕ) (p q : ℤ) :=
  E.d r p q (p + length r) (q + 1 - length r)

abbrev incoming (E : Pages.{u,v} k) (r : ℕ) (p q : ℤ) :=
  E.d r (p - length r) (q - 1 + length r) p q

abbrev Cycles (E : Pages.{u,v} k) (r : ℕ) (p q : ℤ) :=
  LinearMap.ker (E.outgoing r p q)

end Pages

/-- An additive comparison over the coefficient field, compatible with the
differentials and with the quotient description of the next page. -/
structure Comparison (E F : Pages.{u,v} k) where
  app : ∀ r p q, E.term r p q →ₗ[k] F.term r p q
  comm : ∀ r p q a b (x : E.term r p q),
    F.d r p q a b (app r p q x) = app r a b (E.d r p q a b x)
  next_comm : ∀ r p q (x : E.Cycles r p q) (y : F.Cycles r p q),
    app r p q x.val = y.val → F.next r p q y = app (r+1) p q (E.next r p q x)

namespace Comparison

variable {E F : Pages.{u,v} k} (f : Comparison E F)

/-- The comparison on the stable page is invertible bidegree by bidegree.
The condition uses sufficiently late pages, which canonically stabilize
in each bidegree by the first-quadrant differential bounds. -/
def LimitIsomorphism : Prop :=
  ∀ p q : ℤ, ∃ s : ℕ, ∀ r : ℕ, s ≤ r → Function.Bijective (f.app r p q)

/-- The page-two identifications with the tensor of the base row and fiber
column, with the comparison identified with the tensor of their maps. -/
structure TensorDescription where
  source : ∀ p q : ℤ, 0 ≤ p → 0 ≤ q →
    (E.term 0 p 0 ⊗[k] E.term 0 0 q) ≃ₗ[k] E.term 0 p q
  target : ∀ p q : ℤ, 0 ≤ p → 0 ≤ q →
    (F.term 0 p 0 ⊗[k] F.term 0 0 q) ≃ₗ[k] F.term 0 p q
  comm : ∀ p q hp hq x,
    f.app 0 p q (source p q hp hq x) =
      target p q hp hq (TensorProduct.map (f.app 0 p 0) (f.app 0 0 q) x)

end Comparison

namespace Specs

/-- In the tensor-product comparison, a fiber-column isomorphism on page
two and an isomorphism on the stable page imply a base-row isomorphism on
page two. -/
def BaseRow : Prop :=
  ∀ {k : Type u} [Field k] {E F : Pages.{u,v} k} (f : Comparison E F),
    f.TensorDescription →
    (∀ q : ℤ, 0 ≤ q → Function.Bijective (f.app 0 0 q)) →
    f.LimitIsomorphism →
    ∀ p : ℤ, 0 ≤ p → Function.Bijective (f.app 0 p 0)

end Specs
end JointGeometry.ComparisonPages
