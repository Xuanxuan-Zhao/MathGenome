import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GitWeights

noncomputable section
universe u
namespace GeoVolumeTwo.GitInterior
open Toric GitWeights MvPolynomial
variable {k M I A : Type u} [Field k] [AddCommGroup M] [CommRing A] [Algebra k A]

abbrev Point (M k : Type u) [AddCommGroup M] [Field k] := M →ₗ[ℤ] Additive kˣ

def moves (w : I → M) (x y : I → k) (t : Point M k) : Prop :=
  ∃ c : kˣ, ∀ i, y i = (c * (t (w i)).toMul : kˣ).val * x i

def inOrbit (w : I → M) (x y : I → k) := ∃ t, moves w x y t

/-- Projective Zariski closure in homogeneous coordinates. -/
def specializes (w : I → M) (x y : I → k) : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial I k), p.IsHomogeneous n →
    (∀ z, inOrbit w x z → eval z p = 0) → eval y p = 0

def closedIn (w : I → M) (x : I → k) (p : MvPolynomial I k) : Prop :=
  ∀ y, specializes w x y → eval y p ≠ 0 → inOrbit w x y

def finiteStab (w : I → M) (x : I → k) := Set.Finite {t | moves w x x t}

def stable (w : I → M) (q : MvPolynomial I k →ₐ[k] A) (x : I → k) : Prop :=
  finiteStab w x ∧ ∃ n : ℕ, 0 < n ∧ ∃ p : MvPolynomial I k,
    p.IsHomogeneous n ∧ fixed w q p ∧ eval x p ≠ 0 ∧ closedIn w x p

def inside (w : I → M) (x : I → k) : Prop :=
  letI := moduleTopology ℝ (RealSpace M)
  (0 : RealSpace M) ∈ interior (convexHull ℝ (active w x))

def facePoint (w : I → M) (x : I → k) (l : Character M) :=
  fun i => if l (w i) = 0 then x i else 0

def criterion : Prop :=
  ∀ {k M I A : Type u} [Field k] [IsAlgClosed k] [AddCommGroup M] [Fintype I]
    [CommRing A] [Algebra k A], IsLattice M → ∀ (w : I → M)
    (q : MvPolynomial I k →ₐ[k] A) (x : I → k), x ≠ 0 →
    (∀ z, inOrbit w x z → ∀ p, q p = 0 → eval z p = 0) →
    (stable w q x ↔ inside w x) ∧
    (inside w x → finiteStab w x ∧ ∃ d : I →₀ ℕ, 0 < d.degree ∧
      Finsupp.weight w d = 0 ∧ (∀ i, i ∈ d.support ↔ x i ≠ 0) ∧
      fixed w q (monomial d 1) ∧ eval x (monomial d 1) ≠ 0 ∧
      closedIn w x (monomial d 1)) ∧
    (semistable w q x → ¬ inside w x →
      ∃ l : Character M, l ≠ 0 ∧ (∀ i, x i ≠ 0 → 0 ≤ l (w i)) ∧
      let y := facePoint w x l
      y ≠ 0 ∧ specializes w x y ∧
      (∀ n p, IsHomogeneous p n → fixed w q p → eval y p = eval x p) ∧
      (((∀ i, x i ≠ 0 → l (w i) = 0) ∧ ¬ finiteStab w x) ∨ ¬ inOrbit w x y))
end GeoVolumeTwo.GitInterior
