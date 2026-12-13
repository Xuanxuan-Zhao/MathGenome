import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupOfIdeal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SignQuotient
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open GeoVolumeTwo.SignQuotient MvPolynomial
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.FranciaIndex
variable {k : Type u} [Field k]

abbrev DivPoint (k : Type u) [Field k] :=
  {p : PrimeSpectrum (invRing k) // p.asIdeal.height = 1}

/-- Local ideal equation for the rational function a/b at the prime p.
The positive and negative orders are moved to opposite sides. -/
def localOrder (p : DivPoint k) (a b : invRing k) (n : ℤ) : Prop :=
  let I := p.val.asIdeal
  let f := algebraMap (invRing k) (Localization.AtPrime I)
  Ideal.span {f a} * I.map f ^ (-n).toNat = Ideal.span {f b} * I.map f ^ n.toNat

/-- A local divisor can be extended by zero on the missing primes.
We give a single rational equation even on the whole affine chart. -/
def doublePrincipal : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∀ D : DivPoint k →₀ ℤ, ∃ a b : invRing k, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ p, localOrder p a b (2 * D p)

/-- Restrict to any set of prime divisors, in particular those through
a given point or meeting a chosen open. -/
def localDoublePrincipal : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∀ (S : DivPoint k → Prop) (D : Subtype S →₀ ℤ), ∃ a b : invRing k,
      a ≠ 0 ∧ b ≠ 0 ∧ ∀ p : Subtype S, localOrder p.val a b (2 * D p)

/-- On the i-th chart use slot i for the fibre and the remaining slots for
the affine coordinates on the projective plane. -/
def dir (i j : Fin 3) : P k := if j = i then 1 else X j
def blow (k : Type u) [Field k] (i : Fin 3) : P k →ₐ[k] P k :=
  aeval fun j => X i * dir i j
def fibreSign (k : Type u) [Field k] (i : Fin 3) : P k →ₐ[k] P k :=
  aeval fun j => if j = i then -X i else X j
def quotient (k : Type u) [Field k] (i : Fin 3) : P k →ₐ[k] P k :=
  aeval fun j => if j = i then X i ^ 2 else X j

/-- Universal presentation of the affine blowup algebra by the ratios.
No saturation is needed since the pivot is regular in this polynomial ring. -/
def BlowChart (k : Type u) [Field k] (i : Fin 3) : Prop :=
  blow k i (X i) ≠ 0 ∧ (∀ j, blow k i (X j) = blow k i (X i) * dir i j) ∧
  ∀ (B : Type u) [CommRing B] [Algebra k B] (x : P k →ₐ[k] B) (r : Fin 3 → B),
    r i = 1 → (∀ j, x (X j) = x (X i) * r j) →
    ∃! g : P k →ₐ[k] B, g.comp (blow k i) = x ∧ ∀ j, g (dir i j) = r j

/-- Clutching for O(-n). On the overlap r_j is invertible, the new
direction is r/r_j and the new fibre coordinate is r_j^n times the old. -/
def changeChart {B : Type u} [CommRing B] [Algebra k B]
    (n : ℕ) (i j : Fin 3) (g h : P k →ₐ[k] B) : Prop :=
  IsUnit (g (dir i j)) ∧ (∀ l, h (dir j l) * g (dir i j) = g (dir i l)) ∧
    h (X j) = g (dir i j) ^ n * g (X i)

def bundle : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ π : Fin 3 → invRing k →ₐ[k] P k,
      (∀ i, BlowChart k i ∧
        (fibreSign k i).comp (blow k i) = (blow k i).comp (sign k) ∧
        Function.Injective (quotient k i) ∧
        (∀ a, ∃ b c, a = quotient k i b + quotient k i c * X i) ∧
        (∀ a, fibreSign k i a = a ↔ ∃ b, quotient k i b = a) ∧
        (quotient k i).comp (π i) = (blow k i).comp (invRing k).val ∧
        (∀ j l, π i (quad k j l) = X i * dir i j * dir i l) ∧
        (∀ (B : Type u) [CommRing B] [Algebra k B] (x : invRing k →ₐ[k] B),
          IsUnit (x (sq k i)) → ∃! g : P k →ₐ[k] B, g.comp (π i) = x)) ∧
      ∀ (B : Type u) [CommRing B] [Algebra k B] (i j : Fin 3) (g : P k →ₐ[k] B),
        IsUnit (g (dir i j)) →
        (∃! h, changeChart 1 i j g h) ∧ (∃! h, changeChart 2 i j g h) ∧
        (∀ h, changeChart 1 i j g h → g.comp (blow k i) = h.comp (blow k j) ∧
          changeChart 2 i j (g.comp (quotient k i)) (h.comp (quotient k j))) ∧
        (∀ h, changeChart 2 i j g h → g.comp (π i) = h.comp (π j))

def jac (f : P k →ₐ[k] P k) : P k :=
  Matrix.det (Matrix.of fun a b : Fin 3 => pderiv b (f (X a)))

/-- The standard volume squared is sign-invariant. Its coefficient c in
the downstairs coordinate frame is determined by pullback along the
finite cover. The discrepancy is half the order of c at the zero section. -/
def discrepancy : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    jac (sign k) ^ 2 = 1 ∧
    (∀ p : DivPoint k, ∃ i, sq k i ∉ p.val.asIdeal ∧ SquareRootChart k i) ∧
    ∀ i : Fin 3,
      jac (blow k i) = X i ^ 2 ∧ jac (quotient k i) = 2 * X i ∧
      (∃! c : P k, quotient k i c * jac (quotient k i) ^ 2 = jac (blow k i) ^ 2) ∧
      ∀ c : P k, quotient k i c * jac (quotient k i) ^ 2 = jac (blow k i) ^ 2 →
        (∃ u : P k, IsUnit u ∧ c = u * X i) ∧
        ∀ n : ℕ, (∃ u : P k, IsUnit u ∧ c = u * X i ^ n) → (n : ℚ) / 2 = 1 / 2

/-- One rational bicanonical section on the original quotient, namely
(dq₀₀ ∧ dq₀₁ ∧ dq₀₂)² / (4 q₀₀³), with q_ab = x_a x_b.
The equality of coefficients is cleared of denominators. Each height-one
point has a coordinate open D(q_ii) where this section is a frame. -/
def frame : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    ∃ π : Fin 3 → invRing k →ₐ[k] P k,
      (∀ i j l, π i (quad k j l) = X i * dir i j * dir i l) ∧
      (∀ i, (quotient k i).comp (π i) = (blow k i).comp (invRing k).val) ∧
      (∀ p : DivPoint k, ∃ i, sq k i ∉ p.val.asIdeal ∧
        ∀ (B : Type u) [CommRing B] [Algebra k B] (x : invRing k →ₐ[k] B),
          IsUnit (x (sq k i)) → ∃! g : P k →ₐ[k] B, g.comp (π i) = x) ∧
      ∀ i, let d := 4 * π i (sq k 0) ^ 3
           let w := jac (aeval fun j => π i (quad k 0 j))
           d ≠ 0 ∧ ∃ c : P k, c * d = w ^ 2 ∧
             quotient k i c * jac (quotient k i) ^ 2 = jac (blow k i) ^ 2 ∧
             IsUnit (algebraMap _ (Localization.Away (π i (sq k i))) c)

open Specs.SchemeFoundations.BlowupOfIdeal

/-- Compare the polynomial chart above with the actual affine Rees chart
for the ideal generated by the three coordinates. -/
def rees : Prop :=
  ∀ (k : Type u) [Field k] (i : Fin 3),
    let I : Ideal (P k) := Ideal.span (Set.range X)
    let L := Localization.Away (X i : P k)
    ∃ g : P k →ₐ[k] L, Function.Injective g ∧
      (∀ a, g (blow k i a) = algebraMap (P k) L a) ∧
      (∀ j, g (dir i j) = IsLocalization.mk' L (X j : P k)
        (⟨X i, Submonoid.mem_powers _⟩ : Submonoid.powers (X i : P k))) ∧
      ∀ a, a ∈ g.range ↔ a ∈ chartAlgebra I (X i)
end Specs.GeoVolumeTwo.FranciaIndex
