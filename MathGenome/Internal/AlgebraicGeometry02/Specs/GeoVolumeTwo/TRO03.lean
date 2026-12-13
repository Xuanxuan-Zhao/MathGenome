import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Smooth.Basic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TRO02

noncomputable section
namespace GeoVolumeTwo.LineExample
open Toric Trop Newton
universe u
def A : M := ![1,0]
def B : M := ![0,1]
def poly (K : Type u) [Field K] : CoordLaurent K 2 := chi K A + chi K B + chi K (0 : M)

def tropical : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (v : RealVal K),
    (∃ x : Kˣ, unitValue v x ≠ 0) →
    closure (vector v '' {x : Fin 2 → Kˣ | (x 0 : K) + x 1 + 1 = 0}) = tieLocus v (poly K) ∧
    (∀ w : P, w ∈ tieLocus v (poly K) ↔
      (0 ≤ w 0 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ 0 ≤ w 1) ∨ (w 0 = w 1 ∧ w 0 ≤ 0)) ∧
    ∀ w ∈ tieLocus v (poly K), w ≠ 0 →
      ∃ a b, ends (active v (poly K) w) a b ∧ Plane.multiplicity v (poly K) w a (b-a) 1

def extension : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (i : k →+* K) (v : RealVal K),
      (∀ x : kˣ, v (i x) = 1) ∧ ∃ x : Kˣ, unitValue v x ≠ 0
end GeoVolumeTwo.LineExample

namespace GeoVolumeTwo.LineExample
open AlgebraicGeometry MvPolynomial CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (k : Type u) [Field k]
abbrev H := MvPolynomial (Fin 3) k
abbrev L := MvPolynomial (Fin 2) k
abbrev grading := homogeneousSubmodule (Fin 2) k
def restrictLine : H k →ₐ[k] L k := aeval ![X 0,X 1,-(X 0 + X 1)]
def linearForm : H k := X 0 + X 1 + X 2
def coordProduct : H k := X 0 * X 1 * X 2

/-- Coordinate ring presentation, saturation for the dense torus, and properness
of the resulting Proj over its degree-zero field. -/
def compactification : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    (∀ x y : kˣ, MvPolynomial.eval ![1,(x : k),(y : k)] (linearForm k) =
      (x : k) + y + 1) ∧
    (∀ n (p : H k), p.IsHomogeneous n → (restrictLine k p).IsHomogeneous n) ∧
    Function.Surjective (restrictLine k) ∧
    (∀ p : H k, restrictLine k p = 0 ↔ p ∈ Ideal.span {linearForm k}) ∧
    (∀ p : H k, ∀ n : ℕ, coordProduct k ^ n * p ∈ Ideal.span {linearForm k} ↔
      p ∈ Ideal.span {linearForm k}) ∧
    Function.Bijective (algebraMap k (grading k 0)) ∧
    IsProper (Proj.toSpecZero (grading k) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (grading k 0))))

/-- Normalize any one coordinate to 1. On the open where the last
coordinate is also invertible the target is (1,x,y), the source point
on the line is (1,t,-1-t), and the diagonal torus ratios are a,b. -/
def acts {S : Type u} [CommRing S] (x y a : S) (p : S × S) : Prop :=
  IsUnit a ∧ IsUnit p.2 ∧ IsUnit (-1-p.1) ∧ a*p.1 = x ∧ p.2*(-1-p.1) = y

open Polynomial in
def denom {R : Type u} [CommRing R] (x : R) : Polynomial R :=
  Polynomial.X * (Polynomial.X + Polynomial.C x)
abbrev chart {R : Type u} [CommRing R] (x : R) := Localization.Away (denom x)
def param {R : Type u} [CommRing R] (x : R) : chart x :=
  algebraMap (Polynomial R) (chart x) Polynomial.X

/-- Smooth affine presentation after arbitrary affine base change to
the chart. On S-points both descriptions project bijectively to the
same open in the a-line by the indicated regular coordinate. -/
def smoothAction : Prop :=
  ∀ {R : Type u} [CommRing R] (x y : R), IsUnit y →
    Algebra.Smooth R (chart x) ∧
    ∀ {S : Type u} [CommRing S] [Algebra R S] (a : S),
      let X' := algebraMap R S x
      let Y' := algebraMap R S y
      (∀ f : chart x →ₐ[R] S, f (param x) = a → IsUnit (a*(a+X'))) ∧
      (IsUnit (a*(a+X')) → ∃! f : chart x →ₐ[R] S, f (param x) = a) ∧
      (∀ p, acts X' Y' a p → IsUnit (a*(a+X'))) ∧
      (IsUnit (a*(a+X')) → ∃! p, acts X' Y' a p)

def orbits : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K],
    (∀ x y : K, 1+x+y = 0 → x ≠ 0 ∨ y ≠ 0) ∧
    (∀ y : K, 1+0+y = 0 ↔ y = -1) ∧
    (∀ dx : K, ∃ dy : K, dx+dy = 0) ∧
    (∀ x y : K, y ≠ 0 → ∃ a p, acts x y a p) ∧
    (∀ a t b : K, IsUnit a → IsUnit b → IsUnit (-1-t) →
      ∀ dx dy : K, ∃ da db dt : K, da*t + a*dt = dx ∧ db*(-1-t) - b*dt = dy)
end GeoVolumeTwo.LineExample

namespace GeoVolumeTwo.LineExample
universe u
abbrev Perm := Equiv.Perm (Fin 3)

/-- The open complementary to the three coordinate points, on local rings.
The permutation orders the coordinates as denominator, variable, unit. -/
def inOpen {S : Type u} [CommRing S] (p : Fin 3 → S) :=
  ∃ i j, i ≠ j ∧ IsUnit (p i) ∧ IsUnit (p j)

def ordered {S : Type u} [CommRing S] (σ : Perm) (p : Fin 3 → S)
    (c : Sˣ) (x y : S) := p ∘ σ = ![(c:S),c*x,c*y]

def charts : Prop :=
  (∀ {S : Type u} [CommRing S] [IsLocalRing S] (p : Fin 3 → S),
    (∃ i, IsUnit (p i)) → ∑ i, p i = 0 → inOpen p) ∧
  ∀ {S : Type u} [CommRing S] (p : Fin 3 → S),
    (inOpen p ↔ ∃ σ c x y, ordered σ p c x y ∧ IsUnit y) ∧
    ∀ (σ : Perm) (c : Sˣ) (x y : S), ordered σ p c x y →
      ((∑ i, p i) = 0 ↔ y = -1-x) ∧
      (∀ a b : Sˣ, ∃! g : Fin 3 → Sˣ, g 0 = 1 ∧
        g (σ 1) / g (σ 0) = a ∧ g (σ 2) / g (σ 0) = b) ∧
      ∀ g : Fin 3 → Sˣ, ordered σ (fun i => (g i : S)*p i) (g (σ 0)*c)
        (↑(g (σ 1) / g (σ 0)) * x) (↑(g (σ 2) / g (σ 0)) * y)
end GeoVolumeTwo.LineExample
