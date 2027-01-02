import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

noncomputable section
namespace IndexGeometry.AN10.D03.Gibbs
open Matrix
open scoped ComplexOrder
universe u

abbrev Mat (n : Type u) := Matrix n n ℂ
abbrev Density (n : Type u) [Fintype n] := {a : Mat n // a.PosDef ∧ a.trace = 1}

variable {n : Type u} [Fintype n] [DecidableEq n] (a : Density n)

def lam := a.property.1.isHermitian.eigenvalues
def frame := Unitary.conjStarAlgAut ℂ (Mat n) a.property.1.isHermitian.eigenvectorUnitary
def P (z : ℂ) : Mat n := frame a (diagonal fun i => (lam a i : ℂ) ^ z)
def omega := P a (1/2)
def hs (X Y : Mat n) := trace (star X * Y)
def D (z : ℂ) (X : Mat n) := P a z * X * P a (-z)
def E (i j : n) := frame a (single i j 1)
def S (X : Mat n) := star (X * P a (-(1/2))) * omega a
def U (t : ℝ) := P a (Complex.I * t)
def sigma (t : ℝ) (x : Mat n) := D a (Complex.I * t) x
def cocycle (b : Density n) (t : ℝ) := U b t * star (U a t)

-- Finite-dimensional GNS in matrix coordinates with the Hilbert-Schmidt form.
def Spec.gns : Prop := ∀ (n : Type u) [Fintype n] [DecidableEq n] (a : Density n),
  (∀ X : Mat n, 0 ≤ hs X X ∧ (hs X X = 0 ↔ X = 0)) ∧
  (omega a).PosDef ∧ omega a * omega a = a.val ∧ hs (omega a) (omega a) = 1 ∧
  Function.Bijective (fun x : Mat n => x * omega a) ∧
  (∀ x y : Mat n, hs (x * omega a) (y * omega a) = trace (a.val * (star x * y))) ∧
  (∀ x X Y : Mat n, hs (x * X) Y = hs X (star x * Y)) ∧
  ∀ x y : Mat n, x * (y * omega a) = (x * y) * omega a

-- The adjoint graph test for S* S, polar decomposition with J = star,
-- and spectral calculus in the matrix units of the eigenbasis.
def Spec.modular : Prop := ∀ (n : Type u) [Fintype n] [DecidableEq n] (a : Density n),
  (∀ x : Mat n, S a (x * omega a) = star x * omega a) ∧
  (∀ X Y, (∀ Z, hs (S a X) (S a Z) = hs Z Y) ↔ Y = a.val * X * a.val⁻¹) ∧
  (∀ X, D a 1 X = a.val * X * a.val⁻¹) ∧
  (∀ X Y : Mat n, hs (star X) (star Y) = hs Y X) ∧
  (∀ X, 0 ≤ hs X (D a (1/2) X)) ∧
  (∀ X, D a (1/2) (D a (1/2) X) = D a 1 X) ∧
  (∀ X, S a X = star (D a (1/2) X)) ∧
  (∀ i j, 0 < lam a i / lam a j) ∧
  (∀ z i j, D a z (E a i j) = (((lam a i / lam a j : ℝ) : ℂ) ^ z) • E a i j) ∧
  (∀ z X i j, (frame a).symm (D a z X) i j =
    (((lam a i / lam a j : ℝ) : ℂ) ^ z) * (frame a).symm X i j) ∧
  ∀ (t : ℝ) (x X : Mat n), D a (Complex.I*t) (x * D a (-(Complex.I*t)) X) =
    (U a t * x * U a (-t)) * X

def Spec.change : Prop := ∀ (n : Type u) [Fintype n] [DecidableEq n] (a b : Density n),
  (∀ t, U a t ∈ unitary (Mat n)) ∧
  (∀ t x, sigma a t x = U a t * x * U a (-t)) ∧
  (∀ t, cocycle a b t = U b t * U a (-t)) ∧
  (∀ t, cocycle a b t ∈ unitary (Mat n)) ∧
  (∀ s t, cocycle a b (s+t) = cocycle a b s * sigma a s (cocycle a b t)) ∧
  ∀ t x, sigma b t x = cocycle a b t * sigma a t x * star (cocycle a b t)

end IndexGeometry.AN10.D03.Gibbs
