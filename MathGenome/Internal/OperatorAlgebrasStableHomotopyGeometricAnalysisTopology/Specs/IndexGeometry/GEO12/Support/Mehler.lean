import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace IndexGeometry.GEO12.Mehler
open Filter Topology MeasureTheory
abbrev X (m : ℕ) := Fin (2*m) → ℝ
abbrev V (m : ℕ) := Fin (2*m) → ℂ
abbrev E (m : ℕ) := ExteriorAlgebra ℂ (V m)
abbrev S (m : ℕ) := Subalgebra.center ℝ (E m)
abbrev Mat (m r : ℕ) := Matrix (Fin r) (Fin r) (S m)
abbrev Spatial (m : ℕ) := Mat m (2*m)
variable {m r : ℕ}

def Two (a : S m) : Prop := a.val ∈ ⋀[ℂ]^2 (V m)

def series (k : ℕ) {B : Type} [Ring B] [Algebra ℝ B] (z : B) :=
  ∑ j ∈ Finset.range (k+1), ((j.factorial : ℝ)⁻¹) • z^j

def sinhc (R : Spatial m) (t : ℝ) : Spatial m :=
  ∑ j ∈ Finset.range (m+1), (((2*j+1).factorial : ℝ)⁻¹) • ((t/2) • R)^(2*j)

def ch (R : Spatial m) (t : ℝ) : Spatial m :=
  ∑ j ∈ Finset.range (m+1), (((2*j).factorial : ℝ)⁻¹) • ((t/2) • R)^(2*j)

def ratio (R : Spatial m) (t : ℝ) : Spatial m :=
  ∑ j ∈ Finset.range (m+1), (1 - sinhc R t)^j

def A (R : Spatial m) (t : ℝ) : Spatial m :=
  t⁻¹ • (ch R t * ratio R t)

def root (R : Spatial m) (t : ℝ) : S m :=
  1 + (fun y : S m => (1/2 : ℝ) • ((ratio R t).det - 1 - y^2))^[m] 0

def pref (m : ℕ) (t : ℝ) := ((4 * Real.pi * t)^m)⁻¹

def q (R : Spatial m) (t : ℝ) : S m := pref m t • root R t

def twist (F : Mat m r) (t : ℝ) := series m ((-t) • F)

def quadratic (B : Spatial m) (x : X m) : S m :=
  ∑ i, ∑ j, (x i * x j) • B i j

def gaussian (R : Spatial m) (t : ℝ) (x : X m) : S m :=
  Real.exp (-(∑ i, x i ^ 2) / (4*t)) •
    series m ((-1/4 : ℝ) • quadratic (A R t - t⁻¹ • (1 : Spatial m)) x)

def kernel (R : Spatial m) (F : Mat m r) (t : ℝ) (x : X m) : Mat m r :=
  (q R t * gaussian R t x) • twist F t

/-- Differentiate every real coordinate in the finite coefficient space. -/
def D {B : Type} [AddCommGroup B] [Module ℝ B] (f : ℝ → B) (t : ℝ) (b : B) : Prop :=
  ∀ l : B →ₗ[ℝ] ℝ, HasDerivAt (fun s => l (f s)) (l b) t

def connection (R : Spatial m) (i : Fin (2*m)) (x : X m) : S m :=
  ∑ j, (x j / 4) • R i j

def Cov (R : Spatial m) (i : Fin (2*m)) (f g : X m → Mat m r) : Prop :=
  ∀ x, D (fun s => f (x + s • Pi.single i (1 : ℝ))) 0
    (g x + connection R i x • f x)

def Heat (R : Spatial m) (F : Mat m r) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ u v : Fin (2*m) → X m → Mat m r,
    (∀ i, Cov R i (kernel R F t) (u i) ∧ Cov R i (u i) (v i)) ∧
    ∀ x, D (fun s => kernel R F s x) t ((∑ i, v i x) - F * kernel R F t x)

def Pole (R : Spatial m) (F : Mat m r) : Prop :=
  ∀ (l : Mat m r →ₗ[ℝ] ℝ) (φ : X m → ℝ), Continuous φ → HasCompactSupport φ →
    Tendsto (fun t => ∫ x, φ x * l (kernel R F t x)) (𝓝[>] 0) (𝓝 (φ 0 * l 1))

def Evolution (R : Spatial m) : Prop :=
  ∀ t : ℝ, 0 < t →
    D (A R) t ((1/4 : ℝ) • R^2 - (A R t)^2) ∧
    D (q R) t ((-1/2 : ℝ) • ((A R t).trace * q R t))

def Diagonal (R : Spatial m) (F : Mat m r) : Prop :=
  ∀ t : ℝ, 0 < t →
    kernel R F t 0 = pref m t • (root R t • twist F t)

def Formula (R : Spatial m) : Prop :=
  ∀ t : ℝ, 0 < t →
    sinhc R t * ratio R t = 1 ∧ (root R t)^2 = (ratio R t).det ∧
    (A R t).IsSymm ∧ Commute (A R t) R

end IndexGeometry.GEO12.Mehler

namespace Specs.IndexGeometry.GEO12.Mehler
open _root_.IndexGeometry.GEO12.Mehler

def mehlerType : Prop :=
  ∀ {m r : ℕ} (R : Spatial m) (F : Mat m r),
    R.transpose = -R → (∀ i j, Two (R i j)) → (∀ i j, Two (F i j)) →
    Formula R ∧ Evolution R ∧ Heat R F ∧ Pole R F ∧ Diagonal R F

end Specs.IndexGeometry.GEO12.Mehler
