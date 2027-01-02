import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Normed
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Spin
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section
namespace IndexGeometry.GEO12.Getzler
open scoped TensorProduct
variable {n : ℕ} {B : Type} [Ring B] [Algebra ℂ B]
abbrev Λ (n : ℕ) := ExteriorAlgebra ℂ (Fin n → ℂ)
abbrev Cl (n : ℕ) (B : Type) [Ring B] [Algebra ℂ B] := Spin.Mat n ⊗[ℂ] B
abbrev Forms (n : ℕ) (B : Type) [Ring B] [Algebra ℂ B] := Λ n ⊗[ℂ] B

def wedge (i : Fin n) : Λ n := ExteriorAlgebra.ι ℂ (Pi.single i 1)

/-- Simultaneous word expansions. A shorter word contributes zero at the requested
degree. Products concatenate the same words on both sides, with exterior product
on the symbol side. -/
inductive Degree (n : ℕ) (B : Type) [Ring B] [Algebra ℂ B] :
    ℤ → Cl n B → Forms n B → Prop
  | zero (d) : Degree n B d 0 0
  | coeff (b : B) : Degree n B 0 (1 ⊗ₜ[ℂ] b) (1 ⊗ₜ[ℂ] b)
  | gen (i : Fin n) : Degree n B 1 (Spin.generator n i ⊗ₜ[ℂ] 1) (wedge i ⊗ₜ[ℂ] 1)
  | add {d a b x y} : Degree n B d a x → Degree n B d b y → Degree n B d (a+b) (x+y)
  | scale {d a x} (r : ℂ) : Degree n B d a x → Degree n B d (r • a) (r • x)
  | mul {d e a b x y} : Degree n B d a x → Degree n B e b y → Degree n B (d+e) (a*b) (x*y)
  | lower {d e a x} : d < e → Degree n B d a x → Degree n B e a 0

/-- Indexed by lists of differentiations, without factorial denominators. -/
abbrev Jet (n : ℕ) (A : Type) := List (Fin n) → A

def Weight (d : ℤ) (u : Jet n (Cl n B)) (v : Jet n (Forms n B)) :=
  ∀ l, Degree n B (d + l.length) (u l) (v l)

variable {A : Type} [Ring A] [Algebra ℂ A]
def constJet (a : A) : Jet n A
  | [] => a
  | _::_ => 0

def splits : List (Fin n) → List (List (Fin n) × List (Fin n))
  | [] => [([],[])]
  | i::l => (splits l).map (fun p => (i::p.1,p.2)) ++
            (splits l).map (fun p => (p.1,i::p.2))

def product (f g : Jet n A) : Jet n A := fun l =>
  ((splits l).map fun p => f p.1 * g p.2).sum

def partialJet (i : Fin n) (f : Jet n A) : Jet n A := fun l => f (i::l)

def scalarJet (f : Jet n ℂ) : Jet n A := fun l => f l • (1 : A)

def cov (C : Fin n → Jet n A) (i : Fin n) (u : Jet n A) :=
  partialJet i u + product (C i) u

def inverseEuler (j : ℕ) (u : Jet n A) : Jet n A :=
  fun l => ((j : ℂ) + l.length)⁻¹ • u l

/-- Local input in the Lichnerowicz formula. The coefficient algebra is End(W).
The two gauge equations are the first and second derivatives of xⁱωᵢ = 0.
Only these derivatives are needed. The scalar drift includes contracted Christoffels. -/
structure Local (n : ℕ) (B : Type) [Ring B] [Algebra ℂ B] where
  metric : Fin n → Fin n → Jet n ℂ
  normal : ∀ i j, metric i j [] = if i = j then 1 else 0
  drift : Fin n → Jet n ℂ
  omega : Fin n → Fin n → Fin n → Jet n ℂ
  radial : ∀ i a b, omega i a b [] = 0
  radial₂ : ∀ i j a b, omega i a b [j] + omega j a b [i] = 0
  twist : Fin n → Jet n B
  det : Fin n → Jet n ℂ
  scal : Jet n ℂ
  FW : Fin n → Fin n → Jet n B
  FL : Fin n → Fin n → Jet n ℂ
  sqrtJ : Jet n ℂ
  invSqrtJ : Jet n ℂ
  density : sqrtJ [] = 1
  reciprocal : invSqrtJ [] = 1

namespace Local
variable (P : Local n B)

/-- Curvature in the radial frame at zero, where the connection vanishes. -/
def R (i j a b : Fin n) := P.omega j a b [i] - P.omega i a b [j]

def F (a b : Fin n) (l : List (Fin n)) :=
  P.FW a b l + (P.FL a b l / 2) • (1 : B)

def connection (i : Fin n) : Jet n (Cl n B) := fun l =>
  (1 ⊗ₜ[ℂ] (P.twist i l + (P.det i l / 2) • (1 : B))) +
  ∑ a, ∑ b, (P.omega i a b l / 4) •
    ((Spin.generator n a * Spin.generator n b) ⊗ₜ[ℂ] (1 : B))

/-- Taylor derivatives of −Rᵢⱼ xʲ/4, with Rᵢⱼ = ∑ Rᵢⱼₐᵦ eᵃ∧eᵇ/2. -/
def modelConnection (i : Fin n) : Jet n (Forms n B)
  | [j] => ∑ a, ∑ b, (-P.R i j a b / 8) • ((wedge a * wedge b) ⊗ₜ[ℂ] (1 : B))
  | _ => 0

def potential : Jet n (Cl n B) := fun l =>
  (P.scal l / 4) • (1 : Cl n B) +
  ∑ a, ∑ b ∈ Finset.univ.filter (a < ·),
    (Spin.generator n a * Spin.generator n b) ⊗ₜ[ℂ] P.F a b l

def modelPotential : Forms n B :=
  ∑ a, ∑ b ∈ Finset.univ.filter (a < ·), (wedge a * wedge b) ⊗ₜ[ℂ] P.F a b []

def square (u : Jet n (Cl n B)) :=
  -(∑ i, ∑ j, product (scalarJet (P.metric i j))
      (cov P.connection i (cov P.connection j u))) +
    (∑ i, product (scalarJet (P.drift i)) (cov P.connection i u)) +
    product P.potential u

def H (u : Jet n (Forms n B)) :=
  -(∑ i, cov P.modelConnection i (cov P.modelConnection i u)) +
    product (constJet P.modelPotential) u

def heat : ℕ → Jet n (Cl n B)
  | 0 => scalarJet P.invSqrtJ
  | j+1 => product (scalarJet P.invSqrtJ) (inverseEuler (j+1)
      (-(product (scalarJet P.sqrtJ) (P.square (heat j)))))

def model : ℕ → Jet n (Forms n B)
  | 0 => constJet 1
  | j+1 => inverseEuler (j+1) (-(P.H (model j)))
end Local

def expansion : Prop :=
  ∀ {n : ℕ} {B : Type} [Ring B] [Algebra ℂ B] (P : Local n B),
    (∀ (d : ℤ) u v, Weight d u v →
      Weight (d+2) (P.square u) (P.H v)) ∧
    (∀ j : ℕ, Weight (2*j) (P.heat j) (P.model j)) ∧
    ∀ j : ℕ, Degree n B (2*j) (P.heat j []) (P.model j [])

open scoped Matrix.Norms.Elementwise Kronecker ContDiff Topology
open Filter
abbrev X (n : ℕ) := Fin n → ℝ
abbrev Coef (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev Total (n r : ℕ) := Matrix (Spin.Word n × Fin r) (Spin.Word n × Fin r) ℂ
variable {r : ℕ}

def pd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin n) (f : X n → V) (x : X n) := fderiv ℝ f x (Pi.single i 1)

def taylor (f : X n → Total n r) : Jet n (Total n r)
  | [] => f 0
  | i::l => taylor (pd i f) l

def realizes (u : Jet n (Cl n (Coef r))) (f : X n → Total n r) :=
  ∀ l, TensorProduct.lift (Matrix.kroneckerBilinear (R := ℂ)) (u l) = taylor f l

/-- A germ of a radial orthonormal coframe θ and its dual frame e.
The first Cartan equation and skew symmetry specify the Levi-Civita connection.
W and the determinant line are given in unitary radial gauges. For spin set L=0. -/
structure Ball (n r : ℕ) where
  even : Even n
  θ : X n → Spin.Rotation n
  e : X n → Spin.Rotation n
  LC : Fin n → X n → Spin.Rotation n
  W : Fin n → X n → Coef r
  L : Fin n → X n → ℂ
  smooth : ContDiffAt ℝ ∞ θ 0 ∧ ContDiffAt ℝ ∞ e 0 ∧
    ∀ i, ContDiffAt ℝ ∞ (LC i) 0 ∧ ContDiffAt ℝ ∞ (W i) 0 ∧ ContDiffAt ℝ ∞ (L i) 0
  origin : θ 0 = 1
  dual : ∀ᶠ x in 𝓝 0, θ x * e x = 1
  skew : ∀ᶠ x in 𝓝 0, ∀ i, (LC i x).transpose = -LC i x ∧
    (W i x).conjTranspose = -W i x ∧ star (L i x) = -L i x
  torsion : ∀ᶠ x in 𝓝 0, ∀ i j b,
    pd i θ x b j + (∑ a, LC i x b a * θ x a j) =
    pd j θ x b i + (∑ a, LC j x b a * θ x a i)
  radial : ∀ᶠ x in 𝓝 0, (θ x).mulVec x = x ∧
    (∑ i, x i • LC i x) = 0 ∧ (∑ i, x i • W i x) = 0 ∧ (∑ i, x i • L i x) = 0

namespace Ball
variable (Q : Ball n r)
def conn (i : Fin n) (x : X n) : Total n r :=
  (1 : Spin.Mat n) ⊗ₖ (Q.W i x + (Q.L i x / 2) • (1 : Coef r)) +
    ∑ a, ∑ b, ((Q.LC i x b a : ℂ) / 4) •
      ((Spin.generator n a * Spin.generator n b) ⊗ₖ (1 : Coef r))

def D (f : X n → Total n r) (x : X n) : Total n r :=
  ∑ a, ∑ i, (Q.e x i a : ℂ) •
    ((Spin.generator n a ⊗ₖ (1 : Coef r)) * (pd i f x + Q.conn i x * f x))

def Jhalf (x : X n) := (Real.sqrt |(Q.θ x).det| : ℂ)

def transport (m : ℕ) (u : ℕ → X n → Total n r) : Prop :=
  (∀ j ≤ m, ContDiffAt ℝ ∞ (u j) 0) ∧
  (∀ᶠ x in 𝓝 0, u 0 x = (Q.Jhalf x)⁻¹ • (1 : Total n r)) ∧
  ∀ j < m, ∀ᶠ x in 𝓝 0,
    ((j+1 : ℕ) : ℂ) • (Q.Jhalf x • u (j+1) x) +
      (∑ i, x i • pd i (fun y => Q.Jhalf y • u (j+1) y) x) =
      -(Q.Jhalf x • Q.D (Q.D (u j)) x)
end Ball

/-- Specialization to the local Dirac operator itself and ordinary smooth
transport solutions to arbitrary finite order. -/
def geometric : Prop :=
  ∀ {n r : ℕ} (Q : Ball n r), ∃ P : Local n (Coef r),
    (∀ i j a b, P.R i j a b =
      ((pd i (Q.LC j) 0 b a - pd j (Q.LC i) 0 b a +
        (Q.LC i 0 * Q.LC j 0 - Q.LC j 0 * Q.LC i 0) b a : ℝ) : ℂ)) ∧
    (∀ i j, P.F i j [] = pd i (Q.W j) 0 - pd j (Q.W i) 0 +
      (Q.W i 0 * Q.W j 0 - Q.W j 0 * Q.W i 0) +
      ((pd i (Q.L j) 0 - pd j (Q.L i) 0) / 2) • (1 : Coef r)) ∧
    (∀ f : X n → Total n r, ContDiffAt ℝ ∞ f 0 →
      (∃ u, realizes u f) ∧ ∀ u, realizes u f → realizes (P.square u) (Q.D (Q.D f))) ∧
    ∀ m u, Q.transport m u → ∀ j ≤ m, realizes (P.heat j) (u j)
end IndexGeometry.GEO12.Getzler
