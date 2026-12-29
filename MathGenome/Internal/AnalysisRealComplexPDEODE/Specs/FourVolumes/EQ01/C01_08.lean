import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
namespace FourVolumes.EQ01.DN.Spec
open FourVolumes.EQ01.Spatial.Spec FourVolumes.EQ01.Symbols.Spec
abbrev Parts (n : ℕ) (J : Type) := ℤ → Space n → Matrix J J ℂ

abbrev partsType := {n N m : ℕ} → {K : Type} → [RCLike K] →
  Coefficients K n N N m → Space n → Parts n (Fin N)
def parts : partsType := fun A x k ξ =>
  if 0 ≤ k then degreeSymbol A k.toNat x ξ else 0

-- At a fixed base point, an identically zero entry permits every integer bound.
abbrev admissibleType := {n : ℕ} → {J : Type} → Parts n J → (J → ℤ) → (J → ℤ) → Prop
def admissible : admissibleType := fun D s t =>
  ∀ i j k, s i + t j < k → ∀ ξ, D k ξ i j = 0

abbrev principalType := {n : ℕ} → {J : Type} → Parts n J → (J → ℤ) → (J → ℤ) →
  Space n → Matrix J J ℂ
def principal : principalType := fun D s t ξ => Matrix.of fun i j => D (s i + t j) ξ i j

abbrev ellipticType := {n : ℕ} → {J : Type} → [Fintype J] → [DecidableEq J] →
  Parts n J → (J → ℤ) → (J → ℤ) → Prop
def elliptic : ellipticType := fun D s t =>
  admissible D s t ∧ ∀ ξ, ξ ≠ 0 → (principal D s t ξ).det ≠ 0

def orderBound : Prop := ∀ {n N m : ℕ} {K : Type} [RCLike K]
    (A : Coefficients K n N N m) (x : Space n) (s t : Fin N → ℤ),
    (∀ i j (a : Index n m), s i + t j < (a.1.val : ℤ) → A x a i j = 0) →
    admissible (parts A x) s t

def zeroCoefficients : Prop := ∀ {n N m : ℕ} [NeZero n] {K : Type} [RCLike K]
    (A : Coefficients K n N N m) (x : Space n) (i : Fin N),
    (∀ a j, A x a i j = 0) → ∀ s t, ¬ elliptic (parts A x) s t

def homogeneous : Prop := ∀ {n N m : ℕ} {K : Type} [RCLike K]
    (A : Coefficients K n N N m) (x : Space n) (s t : Fin N → ℤ) (ξ : Space n),
  let d := (∑ i, s i) + ∑ j, t j
  let P := principal (parts A x) s t
  ((P ξ).det ≠ 0 → 0 ≤ d) ∧
  ∀ r : ℝ, (P (r • ξ)).det = (r : ℂ) ^ d.toNat * (P ξ).det

def shift : Prop := ∀ {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (D : Parts n J) (s t : J → ℤ) (c : ℤ),
  let u := fun i => s i + c
  let v := fun j => t j - c
  (admissible D u v ↔ admissible D s t) ∧ principal D u v = principal D s t ∧
    (elliptic D u v ↔ elliptic D s t) ∧
    (∑ i, u i) + (∑ j, v j) = (∑ i, s i) + ∑ j, t j

def zeroRow : Prop := ∀ {n : ℕ} [NeZero n] {J : Type} [Fintype J] [DecidableEq J]
    (D : Parts n J) (i : J), (∀ k ξ j, D k ξ i j = 0) →
    ∀ s t, ¬ elliptic D s t

abbrev Mixed (n : ℕ) := Fin n ⊕ Unit
def gradCol {n : ℕ} (ξ : Space n) : Matrix (Fin n) Unit ℂ :=
  Matrix.of fun i _ => -Complex.I * ξ i
def divRow {n : ℕ} (ξ : Space n) : Matrix Unit (Fin n) ℂ :=
  Matrix.of fun _ i => Complex.I * ξ i
def weight {n : ℕ} : Mixed n → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)
-- Degree zero is the v term, degree one is (-grad u, div v).
abbrev laplaceType := (n : ℕ) → Parts n (Mixed n)
def laplace : laplaceType := fun _ k ξ =>
  if k = 0 then Matrix.fromBlocks 1 0 0 0
  else if k = 1 then Matrix.fromBlocks 0 (gradCol ξ) (divRow ξ) 0 else 0

def comparison : Prop := ∀ (n : ℕ), 2 ≤ n →
  let D := laplace n
  let P := principal D 0 (fun _ => 1)
  let Q := principal D weight weight
  admissible D 0 (fun _ => 1) ∧ ¬ elliptic D 0 (fun _ => 1) ∧
  elliptic D weight weight ∧ ∀ ξ,
    P ξ = Matrix.fromBlocks 0 (gradCol ξ) (divRow ξ) 0 ∧
    Q ξ = Matrix.fromBlocks 1 (gradCol ξ) (divRow ξ) 0 ∧
    (P ξ).det = 0 ∧ (Q ξ).det = -↑(∑ i, (ξ i)^2)
end FourVolumes.EQ01.DN.Spec
