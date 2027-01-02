import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Forms
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
namespace IndexGeometry.GEO12.Characteristic
open Geometry Forms Polynomial
variable {M : Manifold} {r : ℕ}

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev PMat (r : ℕ) := Matrix (Fin r) (Fin r) (Polynomial ℂ)
abbrev Curv (M : Manifold) (r : ℕ) := ∀ x : M, Tangent M x → Tangent M x → Mat r
abbrev EvenForms (M : Manifold) := (k : ℕ) → ScalarForm M ℂ (2*k)

/-- Columns are the images of the local frame vectors. For a real connection
this takes the complexification by extending the entries to ℂ. -/
def bundleMatrix {K : Type} [RCLike K] {E : SmoothBundle M K}
    (D : E.Connection) : Curv M E.rank := fun x u v =>
  Matrix.of fun i j =>
    let s : Sec E := fun y => (E.coord x y).symm (Pi.single j 1)
    let a := E.coord x x (bundleCurvature D (extend x u) (extend x v) s x) i
    (RCLike.re a : ℂ) + Complex.I * (RCLike.im a : ℂ)

def tangentMatrix (g : RiemannianMetric M) : Curv M M.dim := fun x u v =>
  Matrix.of fun i j => (basis x).repr
    (curvature g (extend x u) (extend x v) (coordField x j) x) i

def normFactor : ℂ := Complex.I / (2 * Real.pi)

def formalMatrix (A : Mat r) : PMat r :=
  Matrix.of fun i j => C (normFactor * A i j) * X

def chernPoly (k : ℕ) (A : Mat r) : ℂ :=
  (1 + formalMatrix A).det.coeff k

def characterPoly (k : ℕ) (A : Mat r) : ℂ :=
  (Matrix.trace ((formalMatrix A)^k)).coeff k / (Nat.factorial k : ℂ)

/-- Inverse of a series with constant term I, modulo X^(k+1). -/
def reciprocal (k : ℕ) (B : PMat r) : PMat r :=
  ∑ j ∈ Finset.range (k+1), (1-B)^j

/-- Positive branch: writing sqrt(d)=1+y gives y=(d-1-y²)/2.
Each iteration fixes one more coefficient since y has zero constant term. -/
def sqrtUnit (k : ℕ) (d : Polynomial ℂ) : Polynomial ℂ :=
  1 + (fun y : Polynomial ℂ => C ((2 : ℂ)⁻¹) * (d - 1 - y^2))^[k] 0

/-- sinh(B)/B after removing the common formal factor. -/
def sinhRatio (k : ℕ) (B : PMat r) : PMat r :=
  ∑ j ∈ Finset.range (k+1),
    C ((Nat.factorial (2*j+1) : ℂ)⁻¹) • (B^(2*j))

def aHatPoly (k : ℕ) (A : Mat r) : ℂ :=
  let B := C ((2 : ℂ)⁻¹) • formalMatrix A
  (sqrtUnit k (reciprocal k (sinhRatio k B)).det).coeff k

def lPoly (k : ℕ) (A : Mat r) : ℂ :=
  let B := formalMatrix A
  let chB : PMat r := ∑ j ∈ Finset.range (k+1),
    C ((Nat.factorial (2*j) : ℂ)⁻¹) • (B^(2*j))
  (sqrtUnit k (chB * reciprocal k (sinhRatio k B)).det).coeff k

/-- det of the reciprocal of (1-exp(-B))/B. -/
def toddPoly (k : ℕ) (A : Mat r) : ℂ :=
  let B := formalMatrix A
  let den : PMat r := ∑ j ∈ Finset.range (k+1),
    C ((Nat.factorial (j+1) : ℂ)⁻¹) • ((-B)^j)
  (reciprocal k den).det.coeff k

/-- Pfaffian of the lowered curvature divided by 2π in each pair. -/
def pfaffian (A : Mat r) : ℂ :=
  if r % 2 = 0 then
    (∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i : Fin (r/2),
        A (σ ⟨2*i.val, by omega⟩) (σ ⟨2*i.val+1, by omega⟩) / (2 * Real.pi)) /
      (2^(r/2) * (Nat.factorial (r/2) : ℂ))
  else 0

/-- Symmetric polarization of a homogeneous degree k polynomial. -/
def polarize (k : ℕ) (P : Mat r → ℂ) (A : Fin k → Mat r) : ℂ :=
  (∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
    (-1 : ℂ)^(k-s.card) * P (∑ i ∈ s, A i)) / (Nat.factorial k : ℂ)

/-- Expand the paired tensor on a chart basis, then alternate. The factor
1/(2!)^k is the exterior product normalization for k two-forms. -/
def evaluate (F : Curv M r) (k : ℕ) (P : M → Mat r → ℂ) :
    ScalarForm M ℂ (2*k) := fun x =>
  if 2*k ≤ M.dim then
    MultilinearMap.alternatization
      (∑ a : Fin (2*k) → Fin M.dim,
        let b := basis x
        let z := polarize k (P x) fun i =>
          F x (b (a ⟨2*i.val, by omega⟩)) (b (a ⟨2*i.val+1, by omega⟩))
        (MultilinearMap.mkPiRing ℝ (Fin (2*k)) (z / 2^k)).compLinearMap
          (fun i => b.coord (a i)))
  else 0

variable {W : SmoothBundle M ℂ} {E : SmoothBundle M ℝ}

def chern (D : W.Connection) : EvenForms M :=
  fun k => evaluate (bundleMatrix D) k (fun _ => chernPoly k)

def chernCharacter (D : W.Connection) : EvenForms M :=
  fun k => evaluate (bundleMatrix D) k (fun _ => characterPoly k)

def todd (D : W.Connection) : EvenForms M :=
  fun k => evaluate (bundleMatrix D) k (fun _ => toddPoly k)

def pontryagin (D : E.Connection) (j : ℕ) : ScalarForm M ℂ (2*(2*j)) :=
  evaluate (bundleMatrix D) (2*j) (fun _ A => (-1)^j * chernPoly (2*j) A)

def tangentPontryagin (g : RiemannianMetric M) (j : ℕ) : ScalarForm M ℂ (2*(2*j)) :=
  evaluate (tangentMatrix g) (2*j) (fun _ A => (-1)^j * chernPoly (2*j) A)

def aHat (g : RiemannianMetric M) : EvenForms M :=
  fun k => evaluate (tangentMatrix g) k (fun _ => aHatPoly k)

def lForm (g : RiemannianMetric M) : EvenForms M :=
  fun k => evaluate (tangentMatrix g) k (fun _ => lPoly k)

/-- In an arbitrary frame lower the row index with G. The Pfaffian
transforms by the frame determinant, cancelled by signed volume.
For odd rank the Euler form vanishes. -/
def euler (g : RiemannianMetric M) (o : Orientation M) : EvenForms M :=
  fun k => if 2*k = M.dim then
    evaluate (tangentMatrix g) k fun x A =>
      let b := basis x
      let G : Mat M.dim := Matrix.of fun i j => gram g x b i j
      (o.sign x b : ℂ) * pfaffian (G * A) / volumeDensity g x b
  else 0

end IndexGeometry.GEO12.Characteristic

namespace Specs.IndexGeometry.GEO12.Characteristic
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Forms
open _root_.IndexGeometry.GEO12.Characteristic

def chernType := {M : Manifold} → {W : SmoothBundle M ℂ} → W.Connection → EvenForms M
def chernValue : chernType := @chern
def chernCharacterType := chernType
def chernCharacterValue : chernCharacterType := @chernCharacter
def toddType := chernType
def toddValue : toddType := @todd
def pontryaginType := {M : Manifold} → {E : SmoothBundle M ℝ} → E.Connection → (j : ℕ) → ScalarForm M ℂ (2*(2*j))
def pontryaginValue : pontryaginType := @pontryagin
def tangentPontryaginType := {M : Manifold} → RiemannianMetric M → (j : ℕ) → ScalarForm M ℂ (2*(2*j))
def tangentPontryaginValue : tangentPontryaginType := @tangentPontryagin
def aHatType := {M : Manifold} → RiemannianMetric M → EvenForms M
def aHatValue : aHatType := @aHat
def lFormType := aHatType
def lFormValue : lFormType := @lForm
def eulerType := {M : Manifold} → RiemannianMetric M → Orientation M → EvenForms M
def eulerValue : eulerType := @euler
end Specs.IndexGeometry.GEO12.Characteristic
