import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Characteristic
import Mathlib.Analysis.Matrix.Spectrum

noncomputable section
namespace IndexGeometry.GEO12.Roots
open Characteristic Polynomial Matrix
open scoped Matrix
variable {r : ℕ}

def rotation (r : ℕ) (a : Fin (r/2) → ℝ) : Mat r :=
  Matrix.of fun i j =>
    if h : i.val/2 < r/2 then
      if i.val%2 = 0 ∧ j.val = i.val+1 then (a ⟨_,h⟩ : ℂ)
      else if i.val%2 = 1 ∧ i.val = j.val+1 then -(a ⟨_,h⟩ : ℂ) else 0
    else 0

def realSkew (A : Mat r) : Prop :=
  Aᵀ = -A ∧ ∀ i j, (A i j).im = 0

def special (U : Mat r) : Prop :=
  Uᵀ * U = 1 ∧ U.det = 1 ∧ ∀ i j, (U i j).im = 0

def restricted (S : Mat r → Prop) (P Q : Mat r → ℂ) : Prop :=
  (∀ A, S A → P A = Q A) ∧
  ∀ k (A : Fin k → Mat r), (∀ i, S (A i)) → polarize k P A = polarize k Q A

def z (x : ℂ) : Polynomial ℂ := C x * X
def invSeries (k : ℕ) (p : Polynomial ℂ) :=
  ∑ j ∈ Finset.range (k+1), (1-p)^j
def sh (k : ℕ) (p : Polynomial ℂ) :=
  ∑ j ∈ Finset.range (k+1), C ((Nat.factorial (2*j+1) : ℂ)⁻¹) * p^(2*j)
def ch (k : ℕ) (p : Polynomial ℂ) :=
  ∑ j ∈ Finset.range (k+1), C ((Nat.factorial (2*j) : ℂ)⁻¹) * p^(2*j)
def expSeries (k : ℕ) (p : Polynomial ℂ) :=
  ∑ j ∈ Finset.range (k+1), C ((Nat.factorial j : ℂ)⁻¹) * p^j
def td (k : ℕ) (p : Polynomial ℂ) :=
  invSeries k (∑ j ∈ Finset.range (k+1), C ((Nat.factorial (j+1) : ℂ)⁻¹) * (-p)^j)
def ah (k : ℕ) (p : Polynomial ℂ) := invSeries k (sh k (C ((2 : ℂ)⁻¹) * p))
def ell (k : ℕ) (p : Polynomial ℂ) := ch k p * invSeries k (sh k p)
def spin (k : ℕ) (s : ℂ) (p : Polynomial ℂ) :=
  expSeries k (C ((2 : ℂ)⁻¹) * p) + C s * expSeries k (-(C ((2 : ℂ)⁻¹) * p))
def root (a : ℝ) : ℂ := a / (2 * Real.pi)

end IndexGeometry.GEO12.Roots

namespace Specs.IndexGeometry.GEO12.Roots
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Characteristic
open _root_.IndexGeometry.GEO12.Roots Polynomial Matrix
open scoped Matrix

def unitaryRestriction : Prop :=
  ∀ r (P Q : Mat r → ℂ),
    (∀ U : unitaryGroup (Fin r) ℂ, ∀ a : Fin r → ℝ,
      let A := diagonal fun i => -Complex.I * a i
      P ((U : Mat r) * A * (U : Mat r)ᴴ) = P A) →
    (∀ U : unitaryGroup (Fin r) ℂ, ∀ a : Fin r → ℝ,
      let A := diagonal fun i => -Complex.I * a i
      Q ((U : Mat r) * A * (U : Mat r)ᴴ) = Q A) →
    (∀ a : Fin r → ℝ, P (diagonal fun i => -Complex.I * a i) =
      Q (diagonal fun i => -Complex.I * a i)) →
    restricted (fun A => Aᴴ = -A) P Q

def orthogonalRestriction : Prop :=
  ∀ r (P Q : Mat r → ℂ),
    (∀ U, special U → ∀ a, P (U * rotation r a * Uᵀ) = P (rotation r a)) →
    (∀ U, special U → ∀ a, Q (U * rotation r a * Uᵀ) = Q (rotation r a)) →
    (∀ a, P (rotation r a) = Q (rotation r a)) → restricted realSkew P Q

def evaluation : Prop :=
  ∀ {M : Manifold} {r : ℕ} (F : Curv M r) (k : ℕ) (P Q : M → Mat r → ℂ)
    (S : M → Mat r → Prop), (∀ x, restricted (S x) (P x) (Q x)) →
    (∀ x u v, S x (F x u v)) → evaluate F k P = evaluate F k Q

def complexRoots : Prop :=
  ∀ r k (a : Fin r → ℂ),
    let A := diagonal a
    let x := fun i => z (normFactor * a i)
    chernPoly k A = (∏ i, (1 + x i)).coeff k ∧
    characterPoly k A = (∑ i, (x i)^k).coeff k / (Nat.factorial k : ℂ) ∧
    toddPoly k A = (∏ i, td k (x i)).coeff k

def chernExpansion : Prop :=
  ∀ r k (a : Fin r → ℂ),
    chernPoly 1 (diagonal a) = (∑ i, normFactor * a i) ∧
    characterPoly k (diagonal a) =
      (∑ i, expSeries k (z (normFactor * a i))).coeff k

def realRoots : Prop :=
  ∀ r k (a : Fin (r/2) → ℝ),
    let A := rotation r a
    let x := fun i => z (root (a i))
    aHatPoly k A = (∏ i, ah k (x i)).coeff k ∧
    lPoly k A = (∏ i, ell k (x i)).coeff k ∧
    (-1)^k * chernPoly (2*k) A = (∏ i, (1 + (x i)^2)).coeff (2*k)

def eulerRoots : Prop :=
  ∀ r (a : Fin (r/2) → ℝ) (U : Mat r),
    pfaffian (U * rotation r a * Uᵀ) =
      if r%2 = 0 then U.det * ∏ i, root (a i) else 0

def spinProducts : Prop :=
  ∀ m k (a : Fin m → ℂ),
    let x := fun i => z (a i)
    let A := ∏ i, ah k (x i)
    (A * ∏ i, spin k (-1) (x i)).coeff k = (∏ i, x i).coeff k ∧
    (A * expSeries k (z ((∑ i, a i)/2))).coeff k = (∏ i, td k (x i)).coeff k ∧
    (k = m → (A * ∏ i, spin k 1 (x i)).coeff k = (∏ i, ell k (x i)).coeff k)

def degreeEight : Prop :=
  ∀ m (a : Fin m → ℂ),
    let p := ∏ i, (1 + z (a i)^2)
    (∏ i, ell 4 (z (a i))).coeff 4 = (7 * p.coeff 4 - (p.coeff 2)^2)/45

end Specs.IndexGeometry.GEO12.Roots
