import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

namespace Specs.IndexGeometry.GEO12.WeakHeat

abbrev Point (n : ℕ) := (Fin n → ℝ) × ℝ
abbrev Scalar (n : ℕ) := Point n → ℝ

structure Cylinder (n : ℕ) where
  space : Set (Fin n → ℝ)
  isOpen : IsOpen space
  a : ℝ
  b : ℝ
  lt : a < b

variable {n : ℕ}

def Cylinder.region (Q : Cylinder n) := Q.space ×ˢ Ioc Q.a Q.b

structure Operator (n : ℕ) where
  A : Fin n → Fin n → Scalar n
  B : Fin n → Scalar n
  c : Scalar n

def Parabolic (Q : Cylinder n) (P : Operator n) (lam : ℝ) : Prop :=
  0 < lam ∧ (∀ i j, ContDiffOn ℝ ∞ (P.A i j) Q.region) ∧
  (∀ i, ContDiffOn ℝ ∞ (P.B i) Q.region) ∧ ContDiffOn ℝ ∞ P.c Q.region ∧
  ∀ z ∈ Q.region, ∀ ξ : Fin n → ℝ,
    lam * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, P.A i j z * ξ j * ξ i

def dx (i : Fin n) (φ : Scalar n) (z : Point n) :=
  fderiv ℝ φ z (Pi.single i 1, 0)

def dt (φ : Scalar n) (z : Point n) := fderiv ℝ φ z (0, 1)

def Energy (Q : Cylinder n) (v : Scalar n) : Prop :=
  ∀ K : Set (Point n), IsCompact K → K ⊆ Q.region → MemLp v 2 (volume.restrict K)

/-- The local energy class is measured through the top face. Tests are interior.
The forward equation is u_t = div(A grad u) + B · grad u + c u + f. -/
def Weak (Q : Cylinder n) (P : Operator n) (f u : Scalar n) : Prop :=
  ContDiffOn ℝ ∞ f Q.region ∧ Energy Q u ∧
  ∃ g : Fin n → Scalar n, (∀ i, Energy Q (g i)) ∧
    ∀ φ : Scalar n, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ interior Q.region →
      (∀ i, (∫ z in Q.region, (u z * dx i φ z + g i z * φ z)) = 0) ∧
      (∫ z in Q.region, (u z * dt φ z -
        (∑ i, ∑ j, P.A i j z * g j z * dx i φ z) +
        ((∑ i, P.B i z * g i z) + P.c z * u z + f z) * φ z)) = 0

def BoundedJet (Q : Cylinder n) (L : Set (Point n)) (k : ℕ) (v : Scalar n) (R : ℝ) :=
  ∀ j : ℕ, j ≤ k → ∀ z ∈ L, ‖iteratedFDerivWithin ℝ j v Q.region z‖ ≤ R

def CoeffBound (Q : Cylinder n) (L : Set (Point n)) (k : ℕ) (P : Operator n) (R : ℝ) :=
  (∀ i j, BoundedJet Q L k (P.A i j) R) ∧
  (∀ i, BoundedJet Q L k (P.B i) R) ∧ BoundedJet Q L k P.c R

def smoothRepresentative : Prop :=
  ∀ (n : ℕ) (Q : Cylinder n) (P : Operator n) (lam : ℝ), Parabolic Q P lam →
    ∀ f u, Weak Q P f u → ∃ v : Scalar n,
      ContDiffOn ℝ ∞ v Q.region ∧ u =ᵐ[volume.restrict Q.region] v

/-- Constants are uniform for bounded coefficient jets and fixed ellipticity.
L is a compact relative neighborhood of K, allowing both to meet t = b. -/
def derivativeEstimate : Prop :=
  ∀ (n : ℕ) (Q : Cylinder n) (K L : Set (Point n)), IsCompact K → IsCompact L →
    K ⊆ Q.region → L ⊆ Q.region → (∀ z ∈ K, L ∈ 𝓝[Q.region] z) →
    ∀ k : ℕ, ∃ m : ℕ, ∀ lam R : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ P, Parabolic Q P lam → CoeffBound Q L m P R →
    ∀ f u, Weak Q P f u → ∀ v : Scalar n, ContinuousOn v Q.region →
    u =ᵐ[volume.restrict Q.region] v →
    ∀ F : ℝ, 0 ≤ F → BoundedJet Q L m f F →
    BoundedJet Q K k v (C * ((eLpNorm u 2 (volume.restrict L)).toReal + F))

end Specs.IndexGeometry.GEO12.WeakHeat
