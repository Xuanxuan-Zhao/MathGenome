import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Matrix.Mul

noncomputable section
open scoped Pointwise RealInnerProductSpace
open MeasureTheory

namespace Specs.JointAnalysis.AN08.John

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def ballType := (n : ℕ) → [NeZero n] → Set (Space n)
def ball (n : ℕ) [NeZero n] : Set (Space n) :=
  Metric.closedBall 0 1

def predicateType := {n : ℕ} → [NeZero n] → Set (Space n) → Prop

def IsSymmetricBody {n : ℕ} [NeZero n] (K : Set (Space n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ K = -K

def polarType := {n : ℕ} → [NeZero n] → Set (Space n) → Set (Space n)
def polar {n : ℕ} [NeZero n] (K : Set (Space n)) : Set (Space n) :=
  {v | ∀ x ∈ K, |⟪v, x⟫| ≤ 1}

def ellipsoidType := {n : ℕ} → [NeZero n] → Space n →
  (Space n ≃ₗ[ℝ] Space n) → Set (Space n)
def ellipsoid {n : ℕ} [NeZero n] (a : Space n) (A : Space n ≃ₗ[ℝ] Space n) :
    Set (Space n) :=
  (fun x => a + A x) '' ball n

def IsEllipsoid {n : ℕ} [NeZero n] (E : Set (Space n)) : Prop :=
  ∃ a A, E = ellipsoid a A

def IsJohnPosition {n : ℕ} [NeZero n] (K : Set (Space n)) : Prop :=
  ball n ⊆ K ∧ ∀ E ⊆ K, IsEllipsoid E → volume E ≤ volume (ball n)

def contactType := {n : ℕ} → [NeZero n] → Set (Space n) →
  {m : ℕ} → (Fin m → Space n) → (Fin m → ℝ) → Prop

def IsContactDecomposition {n : ℕ} [NeZero n] (K : Set (Space n))
    {m : ℕ} (u : Fin m → Space n) (c : Fin m → ℝ) : Prop :=
  (∀ i, u i ∈ frontier K ∩ frontier (ball n)) ∧
  (∀ i, 0 < c i) ∧
  (∑ i, c i) = (n : ℝ) ∧
  (∑ i, c i • Matrix.vecMulVec (fun j => u i j) (fun j => u i j)) =
    (1 : Matrix (Fin n) (Fin n) ℝ) ∧
  ∀ i, ∀ x ∈ K, |⟪u i, x⟫| ≤ 1

def HasContactDecomposition {n : ℕ} [NeZero n] (K : Set (Space n)) : Prop :=
  ∃ (m : ℕ) (u : Fin m → Space n) (c : Fin m → ℝ), IsContactDecomposition K u c

end Specs.JointAnalysis.AN08.John
