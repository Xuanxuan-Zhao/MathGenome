import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace FourVolumes.AN05

/-- The usual finite Pi space, with its sup norm. -/
abbrev Cn (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

def euclideanLength (z : Cn n) : ℝ := Real.sqrt (∑ j, ‖z j‖ ^ 2)

def euclideanDist (z w : Cn n) : ℝ := euclideanLength (z - w)

def euclideanBall (a : Cn n) (r : ℝ) : Set (Cn n) := {z | euclideanDist z a < r}

def euclideanClosedBall (a : Cn n) (r : ℝ) : Set (Cn n) := {z | euclideanDist z a ≤ r}

/-- Consecutive real coordinates are paired as (x₁,y₁), …, (xₙ,yₙ). -/
def realify (n : ℕ) : Cn n ≃ᵐ (Fin n → ℝ × ℝ) :=
  MeasurableEquiv.piCongrRight (fun _ => Complex.measurableEquivRealProd)

def lebesgueVolume (n : ℕ) : Measure (Cn n) := volume

/-- IsConnected includes nonemptiness. -/
def IsDomain (D : Set (Cn n)) : Prop := IsOpen D ∧ IsConnected D

def partialX (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  lineDeriv ℝ f z (Pi.single j 1)

def partialY (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  lineDeriv ℝ f z (Pi.single j Complex.I)

def partialZ (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  (partialX j f z - Complex.I * partialY j f z) / 2

def partialZBar (j : Fin n) (f : Cn n → ℂ) (z : Cn n) : ℂ :=
  (partialX j f z + Complex.I * partialY j f z) / 2

def leviForm (u : Cn n → ℝ) (z v : Cn n) : ℂ :=
  ∑ j, ∑ k, partialZ j (partialZBar k (fun w => (u w : ℂ))) z * v j * conj (v k)

namespace Expected
def CnType := ℕ → Type
def euclideanLengthType := {n : ℕ} → Cn n → ℝ
def euclideanDistType := {n : ℕ} → Cn n → Cn n → ℝ
def ballType := {n : ℕ} → Cn n → ℝ → Set (Cn n)
def realifyType := (n : ℕ) → Cn n ≃ᵐ (Fin n → ℝ × ℝ)
def lebesgueVolumeType := (n : ℕ) → Measure (Cn n)
def IsDomainType := {n : ℕ} → Set (Cn n) → Prop
def partialType := {n : ℕ} → Fin n → (Cn n → ℂ) → Cn n → ℂ
def leviFormType := {n : ℕ} → (Cn n → ℝ) → Cn n → Cn n → ℂ
def preservesVolume : Prop :=
  ∀ n : ℕ, MeasurePreserving (realify n) (lebesgueVolume n) volume
end Expected
end FourVolumes.AN05
