import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RankBound
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace ArithmeticShiftLaws.RankInterpolationSpec

open CoreSpec Matrix

noncomputable section

/-- The union of the prime supports of the positive entries of a list. -/
def listPrimeSupport {n : ℕ} (a : Fin n → ℕ+) : Finset ℕ :=
  Finset.univ.biUnion fun i => (a i : ℕ).primeFactors

/-- The matrix M(v) used in interpolation at a maximal admissible minor. -/
def shiftedRectangle {r : ℕ} (F : ℕ → ℂ) (a b : Fin r → ℕ+) (v : ℕ) :
    Matrix (Fin r) (Fin r) ℂ :=
  fun i j => F ((a i : ℕ) * v * (b j : ℕ))

/-- The transition matrix K⁻¹M(v), used on positive integers avoiding both supports. -/
def interpolationTransition {r : ℕ} (F : ℕ → ℂ) (a b : Fin r → ℕ+) (v : ℕ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (rectangleMatrix F a b)⁻¹ * shiftedRectangle F a b v

abbrev listPrimeSupportType := type_of% @listPrimeSupport
abbrev shiftedRectangleType := type_of% @shiftedRectangle
abbrev interpolationTransitionType := type_of% @interpolationTransition

def listPrimeSupportSpec : Prop :=
  ∀ {n : ℕ} (a : Fin n → ℕ+), IsPrimeSet (listPrimeSupport a) ∧
    ∀ x : ℕ, Avoids x (listPrimeSupport a) ↔ ∀ i, x.Coprime (a i : ℕ)

def disjointListPrimeSupports : Prop :=
  ∀ {m n : ℕ} {a : Fin m → ℕ+} {b : Fin n → ℕ+},
    Admissible a b → Disjoint (listPrimeSupport a) (listPrimeSupport b)

def maximalCoprimeMinor : Prop :=
  ∀ {F : ℕ → ℂ} {r : ℕ}, (∃ n : ℕ, 0 < n ∧ F n ≠ 0) →
    coprimeRank F = (r : ℕ∞) → 0 < r ∧
    ∃ a b : Fin r → ℕ+, Admissible a b ∧ (rectangleMatrix F a b).det ≠ 0 ∧
      Disjoint (listPrimeSupport a) (listPrimeSupport b)

def coprimeRankInterpolation : Prop :=
  ∀ {F : ℕ → ℂ} {r : ℕ} {a b : Fin r → ℕ+},
    coprimeRank F = (r : ℕ∞) → Admissible a b → (rectangleMatrix F a b).det ≠ 0 →
    ∀ x y : ℕ+, Avoids (x : ℕ) (listPrimeSupport b) →
      Avoids (y : ℕ) (listPrimeSupport a) → (x : ℕ).Coprime (y : ℕ) →
      F ((x : ℕ) * (y : ℕ)) =
        ((fun j => F ((x : ℕ) * (b j : ℕ))) ᵥ* (rectangleMatrix F a b)⁻¹) ⬝ᵥ
          (fun i => F ((a i : ℕ) * (y : ℕ)))

def interpolationTransitionOne : Prop :=
  ∀ {F : ℕ → ℂ} {r : ℕ} {a b : Fin r → ℕ+},
    (rectangleMatrix F a b).det ≠ 0 → interpolationTransition F a b 1 = 1

def interpolationTransitionMul : Prop :=
  ∀ {F : ℕ → ℂ} {r : ℕ} {a b : Fin r → ℕ+},
    coprimeRank F = (r : ℕ∞) → Admissible a b → (rectangleMatrix F a b).det ≠ 0 →
    ∀ u v : ℕ, 0 < u → 0 < v →
      Avoids u (listPrimeSupport a ∪ listPrimeSupport b) →
      Avoids v (listPrimeSupport a ∪ listPrimeSupport b) → u.Coprime v →
      interpolationTransition F a b (u * v) =
        interpolationTransition F a b u * interpolationTransition F a b v

end

end ArithmeticShiftLaws.RankInterpolationSpec
