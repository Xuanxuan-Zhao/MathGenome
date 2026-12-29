import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KnotData

noncomputable section
namespace JointExpansions.AN13
open Polynomial

structure Clamped (t : List ℝ) (r : ℕ) (a b : ℝ) : Prop where
  lt : a < b
  size : 2 * (r+1) ≤ t.length
  mono : ∀ {i j}, i ≤ j → j < t.length → knot t i ≤ knot t j
  first : ∀ i ≤ r, knot t i = a
  last : ∀ i, i < t.length → t.length ≤ i+r+1 → knot t i = b
  end_eq : t.getLast? = some b

def knotSpan (t : List ℝ) (b : ℝ) (j : ℕ) (x : ℝ) : Prop :=
  knot t j ≤ x ∧ (x < knot t (j+1) ∨ (x = b ∧ knot t (j+1) = b))

namespace SupportSpec

def basic : Prop :=
  ∀ {t : List ℝ} {r i : ℕ} {a b : ℝ}, Clamped t r a b → validIndex t r i →
  (∀ x, 0 ≤ bspline t r i x) ∧
  (∀ x, x < knot t i ∨ knot t (i+r+1) < x ∨ knot t i = knot t (i+r+1) →
    bspline t r i x = 0) ∧
  (∀ x, knot t i < x → x < knot t (i+r+1) → 0 < bspline t r i x)

def partition : Prop :=
  ∀ {t : List ℝ} {r : ℕ} {a b : ℝ}, Clamped t r a b →
  ∀ x ∈ Set.Icc a b, ∑ i ∈ Finset.range (t.length-r-1), bspline t r i x = 1

def pieces : Prop :=
  ∀ {t : List ℝ} {r i : ℕ} {a b : ℝ}, Clamped t r a b → validIndex t r i →
  ∀ j, j+1 < t.length → knot t j < knot t (j+1) →
  ∃ P : ℝ[X], P.natDegree ≤ r ∧ ∀ x, knotSpan t b j x → bspline t r i x = P.eval x

/-- The first strictly larger knot has index i+ℓ. -/
def leftOrder : Prop :=
  ∀ {t : List ℝ} {r i : ℕ} {a b : ℝ}, Clamped t r a b → validIndex t r i →
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r+1 → knot t (i+ℓ-1) = knot t i →
    knot t i < knot t (i+ℓ) →
  ∃ P : ℝ[X], 0 < P.eval (knot t i) ∧ (ℓ = r+1 → P.eval (knot t i) = 1) ∧
    ∀ x, knot t i ≤ x → x < knot t (i+ℓ) →
      bspline t r i x = (x - knot t i)^(r+1-ℓ) * P.eval x

/-- The last strictly smaller knot has index i+r+1-ℓ. -/
def rightOrder : Prop :=
  ∀ {t : List ℝ} {r i : ℕ} {a b : ℝ}, Clamped t r a b → validIndex t r i →
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r+1 → knot t (i+r+2-ℓ) = knot t (i+r+1) →
    knot t (i+r+1-ℓ) < knot t (i+r+1) →
  ∃ P : ℝ[X], 0 < P.eval (knot t (i+r+1)) ∧
    (ℓ = r+1 → P.eval (knot t (i+r+1)) = 1) ∧
    ∀ x, knot t (i+r+1-ℓ) < x → x < knot t (i+r+1) →
      bspline t r i x = (knot t (i+r+1) - x)^(r+1-ℓ) * P.eval x

end SupportSpec
end JointExpansions.AN13
