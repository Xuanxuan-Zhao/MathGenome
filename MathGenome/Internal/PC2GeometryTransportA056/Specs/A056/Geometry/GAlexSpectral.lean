import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Relation

namespace A056.Geometry

def weightedPair {ι : Type*} [Fintype ι] (p x y : ι → ℝ) : ℝ :=
  ∑ i, p i * x i * y i

def alexSpectralStatement : Prop :=
  ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ) (A : Matrix ι ι ℝ) (h : ι → ℝ),
    (∀ i, 0 < p i) →
    (∀ x y, weightedPair p x (A.mulVec y) = weightedPair p (A.mulVec x) y) →
    (∀ i j, i ≠ j → 0 ≤ A i j) →
    (∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < A a b) i j) →
    (∀ i, 0 < h i) → A.mulVec h = h →
    (∀ x, weightedPair p x (A.mulVec x) ≤ weightedPair p (A.mulVec x) (A.mulVec x)) →
    ∀ x y, 0 < weightedPair p y (A.mulVec y) →
      weightedPair p x (A.mulVec x) * weightedPair p y (A.mulVec y) ≤
        weightedPair p x (A.mulVec y) ^ 2

end A056.Geometry
