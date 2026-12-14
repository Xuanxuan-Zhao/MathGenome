import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Quant
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RationalOps
import Mathlib.LinearAlgebra.Matrix.ToLin

open Filter
open scoped BigOperators Matrix

namespace LocalUniformity.MiddleGluingScalarSpec

noncomputable section

/-- Rational approximation in degree `i` at scale `L`, with unrestricted numerator. -/
def Approximable (i : ℕ) (Q L a : ℝ) : Prop :=
  ∃ (m : ℤ) (q : ℕ), 0 < q ∧ (q : ℝ) ≤ Q ∧
    |a - (m : ℝ) / q| ≤ Q / L ^ i

/-- Coefficient data of a quotient in ambient coordinates. The higher-degree
transition maps can act on arbitrary vectors in the ambient coordinates. -/
structure ProjectedGridData where
  dim : ℕ
  labels : Finset ℕ
  residue : ℕ → ℕ
  coefficient : ℕ → Fin dim → ℝ
  transition : ℕ → Matrix (Fin dim) (Fin dim) ℚ
  height : ℕ

def ProjectedGridData.higher (D : ProjectedGridData) (i v : ℕ) : Fin D.dim → ℝ :=
  ((D.transition i).map (Rat.castHom ℝ)).mulVecLin (D.coefficient v)

def ProjectedGridData.Valid (D : ProjectedGridData) (k : ℕ) (P V t A : ℝ) : Prop :=
  P ≤ V ∧ (D.dim : ℝ) ≤ t ^ A ∧ 1 ≤ D.height ∧
  (D.height : ℝ) ≤ Real.exp (t ^ A) ∧
  (∀ i, RationalOpsSpec.MatrixBounded D.height (D.transition i)) ∧
  P / Real.exp (t ^ A) ≤ (D.labels.card : ℝ) ∧
  ∀ p ∈ D.labels, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P ∧ D.residue p ≤ p ∧
    ∀ i, 1 ≤ i → i ≤ k → ∀ a : Fin D.dim,
      Approximable i (Real.exp (t ^ A)) (V / P)
        ((p : ℝ) ^ i * D.coefficient i a +
          ∑ v ∈ Finset.Ioc i k,
            (v.choose i : ℝ) * (p : ℝ) ^ i * (D.residue p : ℝ) ^ (v - i) *
              D.higher i v a)

def ProjectedRecovery (k j m : ℕ) (c d A C : ℝ) : Prop :=
  ∀ {ι : Type} (l : Filter ι) (t h P V : ι → ℝ) (data : ι → ProjectedGridData),
    QuantSpec.GrowthRegime l t h P →
    (∀ᶠ x in l, c * (h x * P x ^ j) ≤ V x ∧ V x ≤ d * (h x * P x ^ j)) →
    (∀ᶠ x in l, (data x).Valid k (P x) (V x) (t x) A) →
    ∀ᶠ x in l, ∀ i ≤ k, k < i + m → ∀ a : Fin (data x).dim,
      Approximable i (Real.exp (t x ^ C)) (V x) ((data x).coefficient i a)

def ApproximableType := ℕ → ℝ → ℝ → ℝ → Prop
def ProjectedGridDataType := Type
abbrev projectedGridDataValue : ProjectedGridDataType := ProjectedGridData
def higherType := (D : ProjectedGridData) → ℕ → ℕ → Fin D.dim → ℝ
def validType := ProjectedGridData → ℕ → ℝ → ℝ → ℝ → ℝ → Prop
def ProjectedRecoveryType := ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → Prop

def commonApproximationStatement : Prop :=
  ∀ {I : Type} [Fintype I] (Q L : ℝ) (n : I → ℕ) (a : I → ℝ), 1 ≤ Q →
    (∀ s, Approximable (n s) Q L (a s)) →
    ∃ (q : ℕ) (z : I → ℤ), 0 < q ∧ (q : ℝ) ≤ Q ^ Fintype.card I ∧
      ∀ s, |a s - (z s : ℝ) / q| ≤ Q / L ^ n s

def matrixPreservesCommonDenominatorsStatement : Prop :=
  ∀ {I J : Type} [Fintype J] (A : Matrix I J ℚ) (q r : ℕ), 0 < q →
    (∀ i j, ∃ z : ℤ, A i j = (z : ℚ) / q) →
    ∀ (x : J → ℝ), (∀ j, ∃ z : ℤ, (r : ℝ) * x j = (z : ℝ)) →
    ∀ i, ∃ z : ℤ, ((q * r : ℕ) : ℝ) * ((A.map (Rat.castHom ℝ)) *ᵥ x) i = (z : ℝ)

def eqZeroOfSmallRationalStatement : Prop :=
  ∀ {x Q L : ℝ} {i : ℕ}, 1 ≤ i → 0 < Q → 1 ≤ L → Q * Q < L →
    |x| ≤ Q / L ^ i →
    (∃ (a : ℤ) (q : ℕ), 0 < q ∧ (q : ℝ) ≤ Q ∧ (q : ℝ) * x = (a : ℝ)) →
    x = 0

/-- The output exponent is uniform over all admissible scales, coefficients and matrices. -/
def recoverAllProjectedDegreesStatement : Prop :=
  ∀ (k j : ℕ), 1 ≤ j → ∀ (c d A : ℝ), 0 < c → c ≤ d → 0 < A →
    ∃ C : ℝ, 0 < C ∧ ProjectedRecovery k j (k + 1) c d A C

/-- Simultaneous recovery with one denominator for all coordinates and degrees. -/
def recoverProjectedCommonDenominatorStatement : Prop :=
  ∀ (k j : ℕ), 1 ≤ j → ∀ (c d A : ℝ), 0 < c → c ≤ d → 0 < A →
    ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} (l : Filter ι) (t h P V : ι → ℝ) (data : ι → ProjectedGridData),
      QuantSpec.GrowthRegime l t h P →
      (∀ᶠ x in l, c * (h x * P x ^ j) ≤ V x ∧ V x ≤ d * (h x * P x ^ j)) →
      (∀ᶠ x in l, (data x).Valid k (P x) (V x) (t x) A) →
      ∀ᶠ x in l, ∃ (q : ℕ) (z : Fin (k + 1) → Fin (data x).dim → ℤ),
        0 < q ∧ (q : ℝ) ≤ Real.exp (t x ^ C) ∧
        ∀ (i : Fin (k + 1)) a, |(data x).coefficient i.val a - (z i a : ℝ) / q| ≤
          Real.exp (t x ^ C) / V x ^ (i : ℕ)

end

end LocalUniformity.MiddleGluingScalarSpec
