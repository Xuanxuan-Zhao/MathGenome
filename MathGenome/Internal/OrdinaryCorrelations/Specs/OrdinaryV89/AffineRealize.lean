import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineModel

open Filter MeasureTheory
open scoped Topology BigOperators

namespace OrdinaryV89.AffineRealizeSpec

open AffineRecords AffineModelSpec CodingModelSpec

/-- A single subsequence realizes the positive-time model at every real cutoff. -/
def realizationStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N : ℕ → ℕ),
    (∀ l, 0 < N l) → Tendsto N atTop atTop →
    ∃ (φ : ℕ → ℕ) (A : Model v), StrictMono φ ∧
      Realizes A (fun l => (N (φ l) : ℝ)) ∧
      ∀ t : Cutoff,
        (A.prefixModel.M t).map
          (fun y => (A.prefixModel.u y, A.prefixModel.z y, y.val.2.2.1)) =
          (uniformPrefix t).prod (ProfiniteInt.haar.prod (phaseLaw k))

/-- Dilation and its inverse on the zero residue class are nonsingular
for the common reference law, as are the shift and its inverse. -/
def nonsingularStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v),
    let P := A.prefixModel
    let ν := P.toPrefixData.reference
    Measure.map P.S ν ≪ ν ∧ Measure.map P.S.symm ν ≪ ν ∧
      ∀ c : ℕ+,
        Measure.map (P.D c) ν ≪ ν ∧
        Measure.map (P.dilationInverse c).R (ν.comap Subtype.val) ≪ ν

/-- The central reading is invariant under every positive integral dilation
on a common set of full measure. -/
def centralReadingStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v),
    ∀ᵐ y ∂A.prefixModel.toPrefixData.reference,
      ∀ (j : Fin k) (c : ℕ+),
        centralReading j (A.prefixModel.D c y).val = centralReading j y.val

/-- Reading at a signed shift agrees with iterating the shift or its inverse. -/
def shiftedReadingStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (j : Fin k) (n : ℕ) (y : PositiveRecord k),
    let S := A.prefixModel.S
    shiftedReading j (n : ℤ) y.val =
      centralReading j (((S : PositiveRecord k → PositiveRecord k)^[n]) y).val ∧
    shiftedReading j (-(n : ℤ)) y.val =
      centralReading j (((S.symm : PositiveRecord k → PositiveRecord k)^[n]) y).val

/-- The ordinary correlation along the original sequence is recovered at
cutoff 1/4 along any realizing subsequence. -/
def correlationStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d : CorrelationData k)
    (N φ : ℕ → ℕ) (γ : ℂ),
    (∀ l, 0 < N l) → StrictMono φ → Realizes A (fun l => (N (φ l) : ℝ)) →
    Tendsto (fun l => prefixAverage (N l : ℝ) (fun n =>
      d.weight n * ∏ j, zeroExtend (v.seq j) ((n : ℤ) + d.shifts j))) atTop (𝓝 γ) →
    correlation A d = γ

end OrdinaryV89.AffineRealizeSpec
