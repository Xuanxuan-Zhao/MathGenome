import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRealize

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology

namespace ShiftLimits.AffineRealizeSpec

open OrdinaryV89 OrdinaryV89.AffineRecords OrdinaryV89.AffineModelSpec
open OrdinaryV89.CodingModelSpec

/-- The inverse on the divisible residue class divides the time and residue,
undoes the rotation, and reads at the scaled intercept. -/
def inverseFormulaStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (c : ℕ+),
    let P := A.prefixModel
    ∀ᵐ y : P.toPrefixData.phase c ∂P.toPrefixData.reference.comap Subtype.val,
      ((P.dilationInverse c).R y).val = reverseDilation v c y.val.val

/-- One subsequence realizes the affine model at every positive real cutoff. -/
def realizationStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N : ℕ → ℕ),
    (∀ l, 0 < N l) → Tendsto N atTop atTop →
    ∃ (φ : ℕ → ℕ) (A : Model v), StrictMono φ ∧
      Realizes A (fun l => (N (φ l) : ℝ)) ∧
      (∀ t : Cutoff,
        (A.prefixModel.M t).map
          (fun y => (A.prefixModel.u y, A.prefixModel.z y, y.val.2.2.1)) =
          (uniformPrefix t).prod (ProfiniteInt.haar.prod (phaseLaw k))) ∧
      (∀ c : ℕ+,
        let P := A.prefixModel
        ∀ᵐ y : P.toPrefixData.phase c ∂P.toPrefixData.reference.comap Subtype.val,
          ((P.dilationInverse c).R y).val = reverseDilation v c y.val.val)

def nonsingularStatement : Prop := OrdinaryV89.AffineRealizeSpec.nonsingularStatement

def centralReadingStatement : Prop := OrdinaryV89.AffineRealizeSpec.centralReadingStatement

def shiftedReadingStatement : Prop := OrdinaryV89.AffineRealizeSpec.shiftedReadingStatement

def correlationStatement : Prop := OrdinaryV89.AffineRealizeSpec.correlationStatement

/-- The positive and negative iterates of the model's invertible shift. -/
noncomputable def signedShift {k : ℕ} {v : Factors k} (A : Model v) (i : ℤ) :
    PositiveRecord k → PositiveRecord k :=
  if 0 ≤ i then
    (A.prefixModel.S : PositiveRecord k → PositiveRecord k)^[i.toNat]
  else
    (A.prefixModel.S.symm : PositiveRecord k → PositiveRecord k)^[(-i).toNat]

/-- The limiting correlation expressed directly through the signed shift iterates. -/
def correlationIteratesStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d : CorrelationData k)
    (N φ : ℕ → ℕ) (γ : ℂ),
    (∀ l, 0 < N l) → StrictMono φ → Realizes A (fun l => (N (φ l) : ℝ)) →
    Tendsto (fun l => prefixAverage (N l : ℝ) (fun n =>
      d.weight n * ∏ j, zeroExtend (v.seq j) ((n : ℤ) + d.shifts j))) atTop (𝓝 γ) →
    A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
      (fun y => residueWeight d.weight d.period (A.prefixModel.z y) *
        ∏ j, conj (y.val.2.2.1 j : ℂ) *
          centralReading j (signedShift A (d.shifts j) y).val) = γ

/-- Rescaling a signed argument, including its zero extension, contributes
exactly the unit phase of the multiplier. -/
def rescaledReadingStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (j : Fin k) (q : ℕ+) (m : ℤ),
    conj (v.seq j q) * zeroExtend (v.seq j) ((q : ℕ) * m) =
      zeroExtend (v.seq j) m

/-- The finite correlation reindexed onto the multiples of a positive integer.
The endpoint upstairs is `q*N`, and the normalization is still `N`. -/
def reindexedAverageStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (ψ : ArithmeticSequence) (h : Fin k → ℤ)
    (q : ℕ+) (N : ℕ), 0 < N →
    (∑ a ∈ (Finset.Icc 1 ((q : ℕ) * N)).filter (fun a => (q : ℕ) ∣ a),
        ψ (a / (q : ℕ)) * ∏ j, conj (v.seq j q) *
          zeroExtend (v.seq j) ((a : ℤ) + (q : ℕ) * h j)) / (N : ℂ) =
      prefixAverage (N : ℝ) (fun n =>
        ψ n * ∏ j, zeroExtend (v.seq j) ((n : ℤ) + h j))

end ShiftLimits.AffineRealizeSpec
