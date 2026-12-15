import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingFamilies
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRowLaws

open Filter MeasureTheory

namespace OrdinaryV89.CodingAveragedWeightsSpec

open CodingTableSpec CodingFamiliesSpec CodingTestsSpec CodingRowsSpec

noncomputable section

/-- The exponent before drawing a subset, or the dyadic exponent of a full family. -/
def fullExponent {κ : ℝ} {N : ℕ} (b : ℕ) (k : Exponents κ N) :
    Family κ → ℕ
  | .inl j => (k j).val
  | .inr (.inl j) =>
    if j.val.val + 1 = height κ then 2 + ∑ i, (k i).val
    else ∑ i with i ≤ j.val, (k i).val
  | .inr (.inr .q) => b + ∑ i, (k i).val
  | .inr (.inr .r) => ∑ i, (k i).val
  | .inr (.inr .tst) => 4 + ∑ i, (k i).val

def logarithmicDegree {κ : ℝ} : Family κ → ℕ
  | .inl j => if j.val = 0 then 5 else 3
  | .inr _ => 5

/-- The same formula as the prime weight, extended by zero on the empty family. -/
def weight (F : Finset Nat.Primes) (z : ProfiniteInt) : ℝ := by
  classical
  exact (F.card : ℝ)⁻¹ *
    ∑ p ∈ F, (if ProfiniteInt.Divides p.val z then (p.val : ℝ) else 0)

def averagedWeight {κ : ℝ} {N : ℕ} (B : ℕ) (f : Family κ) (z : ProfiniteInt) : ℝ :=
  tableAverage (N := N) fun a => weight (primes B a f) z

def averagedProduct {κ : ℝ} {N : ℕ} (i j : Fin (height κ)) (z : ProfiniteInt) : ℝ :=
  tableAverage (κ := κ) (N := N) fun a => weight (D a i) z * weight (A a j) z

def averagedCoefficient {κ : ℝ} {N : ℕ} (B : ℕ) (f : Family κ) (p : Nat.Primes) : ℝ := by
  classical
  exact tableAverage (N := N) fun a =>
    if p ∈ primes B a f then (p.val : ℝ) / (primes B a f).card else 0

def subsetAverageStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ b : ℕ, 64 ≤ 2 ^ b →
    ∀ᶠ N : ℕ in atTop, ∀ (k : Exponents κ N) (f : Family κ) (z : ProfiniteInt),
      (∑ v : Subsets k, subsetMass k v * weight (primes (2 ^ b) ⟨k, v⟩ f) z) =
        weight (primeBin (fullExponent b k f)) z

def inclusionStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ b : ℕ, 64 ≤ 2 ^ b →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (f : Family κ) (p : Nat.Primes),
      (∑ k : Exponents κ N, exponentMass k *
        (if p ∈ primeBin (fullExponent b k f) then (1 : ℝ) else 0)) ≤
          C / Real.log N ^ logarithmicDegree f

def coefficientStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (f : Family κ) (p : Nat.Primes),
      0 ≤ averagedCoefficient (N := N) B f p ∧ averagedCoefficient (N := N) B f p ≤ C

def factorStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 →
    ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin (height κ)), i.val + 1 = j.val →
      (∀ (g h : Finset Nat.Primes → ℝ),
        tableAverage (N := N) (fun a => g (D a i) * h (A a j)) =
          tableAverage (N := N) (fun a => g (D a i)) *
            tableAverage (N := N) (fun a => h (A a j))) ∧
      (∀ a a' : Table κ N, Disjoint (D a i) (A a' j))

def secondMomentStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
        (∀ f : Family κ,
          Integrable (fun z => averagedWeight (N := N) B f z ^ 2) ProfiniteInt.haar ∧
          (∫ z, averagedWeight (N := N) B f z ^ 2 ∂ProfiniteInt.haar) ≤ C) ∧
        (∀ (i j : Fin (height κ)), i.val + 1 = j.val →
          Integrable (fun z => averagedProduct (N := N) i j z ^ 2) ProfiniteInt.haar ∧
          (∫ z, averagedProduct (N := N) i j z ^ 2 ∂ProfiniteInt.haar) ≤ C)

end
end OrdinaryV89.CodingAveragedWeightsSpec
