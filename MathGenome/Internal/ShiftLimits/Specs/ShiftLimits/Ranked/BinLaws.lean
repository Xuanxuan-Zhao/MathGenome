import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.BinIntensity
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.StickIntensity
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.MeasurableSpace.NCard

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ShiftLimits.BinLawsSpec

noncomputable section

/-- Each bin is an interval inside the retained range, with either choice at each endpoint. -/
def IsBinning {r : ℕ} (δ : ℝ) (B : Fin r → Set ℝ) : Prop :=
  (∀ j, B j ⊆ Ioc δ 1) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    ∀ j, ∃ a b : ℝ, B j = Icc a b ∨ B j = Ico a b ∨ B j = Ioc a b ∨ B j = Ioo a b

/-- Count each prime divisor once, with denominator `log N`. -/
def primeBinCounts {r : ℕ} (B : Fin r → Set ℝ) (N n : ℕ) : Fin r → ℕ := by
  classical
  exact fun j => {p ∈ n.primeFactors | BinIntensitySpec.piece N p ∈ B j}.card

/-- Each index of the ranked uniform-stick lengths is a separate piece. -/
def stickBinCounts {r : ℕ} (B : Fin r → Set ℝ) (a : ListsSpec.LengthSequence) : Fin r → ℕ :=
  fun j => {i | a i ∈ B j}.ncard

def mixedFactorial {r : ℕ} (k x : Fin r → ℕ) : ℕ :=
  ∏ j, (x j).descFactorial (k j)

abbrev Slots {r : ℕ} (k : Fin r → ℕ) := Σ j : Fin r, Fin (k j)

def binRectangle {r : ℕ} (B : Fin r → Set ℝ) (k : Fin r → ℕ) :
    Set (Fin (Fintype.card (Slots k)) → ℝ) :=
  {x | ∀ i, x i ∈ B (((Fintype.equivFin (Slots k)).symm i).1)}

def primeMoment {r : ℕ} (B : Fin r → Set ℝ) (k : Fin r → ℕ) (N : ℕ) : ℝ≥0∞ :=
  (N : ℝ≥0∞)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (mixedFactorial k (primeBinCounts B N n) : ℝ≥0∞)

def stickMoment {r : ℕ} (B : Fin r → Set ℝ) (k : Fin r → ℕ) : ℝ≥0∞ :=
  ∫⁻ a, (mixedFactorial k (stickBinCounts B a) : ℝ≥0∞)
    ∂(ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence)

def primePointMass {r : ℕ} (B : Fin r → Set ℝ) (x : Fin r → ℕ) (N : ℕ) : ℝ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => primeBinCounts B N n = x)).card / (N : ℝ)

def stickPointMass {r : ℕ} (B : Fin r → Set ℝ) (x : Fin r → ℕ) : ℝ :=
  (ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence).real
    {a | stickBinCounts B a = x}

def primeBinCountsType := type_of% @primeBinCounts
def stickBinCountsType := type_of% @stickBinCounts

def factorialMomentsStatement : Prop :=
  ∀ (δ : ℝ) (r : ℕ) (B : Fin r → Set ℝ), 0 < δ → δ < 1 → IsBinning δ B →
    ∀ k : Fin r → ℕ,
      (∀ N : ℕ, 0 < N →
        primeMoment B k N =
          BinIntensitySpec.distinctTupleMean δ N _ (binRectangle B k)) ∧
      stickMoment B k =
        BinIntensitySpec.simplexIntensity δ _ (binRectangle B k) ∧
      Tendsto (primeMoment B k) atTop (𝓝 (stickMoment B k))

/-- The mixed factorial moments determine the weights of every point in a finite box. -/
def factorialMomentsDetermineStatement : Prop :=
  ∀ (r M : ℕ) (p q : (Fin r → Fin (M + 1)) → ℝ),
    (∀ k : Fin r → Fin (M + 1),
      (∑ x, (mixedFactorial (fun i => (k i : ℕ)) (fun i => (x i : ℕ)) : ℝ) * p x) =
        ∑ x, (mixedFactorial (fun i => (k i : ℕ)) (fun i => (x i : ℕ)) : ℝ) * q x) →
    p = q

/-- Both laws lie on a common finite lattice and all their point masses converge. -/
def binLawsStatement : Prop :=
  ∀ (δ : ℝ) (r : ℕ) (B : Fin r → Set ℝ), 0 < δ → δ < 1 → IsBinning δ B →
    (∀ N n : ℕ, 1 < N → 1 ≤ n → n ≤ N → ∀ j, primeBinCounts B N n j ≤ ⌊δ⁻¹⌋₊) ∧
    (∀ᵐ a ∂(ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence),
      ∀ j, stickBinCounts B a j ≤ ⌊δ⁻¹⌋₊) ∧
    ∀ x : Fin r → ℕ,
      Tendsto (primePointMass B x) atTop (𝓝 (stickPointMass B x))

end

end ShiftLimits.BinLawsSpec
