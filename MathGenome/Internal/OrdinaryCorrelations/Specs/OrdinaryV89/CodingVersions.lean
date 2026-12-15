import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRisk
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingInvariant

open Filter MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.CodingVersionsSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec CodingInvariantSpec

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}

abbrev initial (P : PrefixModel Ω) (H : ℕ) := P.toPrefixData.lowPrimeInformation H
abbrev reference (P : PrefixModel Ω) : @Measure Ω P.toPrefixData.completedSpace :=
  P.toPrefixData.reference.completion

def alphabet (O : Observable P) : Finset ℝ := O.finite_range.toFinset

abbrev Pattern (O : Observable P) (A : Finset ℤ) := (i : A) → ↥(alphabet O)

def pattern (O : Observable P) (A : Finset ℤ) (y : Ω) : Pattern O A :=
  fun i => ⟨letter O i y, by
    change letter O i y ∈ O.finite_range.toFinset
    rw [Set.Finite.mem_toFinset]
    exact ⟨shift P i y, rfl⟩⟩

def atom (O : Observable P) (j : ℤ) (A : Finset ℤ)
    (b : Pattern O A) (a : ↥(alphabet O)) : Ω → ℝ :=
  ({y | pattern O A y = b ∧ letter O j y = a.val} : Set Ω).indicator 1

/-- Joint table for the fixed revealed word and target, conditioned on initial data. -/
def jointMass (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ)
    (b : Pattern O A) (a : ↥(alphabet O)) : Ω → ℝ :=
  (reference P)[atom O j A b a | initial P H]

def tableMean (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ)
    (b : Pattern O A) (y : Ω) : ℝ :=
  (∑ a, a.val * jointMass O H j A b a y) / (∑ a, jointMass O H j A b a y)

def tablePrediction (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ) (y : Ω) : ℝ :=
  tableMean O H j A (pattern O A y) y

def tableRisk (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ) (y : Ω) : ℝ :=
  ∑ b : Pattern O A, ∑ a : ↥(alphabet O),
    jointMass O H j A b a y * (a.val - tableMean O H j A b y) ^ 2

def TableVersions : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ),
    (∀ j A b a, Measurable[initial P H] (jointMass O H j A b a)) ∧
    (∀ᵐ y ∂P.toPrefixData.reference, ∀ j A,
      (∀ b a, 0 ≤ jointMass O H j A b a y) ∧
      (∑ b : Pattern O A, ∑ a : ↥(alphabet O), jointMass O H j A b a y) = 1 ∧
      tablePrediction O H j A y = finitePrediction O H j A y ∧
      tableRisk O H j A y = finiteRisk O H j A y) ∧
    ∀ (k : Cutoff) (h : P.M k ≪ P.toPrefixData.reference),
      ∀ᵐ y ∂P.M k, ∀ j A,
        (∀ b a, jointMass O H j A b a y =
          (completedPrefix P.toPrefixData k h)[atom O j A b a | initial P H] y) ∧
        tablePrediction O H j A y =
          (completedPrefix P.toPrefixData k h)[letter O j | finiteInformation O H A] y ∧
        tableRisk O H j A y =
          (completedPrefix P.toPrefixData k h)[(fun x =>
            (letter O j x - tablePrediction O H j A x) ^ 2) | initial P H] y

def PoolReadable (H : ℕ) (C₀ : ℝ) : Prop :=
  ∀ p ∈ pool H C₀, (p.val : ℝ) ≤ H

def JointMeasurability : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ) (C₀ : ℝ), PoolReadable H C₀ →
    let m := (initial P H).prod (inferInstance : MeasurableSpace (Marks H C₀ × ℝ × ℝ))
    (∀ i : ℤ, Measurable[m] (fun x : Ω × Marks H C₀ × ℝ × ℝ =>
      i ∈ revealedIndices P H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2)) ∧
    (∀ i : ℤ, Measurable[m] (fun x : Ω × Marks H C₀ × ℝ × ℝ =>
      i ∈ scoreGroup P H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2)) ∧
    (∀ j, Measurable[(P.toPrefixData.completedSpace).prod
        (inferInstance : MeasurableSpace (Marks H C₀ × ℝ × ℝ))]
      (fun x : Ω × Marks H C₀ × ℝ × ℝ => tablePrediction O H j
        (revealedIndices P H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2) x.1)) ∧
    (∀ j, Measurable[m] (fun x : Ω × Marks H C₀ × ℝ × ℝ =>
      finiteRisk O H j (revealedIndices P H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2) x.1)) ∧
    (∀ j, Measurable[m] (fun x : Ω × Marks H C₀ × ℝ × ℝ =>
      riskDrop O H C₀ x.2.1 j x.1 x.2.2.1 x.2.2.2)) ∧
    Measurable[m] (fun x : Ω × Marks H C₀ × ℝ × ℝ =>
      (orderedScores P H C₀ x.2.1 x.1 x.2.2.1).length) ∧
    (∀ n : ℕ, Measurable[m] (fun x : Ω × Marks H C₀ × ℝ × ℝ =>
      (orderedScores P H C₀ x.2.1 x.1 x.2.2.1)[n]?.getD 0))

def SelectedVersions : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ) (C₀ : ℝ), PoolReadable H C₀ →
    ∀ (w : Marks H C₀) (ξ s : ℝ) (k : Cutoff) (h : P.M k ≪ P.toPrefixData.reference),
      let ν := completedPrefix P.toPrefixData k h
      let pred := fun j y => tablePrediction O H j (revealedIndices P H C₀ w y ξ s) y
      ∀ᵐ y ∂P.M k, ∀ j,
        pred j y = ν[letter O j | revelationInformation O H C₀ w ξ s] y ∧
        finiteRisk O H j (revealedIndices P H C₀ w y ξ s) y =
          ν[(fun x => (letter O j x - pred j x) ^ 2) | initial P H] y

def incrementEnergy (O : Observable P) (H : ℕ) (j : ℤ)
    (A B : Finset ℤ) : Ω → ℝ :=
  (reference P)[(fun x => (finitePrediction O H j B x - finitePrediction O H j A x) ^ 2) |
    initial P H]

/-- One conull set works for all fixed sets, finite chains, marks, offsets and thresholds. -/
def RiskComparisons : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ),
    ∀ᵐ y ∂P.toPrefixData.reference, ∀ j,
      (∀ A, finiteRisk O H j A y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ A, j ∈ A → finiteRisk O H j A y = 0) ∧
      (∀ A B, A ⊆ B →
        finiteRisk O H j B y ≤ finiteRisk O H j A y ∧
        finiteRisk O H j A y - finiteRisk O H j B y = incrementEnergy O H j A B y) ∧
      (∀ (n : ℕ) (A : ℕ → Finset ℤ), Monotone A →
        (∑ l ∈ Finset.range n, incrementEnergy O H j (A l) (A (l + 1)) y) ≤ 1) ∧
      ∀ (C₀ : ℝ) (w w' : Marks H C₀) (ξ : ℝ),
        Monotone (fun s => finiteRisk O H j (revealedIndices P H C₀ w y ξ s) y) ∧
        (w ≤ w' → ∀ s,
          finiteRisk O H j (revealedIndices P H C₀ w' y ξ s) y ≤
            finiteRisk O H j (revealedIndices P H C₀ w y ξ s) y) ∧
        (j = 0 → 0 < H → 0 < P.u y → ξ ∈ Set.Ico (0 : ℝ) 1 →
          (∀ p, 0 ≤ w p) → ∀ s ≤ 0, risk O H C₀ w y ξ s = 0)

def positivePrimes (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (w : Marks H C₀) (y : Ω) (i : ℤ) : Finset (pool H C₀) := by
  classical
  exact Finset.univ.filter fun p =>
    0 < w p ∧ ProfiniteInt.Divides p.val.val (P.z y + (i : ProfiniteInt))

def TiedGroups : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : PrefixModel Ω) (H : ℕ) (C₀ D₀ : ℝ),
    markProbability H D₀ ∈ Set.Icc 0 1 →
    ∀ᵐ w ∂marksLaw H C₀ D₀, ∀ y ξ s i,
      i ∈ scoreGroup P H C₀ w y ξ s →
      groupPrimes P H C₀ w y ξ s = positivePrimes P H C₀ w y i

def GroupDrops : Prop :=
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ),
    ∀ᵐ y ∂P.toPrefixData.reference, ∀ (C₀ : ℝ) (w : Marks H C₀) (ξ : ℝ),
      (∀ j s, 0 ≤ riskDrop O H C₀ w j y ξ s) ∧
      (∀ j, (∑ s ∈ scoreLevels P H C₀ w y ξ, riskDrop O H C₀ w j y ξ s) ≤ 1) ∧
      (∀ j s, riskDrop O H C₀ w j y ξ s = incrementEnergy O H j
        ((window P H y ξ).filter fun i => s < positionScore P H C₀ w y i)
        (revealedIndices P H C₀ w y ξ s) y) ∧
      (0 < H → 0 < P.u y → ξ ∈ Set.Ico (0 : ℝ) 1 → (∀ p, 0 ≤ w p) →
        finiteRisk O H 0 (window P H y ξ) y = 0 ∧
        ∀ t, integratedRisk O H C₀ w y ξ t =
          ∑ s ∈ scoreLevels P H C₀ w y ξ, riskDrop O H C₀ w 0 y ξ s * max (t - s) 0) ∧
      (w ≤ ·) ≤ (fun w' => ∀ t, integratedRisk O H C₀ w' y ξ t ≤
        integratedRisk O H C₀ w y ξ t)

end
end OrdinaryV89.CodingVersionsSpec
