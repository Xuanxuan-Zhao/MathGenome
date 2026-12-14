import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Start

open Filter
open scoped BigOperators Topology

namespace LocalUniformity.SchedSpec

noncomputable section

/-- Band endpoints indexed by the two structural bands, then the stages 1 through m. -/
def endpoints (b₁ B₁ b₂ B a X : ℝ) (m : ℕ) (t : ℕ → ℝ) (i : ℕ) : ℝ × ℝ :=
  if i = 0 then (Real.log X ^ b₁, Real.log X ^ B₁)
  else if i = 1 then (Real.log X ^ b₂, Real.log X ^ B)
  else if i = m + 1 then (Real.log X ^ a, Real.log X ^ (1 / 10 : ℝ))
  else (StartSpec.stageLength (t (i - 1)),
    StartSpec.stageLength (t (i - 1) + Real.sqrt (t (i - 1))))

def band (b₁ B₁ b₂ B a X : ℝ) (m : ℕ) (t : ℕ → ℝ) (i : ℕ) : Finset ℕ :=
  let e := endpoints b₁ B₁ b₂ B a X m t i
  completePrimeBand e.1 e.2

def productWeight (P : ℕ → Finset ℕ) (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ i ∈ s, bandWeight (P i) n

def secondMain (P : ℕ → Finset ℕ) (s : Finset ℕ) : ℝ :=
  ∏ i ∈ s, (1 + (harmonicMass (P i))⁻¹ -
    (∑ p ∈ P i, ((p : ℝ)⁻¹) ^ 2) / harmonicMass (P i) ^ 2)

def longMean (J : ShortInterval) (f : ℤ → ℝ) : ℝ :=
  (∑ n ∈ J.integers, f n) / J.length

def fixedExponents (b₁ B₁ b₂ B a : ℝ) : Prop :=
  1 / 10 < b₁ ∧ b₁ < B₁ ∧ B₁ < b₂ ∧ b₂ < B ∧ 0 < a ∧ a < 1 / 10

def scheduledAlong (X H : ℕ → ℝ) (m : ℕ → ℕ) (t : ℕ → ℕ → ℝ) : Prop :=
  DilSpec.TransferAdmissible X H ∧ Tendsto (fun j => t j 0) atTop atTop ∧
    ∀ᶠ j in atTop, StartSpec.IsSchedule (X j) (H j) (m j) (t j)

def bandAsymptoticsStatement : Prop :=
  ∀ b₁ B₁ b₂ B a : ℝ, fixedExponents b₁ B₁ b₂ B a →
  ∀ X H m t, scheduledAlong X H m t →
    let P := fun j => band b₁ B₁ b₂ B a (X j) (m j) (t j)
    let M := fun j i => harmonicMass (P j i)
    (∀ᶠ j in atTop,
      ((Finset.range (m j + 2) : Set ℕ).PairwiseDisjoint (P j)) ∧
      ∀ i < m j + 2, (P j i).Nonempty) ∧
    QuantSpec.Subpower atTop
      (fun j => ∏ i ∈ Finset.Ico 2 (m j + 1),
        (endpoints b₁ B₁ b₂ B a (X j) (m j) (t j) i).2)
      (fun j => Real.log (X j)) ∧
    Tendsto (fun j => M j 0) atTop (𝓝 (Real.log (B₁ / b₁))) ∧
    Tendsto (fun j => M j 1) atTop (𝓝 (Real.log (B / b₂))) ∧
    Tendsto (fun j => M j (m j + 1)) atTop (𝓝 (Real.log (1 / (10 * a)))) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ i : ℕ, 1 ≤ i → i < m j →
      |M j (i + 1) / Real.sqrt (t j i) - 1| ≤ ε) ∧
    Tendsto (fun j => ∑ i ∈ Finset.Ico 2 (m j + 1), (M j i)⁻¹) atTop (𝓝 0)

/-- Explicit errors valid for every subproduct. At length X(log X)^{O(1)}
the endpoint bounds give the stated X^{-1+o(1)} errors. Integers are
restricted to the positive part of the arithmetic domain. -/
def momentsStatement : Prop :=
  ∀ (P : ℕ → Finset ℕ) (s : Finset ℕ) (U : ℕ → ℝ),
    ((s : Set ℕ).PairwiseDisjoint P) →
    (∀ i ∈ s, (P i).Nonempty ∧ ∀ p ∈ P i, p.Prime ∧ (p : ℝ) ≤ U i) →
    ∀ J : ShortInterval, 0 ≤ J.v → 0 < J.length →
      let D := ∏ i ∈ s, U i
      let W := fun n : ℤ => productWeight P s n.toNat
      |longMean J W - 1| ≤ D / J.length ∧
      |longMean J (fun n => W n ^ 2) - secondMain P s| ≤ D ^ 2 / J.length

/-- The common exponent of the error bounds is fixed before the scale sequence,
the location range and the subproduct. -/
def scheduledMomentsStatement : Prop :=
  ∀ b₁ B₁ b₂ B a : ℝ, fixedExponents b₁ B₁ b₂ B a →
  ∃ E > (0 : ℝ), ∀ X H m t, scheduledAlong X H m t →
    ∀ A D : ℝ, 0 < A → A < D →
    ∀ k : ℝ, 0 ≤ k →
    ∀ᶠ j in atTop, ∀ Z : ℝ,
      X j * Real.log (X j) ^ (-k) ≤ Z → Z ≤ X j * Real.log (X j) ^ k →
      ∀ s ⊆ Finset.range (m j + 2),
      let P := band b₁ B₁ b₂ B a (X j) (m j) (t j)
      let J : ShortInterval := ⟨A * Z, (D - A) * Z⟩
      let W := fun n : ℤ => productWeight P s n.toNat
      |longMean J W - 1| ≤ Real.log (X j) ^ E / J.length ∧
      |longMean J (fun n => W n ^ 2) - secondMain P s| ≤
        Real.log (X j) ^ E / J.length

/-- All choices precede the scale sequence and the remainder. The estimate uses
the same initial test and inserts every harmonic band exactly once. -/
def insertionStatement.{u,v} : Prop :=
  ∀ bg C C₁ ρ η₁ : ℝ, 2 ≤ bg → 2 ≤ C → 2 ≤ C₁ → 0 < ρ → 0 < η₁ →
  ∃ G₀ b₁ B₁ b₂ B a A K : ℝ, ∃ s₀ : ℕ,
    G₀ = 100 * (C + 10) ∧ b₁ ≥ bg + 100 * (G₀ + C + 10) / ρ ∧
    fixedExponents b₁ B₁ b₂ B a ∧ B > C + 100 ∧ A > C₁ + 6 ∧
    K = 100 * (B + G₀ + C + 10) ∧ 2 ≤ s₀ ∧ a * ((s₀ : ℝ) - 1) > K + 2 ∧
    ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
      (basis : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
      AtomSpec.IsFixedObservable basis F →
    ∀ X H m t, scheduledAlong X H m t →
    ∀ r : ℕ → ArithmeticSequence,
    ∀ᶠ j in atTop, ∀ a₀ : DownSpec.Representative,
      let θ := StartSpec.stageLength (t j 0) / X j
      let P := band b₁ B₁ b₂ B a (X j) (m j) (t j)
      OneBounded (r j) →
      DownSpec.isUnitTest (AtomSpec.conjugateObservable F) θ (X j) 1 1 1 3 a₀ →
      η₁ ≤ ‖DownSpec.pairing θ (fun _ => 1) (fun _ => zeroExtend (r j)) a₀‖ →
      η₁ / 2 ≤ ‖DownSpec.pairing θ
        (fun n => productWeight P (Finset.range (m j + 2)) n.toNat)
        (fun _ => zeroExtend (r j)) a₀‖

end
end LocalUniformity.SchedSpec
