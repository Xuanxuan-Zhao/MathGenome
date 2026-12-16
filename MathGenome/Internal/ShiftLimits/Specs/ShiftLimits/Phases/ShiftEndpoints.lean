import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase

open scoped BigOperators

namespace ShiftLimits.ShiftEndpointSpec

noncomputable section

/-- The prefix mean of a test on the signed integers. -/
def signedMean (N : ℕ) (F : ℤ → ℂ) : ℂ :=
  Phase.mean N (fun n ↦ F n)

/-- The arithmetic correlation with scalars subtracted after zero extension. -/
def centeredAverage {ι : Type*} [Fintype ι] (N : ℕ)
    (v : ι → Phase) (h : ι → ℤ) (c : ι → ℂ) : ℂ :=
  signedMean N fun n ↦ ∏ i, ((v i).zeroExtend (n + h i) - c i)

/-- The empirical path monomial, allowing a scalar to be subtracted at each site. -/
def pathAverage {ι : Type*} [Fintype ι] (N : ℕ)
    (v : ι → Phase) (h a : ι → ℤ) (c : ι → ℂ) : ℂ :=
  signedMean N fun n ↦ ∏ i, ((((v i).circleExtend (n + h i)) ^ a i : Circle) - c i)

def zeroExtendZpow : Prop :=
  ∀ (v : Phase) (a n : ℤ),
    (v ^ a).zeroExtend n =
      if 0 < n then (((v.circleExtend n) ^ a : Circle) : ℂ) else 0

def circleExtendZpow : Prop :=
  ∀ (v : Phase) (a n : ℤ), (v ^ a).circleExtend n = (v.circleExtend n) ^ a

def mixedAverageEq : Prop :=
  ∀ {ι : Type*} [Fintype ι] (N : ℕ) (v : ι → Phase) (h : ι → ℤ),
    centeredAverage N v h (fun _ ↦ 0) = Phase.mixedShiftAverage N v h

/-- Only the initial segment can distinguish the two conventions. -/
def conventionError : Prop :=
  ∀ {ι : Type*} [Fintype ι] (N : ℕ) (v : ι → Phase) (h a : ι → ℤ) (c : ι → ℂ),
    ‖centeredAverage N (fun i ↦ v i ^ a i) h c - pathAverage N v h a c‖ ≤
      2 * ((∑ i, (-h i).toNat : ℕ) : ℝ) * (∏ i, (1 + ‖c i‖)) / (N : ℝ)

/-- Translation changes at most twice the length of the translation in endpoint terms. -/
def translationError : Prop :=
  ∀ (N : ℕ) (F : ℤ → ℂ) (M : ℝ) (b : ℤ),
    (∀ n, ‖F n‖ ≤ M) →
      ‖signedMean N (fun n ↦ F (n + b)) - signedMean N F‖ ≤
        2 * (b.natAbs : ℝ) * M / (N : ℝ)

def centeredTranslationError : Prop :=
  ∀ {ι : Type*} [Fintype ι] (N : ℕ) (v : ι → Phase) (h : ι → ℤ) (c : ι → ℂ) (b : ℤ),
    ‖centeredAverage N v (fun i ↦ h i + b) c - centeredAverage N v h c‖ ≤
      2 * (b.natAbs : ℝ) * (∏ i, (1 + ‖c i‖)) / (N : ℝ)

def pathTranslationError : Prop :=
  ∀ {ι : Type*} [Fintype ι] (N : ℕ) (v : ι → Phase) (h a : ι → ℤ)
      (c : ι → ℂ) (b : ℤ),
    ‖pathAverage N v (fun i ↦ h i + b) a c - pathAverage N v h a c‖ ≤
      2 * (b.natAbs : ℝ) * (∏ i, (1 + ‖c i‖)) / (N : ℝ)

def signedMeanType := ℕ → (ℤ → ℂ) → ℂ
def centeredAverageType := ∀ {ι : Type*} [Fintype ι], ℕ → (ι → Phase) → (ι → ℤ) → (ι → ℂ) → ℂ
def pathAverageType := ∀ {ι : Type*} [Fintype ι], ℕ → (ι → Phase) → (ι → ℤ) → (ι → ℤ) → (ι → ℂ) → ℂ

end
end ShiftLimits.ShiftEndpointSpec
