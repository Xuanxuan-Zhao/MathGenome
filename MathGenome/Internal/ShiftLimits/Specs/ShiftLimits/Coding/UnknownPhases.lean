import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPhase

open Filter MeasureTheory ProbabilityTheory
open OrdinaryV89
open CodingModelSpec CodingObservableSpec CodingTableSpec CodingTestsSpec
open CodingBackgroundSpec CodingRowsSpec CodingPhaseSingleSpec CodingPhaseSpec

namespace ShiftLimits.Coding.UnknownPhasesSpec

noncomputable section

/-- The law of all three test families given the information before the first-level
letters are reported. -/
def backgroundLawStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ᶠ N : ℕ in atTop, ∀ (a : Table κ N) {Ω : Type*} [MeasurableSpace Ω]
      (P : PrefixData Ω) (T : Cutoff),
      CodingInvariantSpec.ConstantConditionalLaw (P.M (longCutoff a T))
        (initialInformation P a) (CodingMessageSpec.testPhases P B a)
        (phaseLaw (CodingMessageSpec.testPrimesAt B a))

/-- Lemma 22.1, (ph1). The array may be a function of the actual message. -/
def firstStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : Table κ N) (T : Cutoff) (A : TestFamily)
        (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
        letI : NeZero (N * scale a) := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∀ f : ↥(FamilyAt B a A) → Word a Ω,
          (∀ v i, Measurable[information V a hκ] (fun y => f v y i)) →
          (∀ v y i, |f v y i| ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ)) →
          (∫ y, |discrepancy M.toPrefixData (FamilyAt B a A) (N * scale a) d f y|
            ∂M.M (longCutoff a T)) ≤ ε

/-- Lemma 22.1, (ph2). The intersection rows are normalized by `d*v*t/(N*P)`. -/
def pairStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : Table κ N) (T : Cutoff) (A A' : TestFamily), A ≠ A' →
        ∀ (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
        letI : NeZero (N * scale a) := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∀ f : ↥(FamilyAt B a A) → ↥(FamilyAt B a A') → Word a Ω,
          (∀ v t i, Measurable[information V a hκ] (fun y => f v t y i)) →
          (∀ v t y i, |f v t y i| ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ)) →
          (∫ y, |pairDiscrepancy M.toPrefixData (FamilyAt B a A) (FamilyAt B a A')
            (N * scale a) d f y| ∂M.M (longCutoff a T)) ≤ ε

/-- Lemma 22.1, (ph3). The factor in the row of step `d*v` is `W_{A'} - 1`. -/
def crossStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : Table κ N) (T : Cutoff) (A A' : TestFamily), A ≠ A' →
        ∀ (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
        letI : NeZero (N * scale a) := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∀ (hA' : (FamilyAt B a A').Nonempty) (f : ↥(FamilyAt B a A) → Word a Ω),
          (∀ v i, Measurable[information V a hκ] (fun y => f v y i)) →
          (∀ v y i, |f v y i| ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ)) →
          (∫ y, |crossAverage M.toPrefixData (FamilyAt B a A) (FamilyAt B a A')
            hA' (N * scale a) d f y| ∂M.M (longCutoff a T)) ≤ ε

/-- Lemma 22.1, (ph4). The pointwise majorant uses the block weight and the
final internal family `D_h`, both evaluated at the same translated point. -/
def weightedStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : Table κ N) (C : CodingCodeSpec.Block M ⟨N, hN⟩)
        (A : TestFamily),
        letI : NeZero (N * scale a) := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
        ∀ (hA : (FamilyAt B a A).Nonempty) (hD : (finalFamily a).Nonempty) (f : Word a Ω),
          (∀ i, Measurable[information V a hκ] (fun y => f y i)) →
          (∀ y i, |f y i| ≤ 2 * CodingCodeSpec.blockWeight C (M.z y + (i.val : ProfiniteInt)) *
            primeWeight ℝ (finalFamily a) hD (M.z y + (i.val : ProfiniteInt))) →
          (∫ y, |intervalAverage ℝ (N * scale a) (fun i =>
            (primeWeight ℝ (FamilyAt B a A) hA (M.z y + (i.val : ProfiniteInt)) - 1) * f y i)|
            ∂M.M (longCutoff a C.T)) ≤ ε

end

end ShiftLimits.Coding.UnknownPhasesSpec
