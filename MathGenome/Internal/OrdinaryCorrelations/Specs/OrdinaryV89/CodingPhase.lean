import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPhaseSingle
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCode

open Filter MeasureTheory

namespace OrdinaryV89.CodingPhaseSpec

open CodingModelSpec CodingObservableSpec CodingBackgroundSpec CodingTableSpec
open CodingTestsSpec CodingRowsSpec CodingPhaseSingleSpec

noncomputable section

abbrev FamilyAt {κ : ℝ} {N : ℕ} (B : ℕ) (a : Table κ N) (A : TestFamily) :=
  testPrimes B (scale a) A

def finalFamily {κ : ℝ} {N : ℕ} (a : Table κ N) :=
  intervalPrimes (4 * scale a)

abbrev Word {κ : ℝ} {N : ℕ} (a : Table κ N) (Ω : Type*) :=
  Ω → Fin (N * scale a) → ℝ

abbrev ReadableWord {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω}
    (V : Observable M) {κ : ℝ} {N : ℕ} (a : Table κ N) (hκ : 0 < κ) (f : Word a Ω) :=
  ∀ i, Measurable[information V a hκ] (fun y => f y i)

/-- The double prime average of the discrepancy between the intersection
row and the interval with the fixed dilate weight. -/
def pairDiscrepancy {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (F G : Finset Nat.Primes) (L d : ℕ) [NeZero L] [NeZero d]
    (f : ↥F → ↥G → Ω → Fin L → ℝ) (y : Ω) : ℝ :=
  (∑ v : ↥F, (∑ t : ↥G,
    haveI : NeZero (d * v.val.val * t.val.val) :=
      ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero)
        t.val.property.ne_zero⟩
    rowAverage ℝ L (d * v.val.val * t.val.val) (P.z y) (f v t y) -
      intervalAverage ℝ L (fun i => divisibilityWeight ℝ d (P.z y) i.val * f v t y i)) /
    (G.card : ℝ)) / (F.card : ℝ)

def crossAverage {Ω : Type*} [MeasurableSpace Ω] (P : PrefixData Ω)
    (F G : Finset Nat.Primes) (hG : G.Nonempty) (L d : ℕ) [NeZero L] [NeZero d]
    (f : ↥F → Ω → Fin L → ℝ) (y : Ω) : ℝ :=
  (∑ v : ↥F,
    haveI : NeZero (d * v.val.val) := ⟨Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero⟩
    rowAverage ℝ L (d * v.val.val) (P.z y) (fun i =>
      (primeWeight ℝ G hG (P.z y + (i.val : ProfiniteInt)) - 1) * f v y i)) / (F.card : ℝ)

def firstStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : Table κ N) (T : Cutoff) (A : TestFamily)
        (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
        letI : NeZero (N * scale a) := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∀ f : ↥(FamilyAt B a A) → Word a Ω,
          (∀ v, ReadableWord V a hκ (f v)) →
          (∀ v y i, |f v y i| ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ)) →
          (∫ y, |discrepancy M.toPrefixData (FamilyAt B a A) _ d f y|
            ∂M.M (longCutoff a T)) ≤ ε

def pairStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : Table κ N) (T : Cutoff) (A A' : TestFamily), A ≠ A' →
        ∀ (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
        letI : NeZero (N * scale a) := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∀ f : ↥(FamilyAt B a A) → ↥(FamilyAt B a A') → Word a Ω,
          (∀ v t, ReadableWord V a hκ (f v t)) →
          (∀ v t y i, |f v t y i| ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ)) →
          (∫ y, |pairDiscrepancy M.toPrefixData (FamilyAt B a A) (FamilyAt B a A') _ d f y|
            ∂M.M (longCutoff a T)) ≤ ε

def crossStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : Table κ N) (T : Cutoff) (A A' : TestFamily), A ≠ A' →
        ∀ (d : ℕ) (hd : 0 < d), d ∈ insert 1 E →
        letI : NeZero (N * scale a) := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
        letI : NeZero d := ⟨hd.ne'⟩
        ∀ (hG : (FamilyAt B a A').Nonempty) (f : ↥(FamilyAt B a A) → Word a Ω),
          (∀ v, ReadableWord V a hκ (f v)) →
          (∀ v y i, |f v y i| ≤ 2 * (N : ℝ) ^ (1 / 8 : ℝ)) →
          (∫ y, |crossAverage M.toPrefixData (FamilyAt B a A) (FamilyAt B a A') hG _ d f y|
            ∂M.M (longCutoff a T)) ≤ ε

def weightedStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ (hN : 0 < N) (a : Table κ N) (C : CodingCodeSpec.Block M ⟨N, hN⟩)
        (A : TestFamily),
        letI : NeZero (N * scale a) := ⟨Nat.mul_ne_zero hN.ne' (by unfold scale; positivity)⟩
        ∀ (hF : (FamilyAt B a A).Nonempty) (hD : (finalFamily a).Nonempty)
          (f : Word a Ω),
          ReadableWord V a hκ f →
          (∀ y i, |f y i| ≤ 2 * CodingCodeSpec.blockWeight C (M.z y + (i.val : ProfiniteInt)) *
            primeWeight ℝ (finalFamily a) hD (M.z y + (i.val : ProfiniteInt))) →
          (∫ y, |intervalAverage ℝ (N * scale a) (fun i =>
            (primeWeight ℝ (FamilyAt B a A) hF (M.z y + (i.val : ProfiniteInt)) - 1) * f y i)|
            ∂M.M (longCutoff a C.T)) ≤ ε

end
end OrdinaryV89.CodingPhaseSpec
