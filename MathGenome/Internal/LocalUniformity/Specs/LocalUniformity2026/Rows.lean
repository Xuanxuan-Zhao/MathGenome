import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFixed
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCount

namespace LocalUniformity.Eisenstein.RowsSpec

open Classical
open scoped BigOperators ContDiff

noncomputable section

abbrev GoodSquarefree (S : Set (Ideal Integer)) (n : NonzeroIdeal) : Prop :=
  IsGood S n.val ∧ CoeffSpec.Squarefree n

def columnIndices (S : Set (Ideal Integer)) (Y : ℝ)
    (includeColumn : NonzeroIdeal → Prop) : Set NonzeroIdeal :=
  {n | GoodSquarefree S n ∧ (idealNorm n : ℝ) ≤ Y ∧ includeColumn n}

def outerIndices (S : Set (Ideal Integer)) (F : ℝ) : Set NonzeroIdeal :=
  {f | GoodSquarefree S f ∧ InDyadicBand F (idealNorm f : ℝ)}

def rowIndices (H : ℝ) : Set Integer :=
  {k | 0 < normSquared (embedding k) ∧ normSquared (embedding k) ≤ H}

def fixedValue {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (ξ : FixedSpec.Character M h) (n : NonzeroIdeal) : ℂ :=
  ξ (Additive.ofMul (Classical.epsilon (FixedSpec.Represents n)))

def rowSum {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : FixedSpec.Character M h)
    (W : ℝ → ℂ) (v X : ℝ) (includeColumn : NonzeroIdeal → Prop)
    (f : NonzeroIdeal) (k : Integer) : ℂ :=
  ∑ᶠ n : columnIndices S (v * X) includeColumn,
    CoeffSpec.aValue n.val * fixedValue ξ n.val *
      sexticSymbol n.val (k * normalizedGenerator f ^ 4) *
      W ((idealNorm n.val : ℝ) / X)

def energyWithColumns {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : FixedSpec.Character M h)
    (W : ℝ → ℂ) (v H X F : ℝ) (includeColumn : NonzeroIdeal → Prop) : ℝ :=
  (X * F)⁻¹ * ∑ᶠ f : outerIndices S F, ∑ᶠ k : rowIndices H,
    ‖rowSum S ξ W v X includeColumn f.val k.val‖ ^ 2

def energyType : Type :=
  ∀ {M : NonzeroIdeal} {h : M.val ≤ principal 3},
    Set (Ideal Integer) → FixedSpec.Character M h → (ℝ → ℂ) → ℝ → ℝ → ℝ → ℝ → ℝ

def energyValue : energyType :=
  fun S ξ W v H X F => energyWithColumns S ξ W v H X F (fun _ => True)

def excludedEnergyType : Type :=
  ∀ {M : NonzeroIdeal} {h : M.val ≤ principal 3},
    Set (Ideal Integer) → FixedSpec.Character M h → (ℝ → ℂ) → ℝ → ℝ → ℝ → ℝ →
    NonzeroIdeal → ℝ

def excludedEnergyValue : excludedEnergyType :=
  fun S ξ W v H X F r =>
    energyWithColumns S ξ W v H X F (fun n => CoeffSpec.Coprime n r)

def smoothSupported (I : CompactRatios) (W : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ W ∧ Function.support W ⊆ Set.Icc I.lower I.upper

def uniformNorm (W : ℝ → ℂ) : ℝ := ⨆ x, ‖W x‖

def shortVanishStatement : Prop :=
  ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (h : M.val ≤ principal 3),
    ValidExclusions moduli S → FixedSpec.AdmissibleModulus moduli S M →
    ∀ (ξ : FixedSpec.Character M h) (W : ℝ → ℂ), smoothSupported I W →
    ∀ H X F : ℝ, 0 < H → 0 < X → 1 ≤ F → X ≤ 1 → X < 1 / I.upper →
      energyValue S ξ W I.upper H X F = 0

def shortBoundStatement : Prop :=
  ∀ I : CompactRatios, ∃ C : ℝ, 0 < C ∧
    ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
      (M : NonzeroIdeal) (h : M.val ≤ principal 3),
      ValidExclusions moduli S → FixedSpec.AdmissibleModulus moduli S M →
      ∀ (ξ : FixedSpec.Character M h) (W : ℝ → ℂ), smoothSupported I W →
      ∀ H X F : ℝ, 0 < H → 0 < X → 1 ≤ F → X ≤ 1 →
        energyValue S ξ W I.upper H X F ≤ C * H * uniformNorm W ^ 2

def replacementEnergies {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : FixedSpec.Character M h)
    (W : ℝ → ℂ) (v H X F : ℝ) (r : NonzeroIdeal) : Set ℝ :=
  {e | ∃ j : NonzeroIdeal, r.val ≤ j.val ∧
    e = energyValue S ξ W v H (X / idealNorm j) (F * idealNorm j)}

def removeExclusionStatement : Prop :=
  ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (h : M.val ≤ principal 3),
    ValidExclusions moduli S → FixedSpec.AdmissibleModulus moduli S M →
    ∀ (ξ : FixedSpec.Character M h) (W : ℝ → ℂ), smoothSupported I W →
    ∀ H X F : ℝ, 0 < H → 0 < X → 1 ≤ F →
    ∀ r : NonzeroIdeal, GoodSquarefree S r →
      excludedEnergyValue S ξ W I.upper H X F r ≤
        (idealDivisorCount r : ℝ) ^ 2 *
          sSup (replacementEnergies S ξ W I.upper H X F r)

end
end LocalUniformity.Eisenstein.RowsSpec
