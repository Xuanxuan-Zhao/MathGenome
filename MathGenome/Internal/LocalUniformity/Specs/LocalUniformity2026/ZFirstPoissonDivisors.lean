import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rows

namespace LocalUniformity.Eisenstein.FirstPoissonDivisorsSpec

open scoped BigOperators

noncomputable section

/-- The upper column cutoff before inserting the common-divisor sum. -/
def residualColumns (S : Set (Ideal Integer)) (T : ℝ) (C : NonzeroIdeal) :
    Set NonzeroIdeal :=
  {b | RowsSpec.GoodSquarefree S b ∧ CoeffSpec.Coprime C b ∧
    (Nat.card (Integer ⧸ (C.val * b.val)) : ℝ) ≤ T}

/-- Common divisors admitted by the outer cutoff of the positive form. -/
def compatibleFactors (S : Set (Ideal Integer)) (T : ℝ) (C : NonzeroIdeal) :
    Set NonzeroIdeal :=
  {t | RowsSpec.GoodSquarefree S t ∧ CoeffSpec.Coprime C t ∧
    (idealNorm C : ℝ) * idealNorm t ≤ 2 * T}

/-- The quotients whose product with the common divisor is a residual column. -/
def commonColumns (S : Set (Ideal Integer)) (T : ℝ) (C t : NonzeroIdeal) :
    Set NonzeroIdeal :=
  {x | ∃ h : t.val * x.val ≠ ⊥, (⟨t.val * x.val, h⟩ : NonzeroIdeal) ∈ residualColumns S T C}

/-- Recover the residual column from its quotient and common divisor. -/
def commonColumnProduct {S : Set (Ideal Integer)} {T : ℝ} {C t : NonzeroIdeal}
    (x : commonColumns S T C t) : NonzeroIdeal :=
  ⟨t.val * x.val.val, Classical.choose x.property⟩

def windowColumns (S : Set (Ideal Integer)) (u v L : ℝ) (C t : NonzeroIdeal) :
    Set NonzeroIdeal :=
  {x | RowsSpec.GoodSquarefree S x ∧
    (idealNorm C : ℝ) * idealNorm t * idealNorm x / L ∈ Set.Icc u v}

def residualColumnsFiniteStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (T : ℝ) (C : NonzeroIdeal), (residualColumns S T C).Finite

def compatibleFactorsFiniteStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (T : ℝ) (C : NonzeroIdeal), (compatibleFactors S T C).Finite

def commonColumnsFiniteStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (T : ℝ) (C t : NonzeroIdeal), (commonColumns S T C t).Finite

def windowColumnsFiniteStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (u v L : ℝ) (C t : NonzeroIdeal),
    0 < L → (windowColumns S u v L C t).Finite

def sumCommonColumnsStatement : Prop :=
  ∀ {S : Set (Ideal Integer)} {T : ℝ} (C : NonzeroIdeal)
    (G : NonzeroIdeal → NonzeroIdeal → ℂ),
    (∑ᶠ b : residualColumns S T C, ∑ᶠ c : residualColumns S T C,
      if CoeffSpec.Coprime b.val c.val then G b.val c.val else 0) =
    ∑ᶠ t : compatibleFactors S T C, ∑ᶠ x₁ : commonColumns S T C t.val,
      ∑ᶠ x₂ : commonColumns S T C t.val,
        (idealMobius t.val : ℂ) * G (commonColumnProduct x₁) (commonColumnProduct x₂)

def memCommonColumnsStatement : Prop :=
  ∀ {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} {T : ℝ}
    {C t x : NonzeroIdeal},
    ValidExclusions moduli S → t ∈ compatibleFactors S T C →
    (x ∈ commonColumns S T C t ↔ RowsSpec.GoodSquarefree S x ∧
      CoeffSpec.Coprime x t ∧ CoeffSpec.Coprime x C ∧
      (idealNorm C : ℝ) * idealNorm t * idealNorm x ≤ T)

def sumWindowColumnsStatement : Prop :=
  ∀ {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} {u v L : ℝ}
    {C t : NonzeroIdeal},
    ValidExclusions moduli S → 0 < L → t ∈ compatibleFactors S (v * L) C →
    ∀ G : NonzeroIdeal → ℂ,
      (∀ x, (¬ u ≤ (idealNorm C : ℝ) * idealNorm t * idealNorm x / L ∨
        ¬ CoeffSpec.Coprime x t ∨ ¬ CoeffSpec.Coprime x C) → G x = 0) →
      (∑ᶠ x : commonColumns S (v * L) C t, G x.val) =
        ∑ᶠ x : windowColumns S u v L C t, G x.val

end
end LocalUniformity.Eisenstein.FirstPoissonDivisorsSpec
