import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rows
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CompletedSquare

namespace LocalUniformity.Eisenstein.CubeZSpec

open CompletedSpec RowsSpec

noncomputable section

def jetBound (W : ℝ → ℂ) (K : ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 40 → ∀ x : ℝ, ‖iteratedDeriv j W x‖ ≤ K

def weightedTest (W : ℝ → ℂ) (x : ℝ) : ℂ := (Real.sqrt x : ℂ) * W x

def q (b : NonzeroIdeal) : ℝ := idealNorm b

def scaled (X : PositiveScale) (b : NonzeroIdeal) : PositiveScale :=
  ⟨X.val / max 1 (q b ^ 3), div_pos X.property (lt_of_lt_of_le zero_lt_one (le_max_left _ _))⟩

def cubeWeight {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f b : GoodIdeal S) : ℂ :=
  star (angular (embedding (normalizedGenerator b.val))) ^ 3 * psiValue D ξ k f b ^ 3

def pValue {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (k : NonzeroElement) (f : GoodIdeal S) {I : CompactRatios} (V : Test I)
    (X : PositiveScale) : ℂ :=
  ∑' n : SquarefreeGoodIdeal S,
    CoeffSpec.aValue n.val.val * psiValue D ξ k f n.val *
      V.val (q n.val.val / X.val) / (Real.sqrt (q n.val.val) : ℂ)

def normalizedMass {S : Set (Ideal Integer)} (H F : ℝ)
    (A : NonzeroElement → GoodIdeal S → ℂ) : ℝ :=
  F⁻¹ * ∑ᶠ f : outerIndices S F, ∑ᶠ k : CompletedSquareSpec.Rows H,
    ‖A k.val ⟨f.val, f.property.1.1⟩‖ ^ 2

/-- The cube of the cutoff, used directly to avoid a radical in the index predicates. -/
def cutoffCube (H X : ℝ) : ℝ := min X (X ^ 2 / H ^ 2)

def shortPart {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (H : ℝ) (X : PositiveScale) {I : CompactRatios} (V : Test I)
    (k : NonzeroElement) (f : GoodIdeal S) : ℂ :=
  ∑ᶠ b : {b : GoodIdeal S // q b.val ^ 3 ≤ cutoffCube H X.val},
    (idealMobius b.val.val : ℂ) * cubeWeight D ξ k f b.val / (q b.val.val : ℂ) *
      tValue D ξ k f V (scaled X b.val.val)

def largeEnergies {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
    (W : ℝ → ℂ) (v H : ℝ) (X : PositiveScale) (F : ℝ) : Set ℝ :=
  {e | ∃ b : GoodIdeal S, cutoffCube H X.val < q b.val ^ 3 ∧
    1 < (scaled X b.val).val ∧
    e = energyValue S ξ W v H (scaled X b.val).val F}

def energyIdentityStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
      (I : CompactRatios) (W : ℝ → ℂ) (V : Test I),
    V.val = weightedTest W →
    ∀ (H F : ℝ) (X : PositiveScale), 0 < F →
      energyValue S ξ W I.upper H X.val F =
        normalizedMass H F (fun k f => pValue D ξ k f V X)

def expansionStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
      (k : NonzeroElement) (f : GoodIdeal S) {I : CompactRatios} (V : Test I)
      (X : PositiveScale),
    tValue D ξ k f V X =
      ∑ᶠ b : GoodIdeal S,
        cubeWeight D ξ k f b / (q b.val : ℂ) * pValue D ξ k f V (scaled X b.val)

def inversionStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D)
      (k : NonzeroElement) (f : GoodIdeal S) {I : CompactRatios} (V : Test I)
      (X : PositiveScale),
    pValue D ξ k f V X =
      ∑ᶠ b : GoodIdeal S,
        (idealMobius b.val : ℂ) * cubeWeight D ξ k f b / (q b.val : ℂ) *
          tValue D ξ k f V (scaled X b.val)

def shortBoundStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D) (I : CompactRatios)
      (C₀ ε : ℝ), 1 ≤ C₀ → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ → ℂ), smoothSupported I W →
      ∀ (K d H F : ℝ) (X : PositiveScale), 0 ≤ K → jetBound W K →
        2 ≤ d → 1 ≤ H → 1 ≤ X.val → 1 ≤ F → H ≤ X.val * F → X.val * F ≤ d ^ C₀ →
        ∃ V : Test I, V.val = weightedTest W ∧
          normalizedMass H F (shortPart D ξ H X V) ≤
            C * d ^ ε * (H + H ^ 2 * F * cutoffCube H X.val / X.val) * K ^ 2

def cubeBoundStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : ResidueCharacter D) (I : CompactRatios)
      (C₀ ε : ℝ), 1 ≤ C₀ → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ → ℂ), smoothSupported I W →
      ∀ (K d H F : ℝ) (X : PositiveScale), 0 ≤ K → jetBound W K →
        2 ≤ d → 1 ≤ H → 1 ≤ X.val → 1 ≤ F → H ≤ X.val * F → X.val * F ≤ d ^ C₀ →
        energyValue S ξ W I.upper H X.val F ≤ C * d ^ ε *
          (X.val * F * K ^ 2 + sSup (largeEnergies D ξ W I.upper H X F))

end
end LocalUniformity.Eisenstein.CubeZSpec
