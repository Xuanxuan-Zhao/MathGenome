import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZQuadratic

namespace LocalUniformity.Eisenstein.CoeffSpec

noncomputable section

def GValue (I : NonzeroIdeal) : ℂ :=
  star (sexticSymbol I 4) * QuadraticSpec.gammaValue (normalizedGenerator I)

def aValue (I : NonzeroIdeal) : ℂ :=
  star (angular (embedding (normalizedGenerator I))) * normalizedGaussSum I 2

/-- The denominator in the cubic symbol at the primary prime `-2`. -/
def twoIdeal : NonzeroIdeal :=
  ⟨principal (-2), by
    change Ideal.span ({(-2 : Integer)} : Set Integer) ≠ ⊥
    intro he
    have he' := Ideal.span_singleton_eq_bot.mp he
    exact (by decide : (-2 : Integer) ≠ 0) he'
  ⟩

abbrev Good (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (I : NonzeroIdeal) : Prop := ValidExclusions moduli S ∧ IsGood S I.val

def Squarefree (I : NonzeroIdeal) : Prop := ∀ P, idealValuation P I ≤ 1

abbrev Coprime (B C : NonzeroIdeal) : Prop := B.val ⊔ C.val = ⊤

def GType := NonzeroIdeal → ℂ

def aType := NonzeroIdeal → ℂ

def sexticReciprocityStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (B C : NonzeroIdeal),
    Good moduli S B → Good moduli S C → Coprime B C →
    sexticSymbol B (normalizedGenerator C) / sexticSymbol C (normalizedGenerator B) =
      QuadraticSpec.reciprocityValue (normalizedGenerator B) (normalizedGenerator C)

def sexticNegOneStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (I : NonzeroIdeal),
    Good moduli S I →
    sexticSymbol I (-1) =
      QuadraticSpec.reciprocityValue (normalizedGenerator I) (normalizedGenerator I)

def symbolFourStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (I : NonzeroIdeal),
    Good moduli S I → sexticSymbol I 4 = cubicSymbol twoIdeal (normalizedGenerator I)

def residuePhaseStatement : Prop :=
  ∃ f : QuadraticSpec.Residues 4 → ℂ,
    ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (I : NonzeroIdeal),
      Good moduli S I →
      IsUnit (QuadraticSpec.residue 4 (normalizedGenerator I)) ∧
      GValue I = f (QuadraticSpec.residue 4 (normalizedGenerator I)) ∧ ‖GValue I‖ = 1

def GMulStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (B C K : NonzeroIdeal),
    Good moduli S B → Good moduli S C → K.val = B.val * C.val →
    GValue K = GValue B * GValue C *
      QuadraticSpec.reciprocityValue (normalizedGenerator B) (normalizedGenerator C)

def primeGaussProductStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (P : NonzeroIdeal),
    Good moduli S P → P.val.IsPrime →
    normalizedGaussSum P 1 * normalizedGaussSum P 2 =
      -angular (embedding (normalizedGenerator P)) * GValue P

def gaussMulStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (B C K : NonzeroIdeal),
    Good moduli S B → Good moduli S C → Squarefree B → Squarefree C → Coprime B C →
    K.val = B.val * C.val → ∀ j : ℤ,
    normalizedGaussSum K j =
      residueSymbolPower 6 B j (normalizedGenerator C) *
        residueSymbolPower 6 C j (normalizedGenerator B) *
        normalizedGaussSum B j * normalizedGaussSum C j

def aNormStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (I : NonzeroIdeal),
    Good moduli S I → Squarefree I → ‖aValue I‖ = 1

def aGaussStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (I : NonzeroIdeal),
    Good moduli S I → Squarefree I →
    aValue I * normalizedGaussSum I 1 = (idealMobius I : ℂ) * GValue I

def aMulStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (B C K : NonzeroIdeal),
    Good moduli S B → Good moduli S C → Squarefree B → Squarefree C → Coprime B C →
    K.val = B.val * C.val →
    aValue K = aValue B * aValue C * sexticSymbol C (normalizedGenerator B) ^ 4

end

end LocalUniformity.Eisenstein.CoeffSpec
