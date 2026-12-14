import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Theta
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCompleted

open scoped BigOperators

namespace LocalUniformity.Eisenstein.ZMaskSpec

open CompletedSpec Hyperbolic
open CuspSpec (coordinatesAt)
open Classical
noncomputable section

def movingPrimes (S : Set (Ideal Integer)) (w : Integer) :=
  {P : NonzeroIdeal // P.val.IsPrime ∧ P.val ∉ S ∧ w ∈ P.val}

def rowElement (k : NonzeroElement) {S} (f : GoodIdeal S) : Integer :=
  k.val * normalizedGenerator f.val ^ 4

def elementIdeal (x : Integer) (hx : x ≠ 0) : NonzeroIdeal :=
  ⟨principal x, hx ∘ Ideal.span_singleton_eq_bot.mp⟩

def exponent (P W : NonzeroIdeal) : Fin 6 :=
  ⟨idealValuation P.val W % 6, Nat.mod_lt _ (by decide)⟩

/-- The power of the residue character, with the nonunit set excluded also at zero. -/
def localWeight (P : NonzeroIdeal) (j : Fin 6) (x : Integer ⧸ P.val) : ℂ :=
  if x = 0 then 0 else residueSymbol 6 P x ^ j.val

def movingWeight {S : Set (Ideal Integer)} {w : Integer} (W : NonzeroIdeal) (h : Integer) : ℂ :=
  ∏ᶠ P : movingPrimes S w,
    localWeight P.val (exponent P.val W) (Ideal.Quotient.mk P.val.val h)

abbrev primaryCharacter {moduli S} (D : ResidueData moduli S) := ResidueCharacter D

def characterValue {moduli S} (D : ResidueData moduli S)
    (ξ : primaryCharacter D) (I : GoodIdeal S) : ℂ :=
  ξ (Additive.ofMul (Classical.epsilon (FixedSpec.Represents I.val)))

def Factorizes {moduli S} (D : ResidueData moduli S)
    (ξ ξ₀ : primaryCharacter D) (k : NonzeroElement) (f : GoodIdeal S) (W : NonzeroIdeal) : Prop :=
  ∀ I : GoodIdeal S, psiValue D ξ k f I =
    characterValue D ξ₀ I *
      movingWeight (S := S) (w := rowElement k f) W (normalizedGenerator I.val)

def movingPrimesFiniteStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (w : Integer), w ≠ 0 → Finite (movingPrimes S w)

def factorizationStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ : primaryCharacter D)
    (k : NonzeroElement) (f : GoodIdeal S),
    ∃ hw : rowElement k f ≠ 0, Finite (movingPrimes S (rowElement k f)) ∧
      ∃ ξ₀ : primaryCharacter D, Factorizes D ξ ξ₀ k f (elementIdeal _ hw)

def admissibleBase (h₀ : Integer) : Prop :=
  (∃ (u : Integerˣ) (m : ℕ), h₀ = (u : Integer) * ramifiedInteger ^ m) ∧ h₀ ≠ 0

def fixedPhase {S : Set (Ideal Integer)} {w : Integer} (W : NonzeroIdeal) (h₀ : Integer) : ℂ :=
  ∏ᶠ P : movingPrimes S w, (localWeight P.val (exponent P.val W)
    (Ideal.Quotient.mk P.val.val h₀))⁻¹

/-- The fixed mask on an S-supported modulus. -/
def IsMask {moduli S} (D : ResidueData moduli S) (ξ₀ : primaryCharacter D)
    (k : NonzeroElement) (f : GoodIdeal S) (W : NonzeroIdeal)
    (h₀ L : Integer) (φ : Integer ⧸ principal L → ℂ) : Prop :=
  (∀ I : GoodIdeal S, φ (Ideal.Quotient.mk _ (h₀ * normalizedGenerator I.val)) =
    characterValue D ξ₀ I * cubicSymbol I.val h₀ *
      fixedPhase (S := S) (w := rowElement k f) W h₀) ∧
  (∀ h : Integer, (¬ ∃ I : GoodIdeal S, h = h₀ * normalizedGenerator I.val) →
    φ (Ideal.Quotient.mk _ h) = 0) ∧
  ∀ a, ‖φ a‖ ≤ 1

def maskStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (h₀ : Integer), admissibleBase h₀ →
    ∃ (L : Integer) (hL : L ≠ 0), FixedSpec.Supported S L ∧ KubSpec.level ∣ L ∧
      normalizedGenerator (elementIdeal L hL) = L ∧
      ∀ (ξ₀ : primaryCharacter D) (k : NonzeroElement) (f : GoodIdeal S)
        (hw : rowElement k f ≠ 0), ∃ φ, IsMask D ξ₀ k f (elementIdeal _ hw) h₀ L φ

def multiplier {S : Set (Ideal Integer)} {w : Integer} (W : NonzeroIdeal) {L : Integer}
    (φ : Integer ⧸ principal L → ℂ) (h : Integer) : ℂ :=
  φ (Ideal.Quotient.mk _ h) * movingWeight (S := S) (w := w) W h

def selectionStatement : Prop :=
  ∀ {moduli S} (D : ResidueData moduli S) (ξ ξ₀ : primaryCharacter D)
    (k : NonzeroElement) (f : GoodIdeal S) (hw : rowElement k f ≠ 0)
    (h₀ L : Integer) (φ : Integer ⧸ principal L → ℂ),
    admissibleBase h₀ →
    Factorizes D ξ ξ₀ k f (elementIdeal _ hw) →
    IsMask D ξ₀ k f (elementIdeal _ hw) h₀ L φ →
    ∀ I : GoodIdeal S,
      multiplier (S := S) (w := rowElement k f) (elementIdeal _ hw) φ
          (h₀ * normalizedGenerator I.val) =
        psiValue D ξ k f I * cubicSymbol I.val h₀

/-- The coefficient identity at any base index supplied by the theta construction. -/
def signalAt (h₀ : Integer) : Prop :=
    ∀ {moduli S} (D : ResidueData moduli S) (ξ ξ₀ : primaryCharacter D)
      (k : NonzeroElement) (f : GoodIdeal S) (hw : rowElement k f ≠ 0)
      (L : Integer) (φ : Integer ⧸ principal L → ℂ),
      Factorizes D ξ ξ₀ k f (elementIdeal _ hw) →
      IsMask D ξ₀ k f (elementIdeal _ hw) h₀ L φ →
      ∀ (N : SquarefreeGoodIdeal S) (B : GoodIdeal S),
        let n := normalizedGenerator N.val.val
        let b := normalizedGenerator B.val
        ThetaSpec.coefficient h₀ (h₀ * n * b ^ 3) *
          multiplier (S := S) (w := rowElement k f) (elementIdeal _ hw) φ (h₀ * n * b ^ 3) =
        psiValue D ξ k f N.val * psiValue D ξ k f B ^ 3 *
          normalizedGaussSum N.val.val 2 * (‖embedding b‖ : ℂ)

def signalAtStatement : Prop :=
  ∀ h₀ : Integer, admissibleBase h₀ → ThetaSpec.signalAt h₀ → signalAt h₀

def signalStatement : Prop :=
  ∃ h₀ : Integer, admissibleBase h₀ ∧ signalAt h₀

def fourier (I : NonzeroIdeal) (φ : Integer ⧸ I.val → ℂ)
    (v : Integer ⧸ I.val) : ℂ :=
  (idealNorm I : ℂ)⁻¹ * ∑ᶠ x : Integer ⧸ I.val, φ x * residuePhase I (-(v * x))

def localFourier (P : NonzeroIdeal) (j : Fin 6) :=
  fourier P (localWeight P j)

def localFourierStatement : Prop :=
  ∀ (P : NonzeroIdeal), P.val.IsPrime → (6 : Integer) ∉ P.val →
    ∀ j : Fin 6,
      (j = 0 →
        ∀ v, localFourier P j v =
          if v = 0 then 1 - (idealNorm P : ℂ)⁻¹ else -(idealNorm P : ℂ)⁻¹) ∧
      (j ≠ 0 → localFourier P j 0 = 0 ∧
        ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ v, v ≠ 0 →
          localFourier P j v = ε * (Real.sqrt (idealNorm P : ℝ) : ℂ)⁻¹ *
            (localWeight P j v)⁻¹)

def fourierBoundStatement : Prop :=
  ∀ (I : NonzeroIdeal) (φ : Integer ⧸ I.val → ℂ), (∀ x, ‖φ x‖ ≤ 1) →
    ∀ v, ‖fourier I φ v‖ ≤ 1

abbrev shiftIndices (F : NonzeroIdeal) (S : Set (Ideal Integer)) (w : Integer) :=
  (Integer ⧸ F.val) × (∀ P : movingPrimes S w, Integer ⧸ P.val.val)

def shift {F : NonzeroIdeal} {S : Set (Ideal Integer)} {w : Integer} (ℓ : shiftIndices F S w) : ℂ :=
  embedding (Quotient.out ℓ.1) / embedding (normalizedGenerator F) +
    ∑ᶠ P : movingPrimes S w,
      embedding (Quotient.out (ℓ.2 P)) / embedding (normalizedGenerator P.val)

def shiftWeight {F : NonzeroIdeal} {S : Set (Ideal Integer)} {w : Integer} (W : NonzeroIdeal) (φ : Integer ⧸ F.val → ℂ)
    (ℓ : shiftIndices F S w) : ℂ :=
  fourier F φ ℓ.1 * ∏ᶠ P : movingPrimes S w, localFourier P.val (exponent P.val W) (ℓ.2 P)

def weightedTheta {F : NonzeroIdeal} {S : Set (Ideal Integer)} {w : Integer} (W : NonzeroIdeal) (φ : Integer ⧸ F.val → ℂ)
    (θ : Coordinates → ℂ) (p : Coordinates) : ℂ :=
  ∑ᶠ ℓ : shiftIndices F S w,
    shiftWeight W φ ℓ * θ (coordinatesAt (horizontal p + shift ℓ) (p 2))

def FourierMultiplier {F : NonzeroIdeal} {S : Set (Ideal Integer)} {w : Integer} (W : NonzeroIdeal) (φ : Integer ⧸ F.val → ℂ)
    (h : Integer) : ℂ :=
  φ (Ideal.Quotient.mk _ h) * movingWeight (S := S) (w := w) W h

def multiplierInversionStatement : Prop :=
  ∀ (F W : NonzeroIdeal) {S w}, w ≠ 0 → ∀ (φ : Integer ⧸ F.val → ℂ) (h : Integer),
    FourierMultiplier (S := S) (w := w) W φ h =
      ∑ᶠ ℓ : shiftIndices F S w, shiftWeight W φ ℓ * ZFourierSpec.characterAt h (shift ℓ)

def translatedThetaStatement : Prop :=
  ∀ (F W : NonzeroIdeal) {S w}, w ≠ 0 → ∀ (φ : Integer ⧸ F.val → ℂ)
    (θ : Coordinates → ℂ) (c : ℂ) (d : Integer → ℂ),
    (∀ p ∈ upper, Summable (fun h : ZTranslatesSpec.NonzeroIndex =>
        d h.val * ThetaSpec.infinityMode h.val p) ∧
      θ p = c * (p 2 : ℂ) ^ (2 - ZSeriesSpec.criticalParameter) +
        ∑' h : ZTranslatesSpec.NonzeroIndex, d h.val * ThetaSpec.infinityMode h.val p) →
    ∀ p ∈ upper, weightedTheta (S := S) (w := w) W φ θ p =
      FourierMultiplier (S := S) (w := w) W φ 0 * c *
        (p 2 : ℂ) ^ (2 - ZSeriesSpec.criticalParameter) +
      ∑' h : ZTranslatesSpec.NonzeroIndex,
        FourierMultiplier (S := S) (w := w) W φ h.val * d h.val *
          ThetaSpec.infinityMode h.val p

abbrev fourierType := (I : NonzeroIdeal) → (Integer ⧸ I.val → ℂ) → (Integer ⧸ I.val) → ℂ

abbrev localFourierType := (P : NonzeroIdeal) → Fin 6 → (Integer ⧸ P.val) → ℂ

abbrev shiftType := ∀ {F : NonzeroIdeal} {S : Set (Ideal Integer)} {w : Integer},
  shiftIndices F S w → ℂ

abbrev shiftWeightType := ∀ {F : NonzeroIdeal} {S : Set (Ideal Integer)} {w : Integer},
  NonzeroIdeal → (Integer ⧸ F.val → ℂ) → shiftIndices F S w → ℂ

abbrev weightedThetaType := ∀ {F : NonzeroIdeal} {S : Set (Ideal Integer)} {w : Integer},
  NonzeroIdeal → (Integer ⧸ F.val → ℂ) → (Coordinates → ℂ) → Coordinates → ℂ

end
end LocalUniformity.Eisenstein.ZMaskSpec
