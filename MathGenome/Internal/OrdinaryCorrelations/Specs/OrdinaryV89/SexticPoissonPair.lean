import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticMixedGauss
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdealSizes

namespace OrdinaryV89.SexticPoissonPair.Spec

open LocalUniformity.Eisenstein
open SexticSieveDefs.Spec (sixthPowerFreeValue matchingRadicalValue conductorValue)
open SexticSieveSymbols.Spec (differenceExponent)
open SexticMixedGauss.Spec (gaussValue normalizedTransformValue)

noncomputable section

def pairSum (Φ : ℝ → ℝ) (A : ℝ) (b b' : NonzeroIdeal) : ℂ :=
  ∑' x : Integer, sexticSymbol b x * star (sexticSymbol b' x) *
    (Φ (normSquared (embedding x) / A) : ℂ)

def dualRows (f : SchwartzMap ℂ ℂ) (T : ℝ) (χ : Integer → ℂ) : ℂ :=
  ∑' h : {h : Integer // h ≠ 0},
    star (χ h.val) * RadialSpec.profile (fourier f) (normSquared (embedding h.val) / T)

def dualSupport (f : SchwartzMap ℂ ℂ) (T : ℝ) (χ : Integer → ℂ) :
    Set {h : Integer // h ≠ 0} :=
  Function.support (fun h => star (χ h.val) *
    RadialSpec.profile (fourier f) (normSquared (embedding h.val) / T))

def divisorTerm (f : SchwartzMap ℂ ℂ) (A : ℝ) (I e : NonzeroIdeal)
    (χ : Integer → ℂ) : ℂ :=
  ((idealMobius e : ℂ) * (A : ℂ) * χ (normalizedGenerator e) *
    gaussValue I χ / ((idealNorm e : ℂ) * (Real.sqrt (idealNorm I : ℝ) : ℂ))) *
      dualRows f ((idealNorm I : ℝ) * idealNorm e / A) χ

def formula : Prop :=
  ∀ moduli S, ValidExclusions moduli S →
    ∀ b b' : NonzeroIdeal, IsGood S b.val → IsGood S b'.val →
      sixthPowerFreeValue b → sixthPowerFreeValue b' → b ≠ b' →
    ∃ M I d : NonzeroIdeal, M.val = matchingRadicalValue b b' ∧
      I.val = conductorValue b b' ∧ (∀ P, idealValuation P d = differenceExponent P b b') ∧
      ‖gaussValue I (sexticSymbol d)‖ = 1 ∧
      normalizedTransformValue I (sexticSymbol d) 0 = 0 ∧
      ∀ Φ f CΦ, SexticIdeals.Spec.majorantValue Φ f CΦ →
        ∀ A : ℝ, 1 ≤ A →
          pairSum Φ A b b' =
            ∑ᶠ e : {e : NonzeroIdeal // M.val ≤ e.val},
              divisorTerm f A I e.val (sexticSymbol d)

def dualCount : Prop :=
  ∀ Φ f CΦ, SexticIdeals.Spec.majorantValue Φ f CΦ →
    ∃ K : ℝ, 0 < K ∧ ∀ (T : ℝ) (χ : Integer → ℂ), 0 < T →
      (dualSupport f T χ).Finite ∧ (Nat.card (dualSupport f T χ) : ℝ) ≤ K * T ∧
      (CΦ * T < 1 → dualSupport f T χ = ∅)

def pairBound : Prop :=
  ∀ moduli S, ValidExclusions moduli S →
    ∀ Φ f CΦ, SexticIdeals.Spec.majorantValue Φ f CΦ →
    ∃ K : ℝ, 0 < K ∧ ∀ (b b' M I : NonzeroIdeal),
      IsGood S b.val → IsGood S b'.val → sixthPowerFreeValue b →
      sixthPowerFreeValue b' → b ≠ b' → M.val = matchingRadicalValue b b' →
      I.val = conductorValue b b' → ∀ A : ℝ, 1 ≤ A →
        ‖pairSum Φ A b b'‖ ≤ K * (idealDivisorCount M : ℝ) * Real.sqrt (idealNorm I : ℝ)

def sievePairBound : Prop :=
  ∀ moduli S, ValidExclusions moduli S →
    ∀ Φ f CΦ, SexticIdeals.Spec.majorantValue Φ f CΦ →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ (A B : ℝ), 1 ≤ A → 1 ≤ B →
        ∀ b b' : SexticSieveDefs.Spec.columnsValue S B, b ≠ b' →
          ‖pairSum Φ A b.val b'.val‖ ≤ K * (2 * A * B) ^ ε * B

end

end OrdinaryV89.SexticPoissonPair.Spec
