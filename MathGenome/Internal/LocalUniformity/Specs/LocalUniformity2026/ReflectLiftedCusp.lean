import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZLocalReflection
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZMellin

open scoped BigOperators

namespace LocalUniformity.Eisenstein.ReflectLiftedCuspSpec

open ZMaskSpec (localWeight shift)
open ZLocalReflectionSpec
open KubSpec (Group level reduce W)
open ZMellinSpec (CuspExpansion)
open Classical

noncomputable section

def frequencySupport {ι : Type*} [Fintype ι] {Q : ι → Type*}
    [∀ i, Zero (Q i)] (x : ∀ i, Q i) : Finset ι :=
  Finset.univ.filter fun i => x i ≠ 0

/-- The active primes of a Fourier tuple, as distinct nonzero ideals. -/
def activePrimes {S} {w : Integer} [Fintype (ZMaskSpec.movingPrimes S w)]
    (x : ∀ P : ZMaskSpec.movingPrimes S w, Integer ⧸ P.val.val) : Finset NonzeroIdeal :=
  (frequencySupport x).map ⟨Subtype.val, Subtype.val_injective⟩

def residueUnitType :=
  ∀ {P : NonzeroIdeal} (x : Integer ⧸ P.val),
    (Integer ⧸ P.val)ˣ

def residueUnit {P : NonzeroIdeal} (x : Integer ⧸ P.val) :
    (Integer ⧸ P.val)ˣ :=
  if hx : IsUnit x then hx.unit else 1

def localPhaseType :=
  ∀ (P : NonzeroIdeal) (u R v : (Integer ⧸ P.val)ˣ) (h : Integer), ℂ

def localPhase (P : NonzeroIdeal) (u R v : (Integer ⧸ P.val)ˣ) (h : Integer) : ℂ :=
  residuePhase P (-((↑(R⁻¹) : Integer ⧸ P.val) * ↑(u⁻¹) ^ 2 *
    ↑(v⁻¹) * Ideal.Quotient.mk P.val h))

def localMultiplierType :=
  ∀ (P : NonzeroIdeal) (u R v : (Integer ⧸ P.val)ˣ)
    (h : Integer), ℂ

def localMultiplier (P : NonzeroIdeal) (u R v : (Integer ⧸ P.val)ˣ)
    (h : Integer) : ℂ :=
  (localWeight P 2 ((u : Integer ⧸ P.val) * (v : Integer ⧸ P.val)))⁻¹ *
    localPhase P u R v h

def fixedUnitType :=
  ∀ (cF : Integer) (s : Finset NonzeroIdeal) (P : NonzeroIdeal),
    (Integer ⧸ P.val)ˣ

def fixedUnit (cF : Integer) (s : Finset NonzeroIdeal) (P : NonzeroIdeal) :
    (Integer ⧸ P.val)ˣ :=
  residueUnit (Ideal.Quotient.mk P.val (cF * complementaryProduct s P))

def levelUnitType :=
  ∀ (P : NonzeroIdeal), (Integer ⧸ P.val)ˣ

def levelUnit (P : NonzeroIdeal) : (Integer ⧸ P.val)ˣ :=
  residueUnit (Ideal.Quotient.mk P.val level)

def cuspWeightType :=
  ∀ (g : Group), ℂ

def cuspWeight (g : Group) : ℂ := W ![-g.val 1 0, g.val 0 0]

def cuspNumeratorType :=
  ∀ (g : Group), ℂ

def cuspNumerator (g : Group) : ℂ := embedding (g.val 0 0) / embedding (g.val 1 0)

def cuspPhaseType :=
  ∀ (g : Group) (h : Integer), ℂ

def cuspPhase (g : Group) (h : Integer) : ℂ :=
  phase (-(embedding h * embedding (g.val 1 1)) /
      (embedding level * embedding (g.val 1 0)))

def norm_localMultiplierStatement : Prop :=
  ∀ {moduli S} (hS : ValidExclusions moduli S)
    {P : NonzeroIdeal} (hp : P.val.IsPrime) (hs : P.val ∉ S)
    (u R v : (Integer ⧸ P.val)ˣ) (h : Integer),
    ‖localMultiplier P u R v h‖ = 1

def cuspWeight_ne_zeroStatement : Prop :=
  ∀ (g : Group), cuspWeight g ≠ 0

def active_shift_periodStatement : Prop :=
  ∀ {S} {w : Integer} {F : NonzeroIdeal}
    [Fintype (ZMaskSpec.movingPrimes S w)]
    (x : ∀ P : ZMaskSpec.movingPrimes S w, Integer ⧸ P.val.val)
    (ℓ₀ : Integer ⧸ F.val) (aF cF e : Integer)
    (hcF : cF ≠ 0) (he : e ≠ 0) (hL : normalizedGenerator F = cF * e)
    (hℓ₀ : Quotient.out ℓ₀ = aF * e)
    (r : NonzeroIdeal → Integer)
    (hr : ∀ P ∈ frequencySupport x, Ideal.Quotient.mk P.val.val (r P.val) = x P),
    ∃ b : Integer, shift (ℓ₀, x) =
      embedding aF / embedding cF +
        (∑ P ∈ activePrimes x,
          embedding (r P) / embedding (normalizedGenerator P)) + embedding b

def choose_active_liftsStatement : Prop :=
  ∀ {S : Set (Ideal Integer)} {w : Integer}
    [Fintype (ZMaskSpec.movingPrimes S w)]
    (x : ∀ P : ZMaskSpec.movingPrimes S w, Integer ⧸ P.val.val),
    ∃ r : NonzeroIdeal → Integer, ActiveFamily S w (activePrimes x) r ∧
      ∀ P ∈ frequencySupport x, Ideal.Quotient.mk P.val.val (r P.val) = x P

def scale_cuspExpansionStatement : Prop :=
  ∀ {θ : Hyperbolic.Coordinates → ℂ} {g g₀ : Group}
    (hθ : ThetaSpec.congruenceLaw θ)
    (hg : Matrix.SpecialLinearGroup.map reduce g = Matrix.SpecialLinearGroup.map reduce g₀)
    {d : Integer → ℂ} (hd : CuspExpansion θ g₀ d),
    CuspExpansion θ g (fun h => star (cuspWeight g / cuspWeight g₀) * d h)

/-- The reference matrix and fixed additive residue supplied for the active class. -/
def ReferenceMatrices (S : Set (Ideal Integer)) (w L aF cF t : Integer)
    (s : Finset NonzeroIdeal) (g₀ : Group) : Prop :=
  ∀ r : NonzeroIdeal → Integer, ActiveFamily S w s r →
      (∀ P ∈ s, fixedModulus L ^ 2 ∣ r P) →
      ∃ g : Group, g.val 0 0 = numerator aF cF s r ∧
        g.val 1 0 = denominator cF s ∧
        Matrix.SpecialLinearGroup.map reduce g = Matrix.SpecialLinearGroup.map reduce g₀ ∧
        Ideal.Quotient.mk (principal (level * cF)) (activeProduct s * t) =
          Ideal.Quotient.mk _ (g.val 1 1)

def lifted_cuspStatement : Prop :=
  ∀ {moduli S} (hS : ValidExclusions moduli S)
    {L w aF cF t : Integer} (hL : FixedSpec.Supported S L) (hR : level ∣ L)
    (hcF : cF ∣ L) (hac : IsCoprime aF cF) (s : Finset NonzeroIdeal)
    (g₀ : Group)
    (hmat : ReferenceMatrices S w L aF cF t s g₀),
    ∃ K : ℂ, ‖K‖ = ‖cuspWeight g₀‖⁻¹ ∧
      ∀ (r : NonzeroIdeal → Integer), ActiveFamily S w s r →
        ∃ (r' : NonzeroIdeal → Integer) (g : Group),
          (∀ P ∈ s, Ideal.Quotient.mk P.val (r' P) = Ideal.Quotient.mk P.val (r P) ∧
            fixedModulus L ^ 2 ∣ r' P) ∧
          g.val 1 0 = denominator cF s ∧ g.val 1 0 ≠ 0 ∧
          cuspNumerator g = embedding aF / embedding cF +
            ∑ P ∈ s, embedding (r' P) / embedding (normalizedGenerator P) ∧
          Matrix.SpecialLinearGroup.map reduce g = Matrix.SpecialLinearGroup.map reduce g₀ ∧
          ∀ h : Integer,
            star (cuspWeight g / cuspWeight g₀) * cuspPhase g h =
              K * fixedAdditiveFactor cF t h * ∏ P ∈ s,
                localMultiplier P (fixedUnit cF s P) (levelUnit P)
                  (residueUnit (Ideal.Quotient.mk P.val (r P))) h

/-- The same scalar applies to all Fourier tuples with the fixed active set.
The matrix fraction represents the original shift modulo the Eisenstein lattice. -/
def lifted_fourier_cuspStatement : Prop :=
  ∀ {moduli S} (hS : ValidExclusions moduli S) {w : Integer} {F : NonzeroIdeal}
    [Fintype (ZMaskSpec.movingPrimes S w)]
    (ℓ₀ : Integer ⧸ F.val) {aF cF e t : Integer}
    (hL : FixedSpec.Supported S (normalizedGenerator F)) (hR : level ∣ normalizedGenerator F)
    (hcF : cF ≠ 0) (he : e ≠ 0) (hac : IsCoprime aF cF)
    (hden : normalizedGenerator F = cF * e) (hnum : Quotient.out ℓ₀ = aF * e)
    (s : Finset NonzeroIdeal) (g₀ : Group)
    (hmat : ReferenceMatrices S w (normalizedGenerator F) aF cF t s g₀),
    ∃ K : ℂ, ‖K‖ = ‖cuspWeight g₀‖⁻¹ ∧
      ∀ (x : ∀ P : ZMaskSpec.movingPrimes S w, Integer ⧸ P.val.val),
        activePrimes x = s →
        ∃ (r' : NonzeroIdeal → Integer) (g : Group) (b : Integer),
          (∀ P ∈ frequencySupport x, Ideal.Quotient.mk P.val.val (r' P.val) = x P) ∧
          (∀ P ∈ s, fixedModulus (normalizedGenerator F) ^ 2 ∣ r' P) ∧
          g.val 1 0 = denominator cF s ∧ g.val 1 0 ≠ 0 ∧
          shift (ℓ₀, x) = cuspNumerator g + embedding b ∧
          Matrix.SpecialLinearGroup.map reduce g = Matrix.SpecialLinearGroup.map reduce g₀ ∧
          ∀ h : Integer,
            star (cuspWeight g / cuspWeight g₀) * cuspPhase g h =
              K * fixedAdditiveFactor cF t h * ∏ P ∈ frequencySupport x,
                localMultiplier P.val (fixedUnit cF s P.val) (levelUnit P.val)
                  (residueUnit (x P)) h

end
end LocalUniformity.Eisenstein.ReflectLiftedCuspSpec
