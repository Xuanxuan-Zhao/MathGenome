import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZMask

open scoped BigOperators

namespace LocalUniformity.Eisenstein.ZLocalReflectionSpec

open Classical
open KubSpec (Group level reduce W)
open ZMaskSpec (localFourier localWeight movingPrimes)

noncomputable section

/-- The three reflected local factors. The nonprincipal powers are extended
by zero on the zero residue, including for negative exponents. -/
def localFactor (P : NonzeroIdeal) (j : Fin 6) (x : Integer ⧸ P.val) : ℂ :=
  if j = 4 then
    (Real.sqrt (idealNorm P : ℝ) : ℂ)⁻¹ *
      (-1 + if x = 0 then (idealNorm P : ℂ) else 0)
  else
    (if j = 0 then (Real.sqrt (idealNorm P : ℝ) : ℂ)⁻¹ else 1) *
      (localWeight P (j + 2) x)⁻¹

def localFactorType := (P : NonzeroIdeal) → Fin 6 → (Integer ⧸ P.val) → ℂ

/-- The active sum includes the cubic factor from the conjugated multiplier
and the additive phase after expressing the inverse residue as a unit. -/
def activeSum (P : NonzeroIdeal) (j : Fin 6) (u R : (Integer ⧸ P.val)ˣ)
    (h : Integer ⧸ P.val) : ℂ :=
  ∑ᶠ v : (Integer ⧸ P.val)ˣ, localFourier P j (v : Integer ⧸ P.val) *
    (localWeight P 2 ((u : Integer ⧸ P.val) * (v : Integer ⧸ P.val)))⁻¹ *
    residuePhase P (-(((R⁻¹ : (Integer ⧸ P.val)ˣ) : Integer ⧸ P.val) * ((u⁻¹ : (Integer ⧸ P.val)ˣ) : Integer ⧸ P.val) ^ 2 *
      ((v⁻¹ : (Integer ⧸ P.val)ˣ) : Integer ⧸ P.val) * h))

def localSumsStatement : Prop :=
  ∀ (P : NonzeroIdeal), P.val.IsPrime → (6 : Integer) ∉ P.val →
    ∀ j : Fin 6,
      (localFourier P j 0 ≠ 0 → j = 0) ∧ ‖localFourier P j 0‖ ≤ 1 ∧
      ∀ u R : (Integer ⧸ P.val)ˣ, ∃ A : ℂ, ‖A‖ ≤ 1 ∧
        ∀ h, activeSum P j u R h = A * localFactor P j h

def reduceFractionStatement : Prop :=
  ∀ (L ℓ₀ : Integer), L ≠ 0 →
    ∃ (aF cF d : Integer), cF ≠ 0 ∧ d ≠ 0 ∧ IsCoprime aF cF ∧
      L = cF * d ∧ ℓ₀ = aF * d

def activeProduct (s : Finset NonzeroIdeal) : Integer :=
  ∏ P ∈ s, normalizedGenerator P

def complementaryProduct (s : Finset NonzeroIdeal) (P : NonzeroIdeal) : Integer :=
  activeProduct (s.erase P)

def denominator (cF : Integer) (s : Finset NonzeroIdeal) : Integer :=
  cF * activeProduct s

def numerator (aF cF : Integer) (s : Finset NonzeroIdeal)
    (ℓ : NonzeroIdeal → Integer) : Integer :=
  aF * activeProduct s + cF * ∑ P ∈ s, complementaryProduct s P * ℓ P

def fixedModulus (L : Integer) : Integer := level * L ^ 2

/-- The active set is a finite set of distinct moving prime ideals. A residue
in this set must be nonzero. Extra values of the lift function are ignored. -/
def ActiveFamily (S : Set (Ideal Integer)) (w : Integer)
    (s : Finset NonzeroIdeal) (ℓ : NonzeroIdeal → Integer) : Prop :=
  ∀ P ∈ s, P.val.IsPrime ∧ P.val ∉ S ∧ w ∈ P.val ∧ ℓ P ∉ P.val

def reducedShiftStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    ∀ (w L aF cF : Integer), FixedSpec.Supported S L → cF ∣ L → IsCoprime aF cF →
      ∀ (s : Finset NonzeroIdeal) (ℓ : NonzeroIdeal → Integer), ActiveFamily S w s ℓ →
        let a := numerator aF cF s ℓ
        let c := denominator cF s
        c ≠ 0 ∧ IsCoprime a c ∧
        embedding a / embedding c = embedding aF / embedding cF +
          ∑ P ∈ s, embedding (ℓ P) / embedding (normalizedGenerator P)

def liftStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (w L : Integer), FixedSpec.Supported S L → level ∣ L →
    ∀ (s : Finset NonzeroIdeal) (ℓ : NonzeroIdeal → Integer), ActiveFamily S w s ℓ →
      ∃ ℓ' : NonzeroIdeal → Integer, ∀ P ∈ s,
        Ideal.Quotient.mk P.val (ℓ' P) = Ideal.Quotient.mk P.val (ℓ P) ∧
        fixedModulus L ^ 2 ∣ ℓ' P

/-- A representative for the additive phase at the fixed primes. -/
def fixedAdditiveFactor (cF t h : Integer) : ℂ :=
  phase (embedding (-(h * t)) / embedding (level * cF))

/-- Uniform choices of the bottom right entry and of the fixed additive
residue. A single pair of fixed representatives works for each class of r. -/
def matrixChoiceStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    ∀ (L aF cF : Integer), FixedSpec.Supported S L → level ∣ L →
      cF ∣ L → IsCoprime aF cF →
      ∀ ρ : Integer ⧸ principal (fixedModulus L ^ 2),
        ∃ (g₀ : Group) (t : Integer ⧸ principal (level * cF)),
          ∀ (w : Integer) (s : Finset NonzeroIdeal) (ℓ : NonzeroIdeal → Integer),
            ActiveFamily S w s ℓ → (∀ P ∈ s, fixedModulus L ^ 2 ∣ ℓ P) →
            Ideal.Quotient.mk _ (activeProduct s) = ρ →
            let a := numerator aF cF s ℓ
            let c := denominator cF s
            ∃ g : Group, g.val 0 0 = a ∧ g.val 1 0 = c ∧
              Matrix.SpecialLinearGroup.map reduce g = Matrix.SpecialLinearGroup.map reduce g₀ ∧
              Ideal.Quotient.mk (principal (level * cF)) (activeProduct s * Quotient.out t) =
                Ideal.Quotient.mk _ (g.val 1 1)

/-- Residue-field form of the additive CRT identity. Here u is the image of
c/p, v the active lift, and the image of R is inverted separately. -/
def additiveCRTStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    ∀ (w L aF cF : Integer), FixedSpec.Supported S L → level ∣ L →
      cF ∣ L → IsCoprime aF cF →
      ∀ (s : Finset NonzeroIdeal) (ℓ : NonzeroIdeal → Integer), ActiveFamily S w s ℓ →
        ∀ (δ t : Integer),
          (denominator cF s ∣ numerator aF cF s ℓ * δ - 1) →
          (level * cF ∣ activeProduct s * t - δ) →
          ∀ (u v R : ∀ P : NonzeroIdeal, (Integer ⧸ P.val)ˣ),
            (∀ P ∈ s,
              (u P : Integer ⧸ P.val) = Ideal.Quotient.mk P.val (cF * complementaryProduct s P) ∧
              (v P : Integer ⧸ P.val) = Ideal.Quotient.mk P.val (ℓ P) ∧
              (R P : Integer ⧸ P.val) = Ideal.Quotient.mk P.val level) →
            ∀ h : Integer, phase (embedding (-(h * δ)) / embedding (level * denominator cF s)) =
              fixedAdditiveFactor cF t h * ∏ P ∈ s, residuePhase P
                (-((↑((R P)⁻¹) : Integer ⧸ P.val) * ↑((u P)⁻¹) ^ 2 *
                  ↑((v P)⁻¹) * Ideal.Quotient.mk P.val h))

/-- The fixed cubic scalar is uniform over the moving lifts and products
having the same fixed residue. The moving powers are the cubic part of
the sextic symbols in the reflected expansion. -/
def kubotaFactorStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    ∀ (L aF cF : Integer), FixedSpec.Supported S L → level ∣ L →
      cF ∣ L → IsCoprime aF cF →
      ∀ ρ : Integer ⧸ principal (fixedModulus L ^ 2), ∃ A : ℂ, ‖A‖ = 1 ∧
        ∀ (w : Integer) (s : Finset NonzeroIdeal) (ℓ : NonzeroIdeal → Integer),
          ActiveFamily S w s ℓ → (∀ P ∈ s, fixedModulus L ^ 2 ∣ ℓ P) →
          Ideal.Quotient.mk _ (activeProduct s) = ρ →
          W ![-denominator cF s, numerator aF cF s ℓ] =
            A * ∏ P ∈ s, localWeight P 2 (Ideal.Quotient.mk P.val
              (cF * complementaryProduct s P * ℓ P))

/-- Transport the constant and all coefficients of the translated expansion
using the actual theta congruence law. -/
def transportStatement : Prop :=
  ∀ (θ : Hyperbolic.Coordinates → ℂ), ThetaSpec.congruenceLaw θ →
    ∀ (g g₀ : Group), Matrix.SpecialLinearGroup.map reduce g =
      Matrix.SpecialLinearGroup.map reduce g₀ →
      ∀ (b : ℂ) (d : Integer → ℂ),
        (∀ p ∈ Hyperbolic.upper, θ (ZSeriesSpec.integralAction g₀ p) =
          b * (p 2 : ℂ) ^ (2 - ZSeriesSpec.criticalParameter) +
            ∑' h : ZTranslatesSpec.NonzeroIndex, d h.val * ZTranslatesSpec.mode h.val p) →
        let A := star (W ![-g.val 1 0, g.val 0 0] / W ![-g₀.val 1 0, g₀.val 0 0])
        ∀ p ∈ Hyperbolic.upper, θ (ZSeriesSpec.integralAction g p) =
          (A * b) * (p 2 : ℂ) ^ (2 - ZSeriesSpec.criticalParameter) +
            ∑' h : ZTranslatesSpec.NonzeroIndex, (A * d h.val) * ZTranslatesSpec.mode h.val p

/-- The joint collection of reference matrices and fixed phases is finite
at a fixed mask period, independently of moving primes and exponents. -/
def finiteReferencesStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    ∀ L : Integer, FixedSpec.Supported S L → level ∣ L →
      ∃ G : Finset Group, ∃ T : Finset (Integer → ℂ),
        ∀ (ℓ₀ : Integer ⧸ principal L), ∃ (aF cF d : Integer),
          cF ≠ 0 ∧ d ≠ 0 ∧ IsCoprime aF cF ∧ L = cF * d ∧ Quotient.out ℓ₀ = aF * d ∧
          ∀ ρ : Integer ⧸ principal (fixedModulus L ^ 2),
            ∃ g₀ ∈ G, ∃ t : Integer ⧸ principal (level * cF),
              fixedAdditiveFactor cF (Quotient.out t) ∈ T ∧
              ∀ (w : Integer) (s : Finset NonzeroIdeal) (ℓ : NonzeroIdeal → Integer),
                ActiveFamily S w s ℓ → (∀ P ∈ s, fixedModulus L ^ 2 ∣ ℓ P) →
                Ideal.Quotient.mk _ (activeProduct s) = ρ →
                ∃ g : Group, g.val 0 0 = numerator aF cF s ℓ ∧
                  g.val 1 0 = denominator cF s ∧
                  Matrix.SpecialLinearGroup.map reduce g = Matrix.SpecialLinearGroup.map reduce g₀ ∧
                  Ideal.Quotient.mk (principal (level * cF)) (activeProduct s * Quotient.out t) =
                    Ideal.Quotient.mk _ (g.val 1 1)

/-- The nonzero local frequencies for a fixed active set. -/
abbrev ActiveFrequencies (s : Finset NonzeroIdeal) :=
  ∀ P : s, (Integer ⧸ P.val.val)ˣ

/-- With one reference matrix and one fixed additive residue, summing the
actual translated coefficient multipliers gives the product of local factors.
The scalar `B` can include the fixed Fourier weight and all inactive weights. -/
def activeCoefficientsStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    ∀ (w L aF cF : Integer), FixedSpec.Supported S L → level ∣ L →
      cF ∣ L → IsCoprime aF cF →
      ∀ (s : Finset NonzeroIdeal) (j : s → Fin 6)
        (g₀ : Group) (t : Integer ⧸ principal (level * cF))
        (lifts : ActiveFrequencies s → NonzeroIdeal → Integer)
        (g : ActiveFrequencies s → Group),
        (∀ v, ActiveFamily S w s (lifts v)) →
        (∀ v P, P ∈ s → fixedModulus L ^ 2 ∣ lifts v P) →
        (∀ v (P : s),
          Ideal.Quotient.mk P.val.val (lifts v P.val) = (v P : Integer ⧸ P.val.val)) →
        (∀ v, (g v).val 0 0 = numerator aF cF s (lifts v) ∧
          (g v).val 1 0 = denominator cF s ∧
          Matrix.SpecialLinearGroup.map reduce (g v) = Matrix.SpecialLinearGroup.map reduce g₀ ∧
          Ideal.Quotient.mk (principal (level * cF)) (activeProduct s * Quotient.out t) =
            Ideal.Quotient.mk _ ((g v).val 1 1)) →
        ∀ (B : ℂ), ‖B‖ ≤ 1 → ∃ A : ℂ, ‖A‖ ≤ 1 ∧
          ∀ (d₀ : Integer → ℂ) (h : Integer),
            B * (∑ᶠ v : ActiveFrequencies s,
              (∏ P : s, localFourier P.val (j P) (v P : Integer ⧸ P.val.val)) *
              (star (W ![-(g v).val 1 0, (g v).val 0 0] /
                W ![-g₀.val 1 0, g₀.val 0 0]) * d₀ h) *
              phase (embedding (-(h * (g v).val 1 1)) / embedding (level * denominator cF s))) =
            A * (d₀ h * fixedAdditiveFactor cF (Quotient.out t) h) *
              ∏ P : s, localFactor P.val (j P) (Ideal.Quotient.mk P.val.val h)

end
end LocalUniformity.Eisenstein.ZLocalReflectionSpec
