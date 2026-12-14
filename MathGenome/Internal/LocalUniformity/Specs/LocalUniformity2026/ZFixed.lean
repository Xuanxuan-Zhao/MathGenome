import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCoeff
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FiniteFourier
import Mathlib.Algebra.Group.Subgroup.Ker

namespace LocalUniformity.Eisenstein.FixedSpec

noncomputable section
open scoped BigOperators

/-- A fixed modulus containing the excluded primes and the supplementary moduli.
The factor 16 permits computing the supplementary quadratic sign at 2
directly from the norm modulo 16. -/
def AdmissibleModulus (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) : Prop :=
  M.val ≤ principal 16 ∧ M.val ≤ principal 9 ∧
  (∀ P ∈ S, M.val ≤ P) ∧ (∀ D ∈ moduli, M.val ≤ D) ∧
  ∀ P : Ideal Integer, P.IsPrime → M.val ≤ P → P ∈ S

abbrev PrimaryResidues (M : NonzeroIdeal) (h : M.val ≤ principal 3) :=
  (Units.map (Ideal.Quotient.factor h).toMonoidHom).ker

abbrev Character (M : NonzeroIdeal) (h : M.val ≤ principal 3) :=
  AddChar (Additive (PrimaryResidues M h)) ℂ

def Represents {M : NonzeroIdeal} {h : M.val ≤ principal 3}
    (I : NonzeroIdeal) (v : PrimaryResidues M h) : Prop :=
  Ideal.Quotient.mk M.val (normalizedGenerator I) = ((v.val : (Integer ⧸ M.val)ˣ) : _)

def Supported (S : Set (Ideal Integer)) (w : Integer) : Prop :=
  w ≠ 0 ∧ ∀ P : Ideal Integer, P.IsPrime → w ∈ P → P ∈ S

def modulusStatement : Prop :=
  ∀ moduli S, ValidExclusions moduli S →
    ∃ M : NonzeroIdeal, AdmissibleModulus moduli S M ∧ M.val ≤ principal 3

def representativesStatement : Prop :=
  ∀ moduli S M (h : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    Finite (PrimaryResidues M h) ∧
      (∀ I, IsGood S I.val → ∃ v : PrimaryResidues M h, Represents I v) ∧
      (∀ v : PrimaryResidues M h, ∃ I, IsGood S I.val ∧ Represents I v)

def charactersStatement : Prop :=
  ∀ moduli S M (h : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ w, Supported S w → ∃ χ : Character M h,
      ∀ I (v : PrimaryResidues M h), IsGood S I.val → Represents I v →
        χ (Additive.ofMul v) = sexticSymbol I w

def expansionStatement : Prop :=
  ∀ moduli S M (h : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ (f : PrimaryResidues M h → ℂ) (B : ℝ), (∀ v, ‖f v‖ ≤ B) →
      ∃ c : Character M h → ℂ, (∀ χ, ‖c χ‖ ≤ B) ∧
        ∀ v, f v = ∑ᶠ χ, c χ * χ (Additive.ofMul v)

def phasesStatement : Prop :=
  ∀ moduli S M (h : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∃ (G : PrimaryResidues M h → ℂ) (R : PrimaryResidues M h → PrimaryResidues M h → ℂ),
      (∀ I v, IsGood S I.val → Represents I v → G v = CoeffSpec.GValue I) ∧
      (∀ I J v u, IsGood S I.val → IsGood S J.val → Represents I v → Represents J u →
        R v u = QuadraticSpec.reciprocityValue (normalizedGenerator I) (normalizedGenerator J)) ∧
      G 1 = 1 ∧ (∀ v, ‖G v‖ = 1) ∧
      (∀ v u, R v u ∈ ({1, -1} : Set ℂ) ∧ R v u = R u v) ∧
      (∀ v u t, R (v * u) t = R v t * R u t ∧ R v (u * t) = R v u * R v t) ∧
      (∀ v u, G (v * u) = G v * G u * R v u) ∧
      (∀ v, G v⁻¹ = star (G v) * R v v) ∧
      (∀ v u, G (v / u) = G v * star (G u) * R u u * R v u)

end
end LocalUniformity.Eisenstein.FixedSpec
