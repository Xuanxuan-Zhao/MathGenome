import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFixed
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace LocalUniformity.Eisenstein.CompletedSpec

noncomputable section
open scoped ContDiff

abbrev GoodIdeal (S : Set (Ideal Integer)) := {I : NonzeroIdeal // IsGood S I.val}

abbrev SquarefreeGoodIdeal (S : Set (Ideal Integer)) :=
  {I : GoodIdeal S // CoeffSpec.Squarefree I.val}

/-- The test is smooth on the real line and supported on the fixed positive interval. -/
abbrev Test (R : CompactRatios) :=
  {V : ℝ → ℂ // ContDiff ℝ ∞ V ∧ Function.support V ⊆ Set.Icc R.lower R.upper}

/-- The modulus and exclusions for the fixed residue character. -/
structure ResidueData (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) where
  modulus : NonzeroIdeal
  three_dvd : modulus.val ≤ principal 3
  valid : ValidExclusions moduli S
  admissible : FixedSpec.AdmissibleModulus moduli S modulus

abbrev NonzeroElement := {k : Integer // k ≠ 0}
abbrev PositiveScale := {X : ℝ // 0 < X}
abbrev DirichletHalfPlane := {s : ℂ // 1 < s.re}

abbrev ResidueCharacter {moduli S} (D : ResidueData moduli S) :=
  FixedSpec.Character D.modulus D.three_dvd

def psiType :=
  ∀ {moduli S} (D : ResidueData moduli S), ResidueCharacter D →
    NonzeroElement → GoodIdeal S → GoodIdeal S → ℂ

def psiValue : psiType :=
  fun D ξ k f n =>
    let v : FixedSpec.PrimaryResidues D.modulus D.three_dvd :=
      Classical.epsilon (FixedSpec.Represents n.val)
    ξ (Additive.ofMul v) * sexticSymbol n.val (k.val * normalizedGenerator f.val ^ 4)

def coefficientType :=
  ∀ {moduli S} (D : ResidueData moduli S), ResidueCharacter D →
    NonzeroElement → GoodIdeal S → SquarefreeGoodIdeal S → GoodIdeal S → ℂ

def coefficientValue : coefficientType :=
  fun D ξ k f n b =>
    CoeffSpec.aValue n.val.val * star (angular (embedding (normalizedGenerator b.val))) ^ 3 *
      psiValue D ξ k f n.val * psiValue D ξ k f b ^ 3

def tType :=
  ∀ {moduli S} (D : ResidueData moduli S), ResidueCharacter D →
    NonzeroElement → GoodIdeal S → ∀ {R}, Test R → PositiveScale → ℂ

def tValue : tType :=
  fun {_moduli S} D ξ k f {_R} V X =>
    ∑' p : SquarefreeGoodIdeal S × GoodIdeal S,
      let qn : ℝ := idealNorm p.1.val.val
      let qb : ℝ := idealNorm p.2.val
      coefficientValue D ξ k f p.1 p.2 * V.val (qn * qb ^ 3 / X.val) /
        ((Real.sqrt qn * qb : ℝ) : ℂ)

def t0Type :=
  ∀ {moduli S} (D : ResidueData moduli S), ResidueCharacter D →
    NonzeroElement → GoodIdeal S → DirichletHalfPlane → ℂ

def t0Value : t0Type :=
  fun {_moduli S} D ξ k f s =>
    ∑' p : SquarefreeGoodIdeal S × GoodIdeal S,
      let qn : ℝ := idealNorm p.1.val.val
      let qb : ℝ := idealNorm p.2.val
      coefficientValue D ξ k f p.1 p.2 * (Real.sqrt qb : ℂ) *
        ((qn * qb ^ 3 : ℝ) : ℂ) ^ (-s.val)

end

end LocalUniformity.Eisenstein.CompletedSpec
