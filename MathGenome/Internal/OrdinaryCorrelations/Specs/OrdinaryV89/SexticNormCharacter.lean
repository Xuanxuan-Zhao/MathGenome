import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticInverseSeries
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rows

/-! Fixed residue data for the norm twist and the exchange phase in Appendix B. -/

namespace OrdinaryV89.SexticNormCharacterSpec

open LocalUniformity.Eisenstein
open LocalUniformity.Eisenstein.FixedSpec
open scoped BigOperators

def validExclusionsStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q),
    ValidExclusions {principal (ψ.conductor : Integer)} (SexticInverseSeriesSpec.excludedIdeals ψ)

def normCharacterStatement : Prop :=
  ∀ {q : ℕ} (ψ : DirichletCharacter ℂ q) {M : NonzeroIdeal} {hm : M.val ≤ principal 3},
    M.val ≤ principal (q : Integer) →
    ∃ ξ : Character M hm, ∀ (I : NonzeroIdeal) (v : PrimaryResidues M hm),
      Represents I v → ξ (Additive.ofMul v) = ψ (idealNorm I : ZMod q)

def quotientExpansionStatement : Prop :=
  ∀ {moduli S M} {hm : M.val ≤ principal 3},
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ (G : PrimaryResidues M hm → ℂ) (B : ℝ), (∀ v, ‖G v‖ ≤ B) →
      ∃ c : Character M hm → ℂ, (∀ ξ, ‖c ξ‖ ≤ B) ∧
        ∀ v' v, G (v' / v) =
          ∑ᶠ ξ, c ξ * (ξ (Additive.ofMul v') * star (ξ (Additive.ofMul v)))

/-- The fixed modulus, primary representatives, characters and phases can all
be taken together, before the lengths of the row and column sums are chosen. -/
def fixedResidueDataStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
    let S := SexticInverseSeriesSpec.excludedIdeals ψ
    let moduli : Finset (Ideal Integer) := {principal (ψ.conductor : Integer)}
    ValidExclusions moduli S ∧
    ∃ (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
      AdmissibleModulus moduli S M ∧
      Finite (PrimaryResidues M hm) ∧
      (∀ I, IsGood S I.val → ∃ v : PrimaryResidues M hm, Represents I v) ∧
      (∀ v : PrimaryResidues M hm, ∃ I, IsGood S I.val ∧ Represents I v) ∧
      (∃ ξ : Character M hm, ∀ I : NonzeroIdeal, IsGood S I.val →
        RowsSpec.fixedValue ξ I = ψ (idealNorm I : ZMod q)) ∧
      (∀ w, Supported S w → ∃ χ : Character M hm,
        ∀ I (v : PrimaryResidues M hm), IsGood S I.val → Represents I v →
          χ (Additive.ofMul v) = sexticSymbol I w) ∧
      (∀ (f : PrimaryResidues M hm → ℂ) (B : ℝ), (∀ v, ‖f v‖ ≤ B) →
        ∃ c : Character M hm → ℂ, (∀ χ, ‖c χ‖ ≤ B) ∧
          ∀ v, f v = ∑ᶠ χ, c χ * χ (Additive.ofMul v)) ∧
      ∃ (G : PrimaryResidues M hm → ℂ) (R : PrimaryResidues M hm → PrimaryResidues M hm → ℂ),
        (∀ I v, IsGood S I.val → Represents I v → G v = CoeffSpec.GValue I) ∧
        (∀ I J v u, IsGood S I.val → IsGood S J.val → Represents I v → Represents J u →
          R v u = QuadraticSpec.reciprocityValue (normalizedGenerator I) (normalizedGenerator J)) ∧
        G 1 = 1 ∧ (∀ v, ‖G v‖ = 1) ∧
        (∀ v u, R v u ∈ ({1, -1} : Set ℂ) ∧ R v u = R u v) ∧
        (∀ v u t, R (v * u) t = R v t * R u t ∧ R v (u * t) = R v u * R v t) ∧
        (∀ v u, G (v * u) = G v * G u * R v u) ∧
        (∀ v, G v⁻¹ = star (G v) * R v v) ∧
        (∀ v u, G (v / u) = G v * star (G u) * R u u * R v u) ∧
        ∃ c : Character M hm → ℂ, (∀ ξ, ‖c ξ‖ ≤ 1) ∧
          ∀ v' v, G (v' / v) =
            ∑ᶠ ξ, c ξ * (ξ (Additive.ofMul v') * star (ξ (Additive.ofMul v)))

end OrdinaryV89.SexticNormCharacterSpec
