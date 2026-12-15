import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRows
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Reflect

namespace OrdinaryV89.SexticSingleRow.Spec

open LocalUniformity LocalUniformity.Eisenstein
open CompletedSpec ReflectSpec Hyperbolic
open KubSpec (Group level)
open ZMaskSpec (elementIdeal)
open ZMellinSpec (CuspExpansion cuspFrequency)
open ZLocalReflectionSpec (activeProduct denominator fixedAdditiveFactor fixedModulus)
open scoped ContDiff

noncomputable section

def thetaExists : Prop :=
  ∃ (h₀ : Integer) (θ : Coordinates → ℂ), ThetaData h₀ θ

/-- LU (L.3)–(L.4) with one mask period and reference family for all rows
at the given residue data. The cusp expansions include the translated
support, coefficient bound, and convergence of derivatives from (K.8). -/
def reflects (T : tType) : Prop :=
  ∃ (h₀ : Integer) (θ : Coordinates → ℂ), ThetaData h₀ θ ∧
    ∀ {moduli S} (D : ResidueData moduli S),
      ∃ (L : Integer) (hL : L ≠ 0),
        FixedSpec.Supported S L ∧ level ∣ L ∧
        normalizedGenerator (elementIdeal L hL) = L ∧
        Finite (Integer ⧸ principal L) ∧
        ∃ (C : ℝ) (G : Finset Group) (B : Finset (Integer → ℂ))
          (aF cF : (Integer ⧸ principal L) → Integer)
          (g₀ : (Integer ⧸ principal L) → (Integer ⧸ principal (fixedModulus L ^ 2)) → Group)
          (t : (Integer ⧸ principal L) → (Integer ⧸ principal (fixedModulus L ^ 2)) → Integer)
          (d : Group → Integer → ℂ),
          0 ≤ C ∧
          (∀ ℓ₀, cF ℓ₀ ≠ 0 ∧ IsCoprime (aF ℓ₀) (cF ℓ₀) ∧
            ∃ e : Integer, e ≠ 0 ∧ L = cF ℓ₀ * e ∧ Quotient.out ℓ₀ = aF ℓ₀ * e) ∧
          (∀ ℓ₀ ρ, g₀ ℓ₀ ρ ∈ G ∧ fixedAdditiveFactor (cF ℓ₀) (t ℓ₀ ρ) ∈ B ∧
            CuspExpansion θ (g₀ ℓ₀ ρ) (d (g₀ ℓ₀ ρ))) ∧
          ∀ (ξ : ResidueCharacter D) (f : GoodIdeal S) (k : NonzeroElement),
            ∃ A : Row D h₀ L, A.k = k ∧ A.f = f ∧ A.ξ = ξ ∧ Finite (AllowedSubset A) ∧
              ∃ scalar : (Integer ⧸ principal L) → AllowedSubset A → ℂ,
                (∀ ℓ₀ s, ‖scalar ℓ₀ s‖ ≤ C) ∧
                let c := fun ℓ₀ (s : AllowedSubset A) => denominator (cF ℓ₀) (activeIdeals s)
                let ρ := fun s : AllowedSubset A =>
                  Ideal.Quotient.mk (principal (fixedModulus L ^ 2)) (activeProduct (activeIdeals s))
                let coeff := fun ℓ₀ s => dualCoefficient s (d (g₀ ℓ₀ (ρ s)))
                  (fixedAdditiveFactor (cF ℓ₀) (t ℓ₀ (ρ s)))
                (∀ ℓ₀ s, c ℓ₀ s ≠ 0 ∧
                  Summable (fun h : ZTranslatesSpec.NonzeroIndex =>
                    ‖coeff ℓ₀ s h.val‖ / Real.sqrt (normSquared (cuspFrequency h.val)) ^ 3)) ∧
                ∀ (R : CompactRatios) (V : Test R) (Y : PositiveScale),
                  let term := fun ℓ₀ s (h : ZTranslatesSpec.NonzeroIndex) =>
                    coeff ℓ₀ s h.val * ZGammaSpec.sharp V.val (testArgument h₀ (c ℓ₀ s) h.val Y.val) /
                      (Real.sqrt (normSquared (cuspFrequency h.val)) : ℂ)
                  (∀ ℓ₀ s, Summable (term ℓ₀ s)) ∧
                  T D ξ k f V Y =
                    ∑ᶠ ℓ₀ : Integer ⧸ principal L,
                      ∑ᶠ s : AllowedSubset A, scalar ℓ₀ s * ∑' h : ZTranslatesSpec.NonzeroIndex, term ℓ₀ s h

def reflectionStatement : Prop := reflects SexticRows.Spec.tValue

/-- LU (L.5) for the fixed support interval and the paper's test norm. -/
def sharpEstimateStatement : Prop :=
  ∀ R : CompactRatios, ∃ C : ℝ, 0 < C ∧
    ∀ V : Test R, SexticRows.Spec.testBoundValue V →
      ContDiffOn ℝ 6 (ZGammaSpec.sharp V.val) (Set.Ioi 0) ∧
      ∀ i : ℕ, i ≤ 6 → ∀ x : ℝ, 0 < x →
        ‖(fun f : ℝ → ℂ => fun y : ℝ => y • deriv f y)^[i] (ZGammaSpec.sharp V.val) x‖ ≤
          C / (1 + x) ^ 6

end

end OrdinaryV89.SexticSingleRow.Spec
