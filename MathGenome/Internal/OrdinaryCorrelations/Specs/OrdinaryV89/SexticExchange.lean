import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticEnergy
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticNormCharacter
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZFirstPoissonGrouped

/-! The expansion and zero-frequency estimate in Appendix B, paper.tex 6572–6581. -/
namespace OrdinaryV89.SexticExchange.Spec

open LocalUniformity.Eisenstein CompletedSpec FixedSpec
open FirstPoissonGroupedSpec (pairedIndices)
open Classical

noncomputable section

abbrev exclusions {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :=
  SexticInverseSeriesSpec.excludedIdeals ψ

def moduli {q : ℕ} (ψ : DirichletCharacter ℂ q) : Finset (Ideal Integer) :=
  {principal (ψ.conductor : Integer)}

abbrev Pairs {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (D : PositiveScale) :=
  pairedIndices (exclusions ψ) (2 * D.val)

def twist {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (n : NonzeroIdeal) : ℂ :=
  characterSequence ψ (idealNorm n) * LocalUniformity.archimedeanTwist v (idealNorm n)

def columnWeight {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (W : SexticEnergy.Spec.weightValue) (D : PositiveScale) (g b : NonzeroIdeal) : ℂ :=
  twist ψ v b * W.val ((idealNorm g : ℝ) * idealNorm b / D.val)

def originalColumn {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (W : SexticEnergy.Spec.weightValue) (D : PositiveScale) (n : NonzeroIdeal) (z : Integer) : ℂ :=
  (idealMobius n : ℂ) * twist ψ v n * star (sexticSymbol n z) *
    W.val ((idealNorm n : ℝ) / D.val)

def dualFrequency (f : SchwartzMap ℂ ℂ) (D : PositiveScale) (b c e : NonzeroIdeal)
    (h : Integer) : ℂ :=
  PairSpec.pairing b c 1 h *
    RadialSpec.profile (fourier f)
      (D.val * PairSpec.integralNorm h / ((idealNorm b : ℝ) * idealNorm c * idealNorm e))

def block {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (W : SexticEnergy.Spec.weightValue) (D : PositiveScale) {M : NonzeroIdeal}
    {hm : M.val ≤ principal 3} (f : SchwartzMap ℂ ℂ)
    (frequency : (Integer → ℂ) → ℂ) (p : Pairs ψ D) : ℂ :=
  let (g, b, c) := p.val
  let vb : PrimaryResidues M hm := Classical.epsilon (Represents b)
  let vc : PrimaryResidues M hm := Classical.epsilon (Represents c)
  columnWeight ψ v W D g b * star (columnWeight ψ v W D g c) *
    ((D.val / Real.sqrt ((idealNorm b : ℝ) * idealNorm c) : ℝ) : ℂ) *
    CoeffSpec.aValue b * star (CoeffSpec.aValue c) * PairSpec.phaseAt (exclusions ψ) (vc / vb) *
    (∑ᶠ e : NonzeroIdeal, if g.val ≤ e.val then
      ((idealMobius e : ℂ) / (idealNorm e : ℂ)) *
        PairSpec.pairing b c (-1) (normalizedGenerator e) * frequency (dualFrequency f D b c e)
      else 0)

def absoluteConvergence : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (W : SexticEnergy.Spec.weightValue)
    (D : PositiveScale) (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ),
    2 ≤ D.val → SexticIdeals.Spec.majorantValue Φ f CΦ →
    Summable (fun z : Integer =>
      ‖Φ (PairSpec.integralNorm z / D.val) * ‖SexticEnergy.Spec.idealSumValue ψ v W D z‖ ^ 2‖)

def energyExpansion : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
    ∀ (v : ℝ) (W : SexticEnergy.Spec.weightValue) (D : PositiveScale)
      (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ),
      2 ≤ D.val → SexticIdeals.Spec.majorantValue Φ f CΦ →
      ∀ (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
        AdmissibleModulus (moduli ψ) (exclusions ψ) M →
        (SexticEnergy.Spec.energyValue ψ v W Φ D : ℂ) =
          ∑ᶠ p : Pairs ψ D, block ψ v W D (M := M) (hm := hm) f (fun F => ∑' h, F h) p

def mobiusDensity : Prop :=
  ∀ g : NonzeroIdeal, CoeffSpec.Squarefree g →
    (∑ᶠ e : NonzeroIdeal, if g.val ≤ e.val then (idealMobius e : ℝ) / (idealNorm e : ℝ) else 0)
      ∈ Set.Icc (0 : ℝ) 1

def zeroFrequencyBound : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ),
    SexticIdeals.Spec.majorantValue Φ f CΦ →
    ∀ B : ℕ → ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ (W : SexticEnergy.Spec.weightValue) (D : PositiveScale),
        SexticEnergy.Spec.weightBoundsValue B W → 2 ≤ D.val →
        ∀ (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
          AdmissibleModulus (moduli ψ) (exclusions ψ) M →
          ‖∑ᶠ p : Pairs ψ D, block ψ v W D (M := M) (hm := hm) f (fun F => F 0) p‖ ≤ C * D.val ^ 2

end
end OrdinaryV89.SexticExchange.Spec
