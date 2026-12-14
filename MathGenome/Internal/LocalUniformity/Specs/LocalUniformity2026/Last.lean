import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Iter
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CommonSpectrum
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TerminalData

open Filter MeasureTheory Set
open scoped BigOperators

namespace LocalUniformity.LastSpec

open BinStepSpec DownSpec SpScaleSpec Loc8Spec TerminalDataSpec

noncomputable section

universe u v

/-- Every earlier bin contributes two independent prime labels, including repeats. -/
def EarlierDivisor (e : Stage) (history : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ q : (i : ↥(Finset.Ico 1 e.m)) → Fin 2 → ℕ,
    (∀ (i : ↥(Finset.Ico 1 e.m)) l, q i l ∈ e.primes i (history i)) ∧ d = ∏ i, ∏ l, q i l

def finalScale (e : Stage) (history : ℕ → ℕ) : ℝ :=
  e.scale e.m history * e.left e.m (history e.m) ^ (e.s₀ - 1)

def dilatedTest (b : Representative) (d : ℕ) : Representative :=
  fun z n => b ((d : ℝ) * z) ((d : ℤ) * n)

def TerminalBias {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (T : TerminalParameters) (X Y h P : ℝ) (ν : ℕ → ℝ)
    (r : ArithmeticSequence) (tTop : ℝ) : Prop :=
  Real.exp (-(tTop ^ (1 / 4 : ℝ))) / 2 ≤
    ∫ y in Icc (Y / 2) (4 * Y),
      hullCorrelation F (W T X P ν) r (movingWindow true Y h y) / y

/-- Extend the selected bin's harmonic law by zero to the full dyadic band. -/
def terminalLaw (S : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ S then harmonicLaw S p else 0

/-- Section 9.4 up to the application of Proposition 8.1. The earlier bin choices
and the final test are those produced by the iteration. -/
def removePastStatement : Prop :=
  ∀ (T : TerminalParameters), IsAdmissible T →
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable basis F →
  ∀ X H m t, SchedSpec.scheduledAlong X H m t →
  ∀ (r α : ℕ → ArithmeticSequence) (history : ℕ → ℕ → ℕ) (b : ℕ → Representative),
    let e := sequenceStage T.b₁ T.B₁ T.b₂ T.B T.aStar T.sStar X m t
    let P := fun j => (e j).left (m j) (history j (m j))
    let ν := fun j => terminalLaw ((e j).primes (m j) (history j (m j)))
    (∀ᶠ j in atTop,
      DilSpec.DilationHypotheses T.B (X j) (r j) (α j) ∧
      (∀ i ∈ Finset.Icc 1 (m j), (e j).good i (history j i)) ∧
      isUnitTest F (e j).heat (finalScale (e j) (history j)) 1 1 (1 / 2) 4 (b j) ∧
      Real.exp (-(t j (m j) ^ (1 / 4 : ℝ))) ≤
        ‖correlation (e j).heat (fun n => (e j).past (m j) (history j) n *
          primeDrawWeight ((e j).primes (m j) (history j (m j))) (ν j) T.sStar n *
          bandWeight ((e j).band 0) n * bandWeight ((e j).band 1) n) (r j) (b j)‖) →
    ∃ d : ℕ → ℕ,
      let Y := fun j => finalScale (e j) (history j) / (d j : ℝ)
      let h := fun j => (e j).heat * Y j
      QuantSpec.Subpower atTop (fun j => (d j : ℝ)) (fun j => L (X j)) ∧
      IsTerminalData atTop T X Y h P ν ∧
      ∀ᶠ j in atTop,
        EarlierDivisor (e j) (history j) (d j) ∧
        L (X j) ^ K T ≤ h j ∧
        isUnitTest F (e j).heat (Y j) 1 1 (1 / 2) 4 (dilatedTest (b j) (d j)) ∧
        Real.exp (-(t j (m j) ^ (1 / 4 : ℝ))) / 2 ≤
          ‖correlation (e j).heat (W T (X j) (P j) (ν j)) (r j)
            (dilatedTest (b j) (d j))‖ ∧
        TerminalBias F T (X j) (Y j) (h j) (P j) (ν j) (r j) (t j (m j))

/-- The terminal application with both complete harmonic bands. The exponent
bounds are structural and precede the fixed bands and the scale sequence. -/
def terminalSpectrumStatement : Prop :=
  ∀ (D k : ℕ) (Δ : ℝ), StructuralParametersAdmissible D k Δ → Δ ≤ WidthSpec.delta →
  ∃ (bg : ℝ) (C C₁ : ℕ), 2 ≤ bg ∧ 2 ≤ C ∧ 2 ≤ C₁ ∧
  ∀ (Cpieces dim : ℕ), C ≤ Cpieces → dim ≤ D →
  ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k)
    (basis : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable basis F →
  ∀ (T : TerminalParameters), IsAdmissible T → bg + 2 ≤ T.b₁ →
  ∀ (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ) (r α : ℕ → ArithmeticSequence),
    IsTerminalData atTop T X Y h P ν →
    (∀ᶠ j in atTop, DilSpec.DilationHypotheses T.B (X j) (r j) (α j) ∧
      L (X j) ^ K T ≤ h j ∧
      TerminalBias F T (X j) (Y j) (h j) (P j) (ν j) (r j) (tStar (X j))) →
    ∃ (c lo hi lengthLo lengthHi error : ℝ),
      0 < c ∧ 0 < lo ∧ lo ≤ hi ∧ 0 < lengthLo ∧ lengthLo ≤ lengthHi ∧ 0 < error ∧
      ∃ᶠ j in atTop,
        CommonSpectrumSpec.HasCommonSpectrum (X j) (Y j) (h j) (spectralEnvelope c (X j))
          lo hi lengthLo lengthHi error Cpieces C₁ (W T (X j) (P j) (ν j)) (r j)

end
end LocalUniformity.LastSpec
