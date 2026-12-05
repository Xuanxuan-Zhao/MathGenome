import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TemperedMultipliers
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Inhomogeneous dyadic pieces and function-space norms

A resolution is parametrized by any real, even smooth cutoff with the
prescribed values on the unit ball and outside the radius-two ball.
-/

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.FunctionSpaces

open Specs.AN06.Fourier

noncomputable section

/-- The real cutoff of Definition 6.1. -/
structure DyadicCutoff (d : ℕ) where
  toFun : Euclidean d → ℝ
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) toFun
  compactSupport : HasCompactSupport toFun
  even : Function.Even toFun
  eq_one : ∀ ξ, ‖ξ‖ ≤ 1 → toFun ξ = 1
  eq_zero : ∀ ξ, 2 ≤ ‖ξ‖ → toFun ξ = 0

instance {d : ℕ} : CoeFun (DyadicCutoff d) (fun _ => Euclidean d → ℝ) :=
  ⟨DyadicCutoff.toFun⟩

def dyadicCutoffType : Type 1 := ℕ → Type

def dyadicCutoff : dyadicCutoffType := DyadicCutoff

variable {d : ℕ}

def dyadicSymbolType : Type := ∀ {d : ℕ}, DyadicCutoff d → ℕ → Euclidean d → ℝ

/-- The high-frequency case uses the predecessor of the positive index. -/
def dyadicSymbol : dyadicSymbolType := fun {_d} χ j ξ =>
  match j with
  | 0 => χ ξ
  | k + 1 => χ (((2 : ℝ) ^ (k + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ k)⁻¹ • ξ)

private theorem cutoff_dilate_smooth (χ : DyadicCutoff d) (a : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun ξ : Euclidean d => χ (a • ξ)) :=
  χ.smooth.comp (contDiff_id.const_smul a)

private theorem cutoff_dilate_compactSupport (χ : DyadicCutoff d) {a : ℝ} (ha : a ≠ 0) :
    HasCompactSupport (fun ξ : Euclidean d => χ (a • ξ)) :=
  χ.compactSupport.comp_homeomorph (Homeomorph.smulOfNeZero a ha)

theorem dyadicSymbol_smooth (χ : DyadicCutoff d) (j : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (dyadicSymbol χ j) := by
  cases j with
  | zero => exact χ.smooth
  | succ k => exact (cutoff_dilate_smooth χ _).sub (cutoff_dilate_smooth χ _)

theorem dyadicSymbol_compactSupport (χ : DyadicCutoff d) (j : ℕ) :
    HasCompactSupport (dyadicSymbol χ j) := by
  cases j with
  | zero => exact χ.compactSupport
  | succ k =>
    exact (cutoff_dilate_compactSupport χ (a := ((2 : ℝ) ^ (k + 1))⁻¹)
      (inv_ne_zero (pow_ne_zero _ two_ne_zero))).sub
      (cutoff_dilate_compactSupport χ (a := ((2 : ℝ) ^ k)⁻¹) (inv_ne_zero (pow_ne_zero _ two_ne_zero)))

private theorem complex_symbol_smooth (χ : DyadicCutoff d) (j : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun ξ => (dyadicSymbol χ j ξ : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (dyadicSymbol_smooth χ j)

private theorem complex_symbol_compactSupport (χ : DyadicCutoff d) (j : ℕ) :
    HasCompactSupport (fun ξ => (dyadicSymbol χ j ξ : ℂ)) :=
  (dyadicSymbol_compactSupport χ j).comp_left Complex.ofReal_zero

def dyadicSymbolSchwartzType : Type := ∀ {d : ℕ}, DyadicCutoff d → ℕ → Schwartz d

/-- The real dyadic symbol regarded as a complex Schwartz function. -/
def dyadicSymbolSchwartz : dyadicSymbolSchwartzType := fun {_d} χ j =>
  (complex_symbol_compactSupport χ j).toSchwartzMap (complex_symbol_smooth χ j)

def dyadicPieceType : Type :=
  ∀ {d : ℕ}, DyadicCutoff d → ℕ → (Tempered.Distribution d →L[ℂ] Tempered.Distribution d)

/-- The distributional operator Δⱼ. -/
def dyadicPiece : dyadicPieceType := fun {_d} χ j =>
  Tempered.multiplier (fun ξ => (dyadicSymbol χ j ξ : ℂ))

private def inversePhase (x ξ : Euclidean d) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ))

private theorem inversePhase_smooth (x : Euclidean d) : ContDiff ℝ (↑(⊤ : ℕ∞)) (inversePhase x) := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun ξ : Euclidean d => dot x ξ) :=
    contDiff_const.inner ℝ contDiff_id
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp

def dyadicTestType : Type := ∀ {d : ℕ}, DyadicCutoff d → ℕ → Euclidean d → Schwartz d

/-- The positive-phase frequency test at a spatial point. -/
def dyadicTest : dyadicTestType := fun {_d} χ j x =>
  ((complex_symbol_compactSupport χ j).mul_left (f := inversePhase x)).toSchwartzMap
    ((inversePhase_smooth x).mul (complex_symbol_smooth χ j))

def dyadicPieceFunType : Type :=
  ∀ {d : ℕ}, DyadicCutoff d → ℕ → Tempered.Distribution d → Euclidean d → ℂ

/-- The canonical pointwise dyadic piece, obtained by testing the Fourier transform. -/
def dyadicPieceFun : dyadicPieceFunType := fun {d} χ j f x =>
  Tempered.fourier d f (dyadicTest χ j x)

def besovSequenceType : Type :=
  ∀ {d : ℕ}, DyadicCutoff d → ℝ → (p : ℝ≥0∞) → [Fact (1 ≤ p)] →
    Tempered.Distribution d → ℕ → ℝ≥0∞

/-- The sequence of weighted spatial norms used in the Besov expression. -/
def besovSequence : besovSequenceType := fun {_d} χ s p [_] f j =>
  ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * eLpNorm (dyadicPieceFun χ j f) p volume

def besovNormType : Type :=
  ∀ {d : ℕ}, DyadicCutoff d → ℝ → (p q : ℝ≥0∞) → [Fact (1 ≤ p)] → [Fact (1 ≤ q)] →
    Tempered.Distribution d → ℝ≥0∞

/-- The extended Besov expression, with counting measure in frequency. -/
def besovNorm : besovNormType := fun {_d} χ s p q [_] [_] f =>
  eLpNorm (besovSequence χ s p f) q Measure.count

def triebelLizorkinSquareType : Type :=
  ∀ {d : ℕ}, DyadicCutoff d → ℝ → Tempered.Distribution d → Euclidean d → ℝ≥0∞

/-- The pointwise square function, with the frequency sum inside the spatial norm. -/
def triebelLizorkinSquare : triebelLizorkinSquareType := fun {_d} χ s f x =>
  (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * (j : ℝ) * s)) *
    ‖dyadicPieceFun χ j f x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ)

def triebelLizorkinNormType : Type :=
  ∀ {d : ℕ}, DyadicCutoff d → ℝ → (p : ℝ≥0∞) → [Fact (1 < p)] → [Fact (p < ∞)] →
    Tempered.Distribution d → ℝ≥0∞

/-- The extended Triebel–Lizorkin expression for 1 < p < ∞. -/
def triebelLizorkinNorm : triebelLizorkinNormType := fun {_d} χ s p [_] [_] f =>
  eLpNorm (triebelLizorkinSquare χ s f) p volume

def besovType : Type :=
  ∀ {d : ℕ}, DyadicCutoff d → ℝ → (p q : ℝ≥0∞) → [Fact (1 ≤ p)] → [Fact (1 ≤ q)] →
    Tempered.Distribution d → Prop

def Besov : besovType := fun {_d} χ s p q [_] [_] f =>
  besovNorm χ s p q f < ∞

def triebelLizorkinType : Type :=
  ∀ {d : ℕ}, DyadicCutoff d → ℝ → (p : ℝ≥0∞) → [Fact (1 < p)] → [Fact (p < ∞)] →
    Tempered.Distribution d → Prop

def TriebelLizorkin : triebelLizorkinType := fun {_d} χ s p [_] [_] f =>
  triebelLizorkinNorm χ s p f < ∞

def cutoffNonemptyType : Prop := ∀ (d : ℕ), Nonempty (DyadicCutoff d)

def dyadicSymbolZeroType : Prop := ∀ {d : ℕ} (χ : DyadicCutoff d) (ξ : Euclidean d),
  dyadicSymbol χ 0 ξ = χ ξ

def dyadicSymbolSuccType : Prop := ∀ {d : ℕ} (χ : DyadicCutoff d) (k : ℕ) (ξ : Euclidean d),
  dyadicSymbol χ (k + 1) ξ =
    χ (((2 : ℝ) ^ (k + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ k)⁻¹ • ξ)

def dyadicSymbolSmoothType : Prop := ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ),
  ContDiff ℝ (↑(⊤ : ℕ∞)) (dyadicSymbol χ j)

def dyadicSymbolCompactSupportType : Prop := ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ),
  HasCompactSupport (dyadicSymbol χ j)

def dyadicSymbolTemperateType : Prop := ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ),
  (fun ξ => (dyadicSymbol χ j ξ : ℂ)).HasTemperateGrowth

def dyadicSymbolSchwartzApplyType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ) (ξ : Euclidean d),
    dyadicSymbolSchwartz χ j ξ = (dyadicSymbol χ j ξ : ℂ)

def dyadicTestApplyType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ) (x ξ : Euclidean d),
    dyadicTest χ j x ξ =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ)) * (dyadicSymbol χ j ξ : ℂ)

def dyadicPieceApplyType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ) (f : Tempered.Distribution d),
    dyadicPiece χ j f = (Tempered.fourier d).symm
      (Tempered.multiply (fun ξ => (dyadicSymbol χ j ξ : ℂ)) (Tempered.fourier d f))

def continuousDyadicPieceFunType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ) (f : Tempered.Distribution d),
    Continuous (dyadicPieceFun χ j f)

def measurableTriebelLizorkinSquareType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (s : ℝ) (f : Tempered.Distribution d),
    Measurable (triebelLizorkinSquare χ s f)

def besovNormTopType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Tempered.Distribution d),
    besovNorm χ s p ∞ f = ⨆ j, besovSequence χ s p f j

def besovNormFiniteType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
    q < ∞ → ∀ (f : Tempered.Distribution d),
      besovNorm χ s p q f = (∑' j, besovSequence χ s p f j ^ q.toReal) ^ (1 / q.toReal)

def dyadicPieceLpNormTopType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ) (f : Tempered.Distribution d),
    eLpNorm (dyadicPieceFun χ j f) ∞ volume = essSup (fun x => ‖dyadicPieceFun χ j f x‖ₑ) volume

end

end Specs.AN06.FunctionSpaces
