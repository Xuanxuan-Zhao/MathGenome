import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.MihlinData
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Sobolev.FourierHilbertScale

/-! The localized Sobolev condition in AN06-D03-12. -/

open MeasureTheory
open scoped ENNReal

namespace Specs.FourierAN06.Oscillatory.SobolevSymbolData

open Specs.AN06.Fourier (Euclidean L2 l2Fourier)
open Specs.AN06.Multipliers.Mihlin (IsCutoff annularSymbol)
open ExpandedFA.Sobolev.FourierScale (complexWeight)

noncomputable section

/-- The extended inhomogeneous Sobolev norm of an (L^2) class. -/
def sobolevENormType : Type := ∀ {d : ℕ}, ℝ → L2 d → ℝ≥0∞

def sobolevENormValue : sobolevENormType := fun {d} s a =>
  eLpNorm (fun x => complexWeight s x * l2Fourier d a x) 2 volume

def localizedSobolevENormType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℝ) → (Euclidean d → ℂ) → ℤ → ℝ → ℝ≥0∞

/-- The (H^s) norm of (m(2^jcdot)eta). The extension assigns infinity
outside the unweighted (L^2) domain. -/
def localizedSobolevENormValue : localizedSobolevENormType := fun χ m j s => by
  classical
  exact if ha : MemLp (annularSymbol χ m j) 2 volume then
    sobolevENormValue s (ha.toLp (annularSymbol χ m j))
  else ⊤

def symbolSobolevBoundType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℝ) → (Euclidean d → ℂ) → ℝ → ℝ≥0∞

/-- The essential supremum plus the supremum over all integer dilations. -/
def symbolSobolevBoundValue : symbolSobolevBoundType := fun χ m s =>
  eLpNormEssSup m volume + ⨆ j : ℤ, localizedSobolevENormValue χ m j s

/-- Each piece belongs to (L^p) for every exponent, in particular (L^1) and (L^2).
The data and this membership make sense in every finite dimension. -/
def annularSymbolMemLpType : Prop :=
  ∀ {d : ℕ} {χ : Euclidean d → ℝ} {m : Euclidean d → ℂ},
    IsCutoff χ → MemLp m ∞ volume →
    ∀ (j : ℤ) (p : ℝ≥0∞), MemLp (annularSymbol χ m j) p volume

def annularSymbolAeCongrType : Prop :=
  ∀ {d : ℕ} (χ : Euclidean d → ℝ) {m n : Euclidean d → ℂ},
    m =ᵐ[volume] n → ∀ j : ℤ, annularSymbol χ m j =ᵐ[volume] annularSymbol χ n j

def localizedSobolevENormEqType : Prop :=
  ∀ {d : ℕ} (χ : Euclidean d → ℝ) (m : Euclidean d → ℂ) (j : ℤ) (s : ℝ)
    (ha : MemLp (annularSymbol χ m j) 2 volume),
    localizedSobolevENormValue χ m j s =
      sobolevENormValue s (ha.toLp (annularSymbol χ m j))

def localizedSobolevENormCongrType : Prop :=
  ∀ {d : ℕ} (χ : Euclidean d → ℝ) {m n : Euclidean d → ℂ},
    m =ᵐ[volume] n → ∀ (j : ℤ) (s : ℝ),
      localizedSobolevENormValue χ m j s = localizedSobolevENormValue χ n j s

def symbolSobolevBoundCongrType : Prop :=
  ∀ {d : ℕ} (χ : Euclidean d → ℝ) {m n : Euclidean d → ℂ},
    m =ᵐ[volume] n → ∀ s : ℝ, symbolSobolevBoundValue χ m s = symbolSobolevBoundValue χ n s

end

end Specs.FourierAN06.Oscillatory.SobolevSymbolData
