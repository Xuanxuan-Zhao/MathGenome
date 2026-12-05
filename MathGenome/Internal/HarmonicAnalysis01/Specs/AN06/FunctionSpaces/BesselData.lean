import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TemperedMultipliers

/-! The Bessel symbol in the Euclidean Fourier convention of AN-06. -/

namespace Specs.AN06.FunctionSpaces

open Specs.AN06.Fourier

noncomputable section

def besselSymbolType : Type := ∀ {d : ℕ}, ℝ → Euclidean d → ℂ

def besselSymbol : besselSymbolType := fun s ξ =>
  Complex.ofReal (Real.rpow (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) (s / 2))

def besselPotentialType : Type :=
  ∀ {d : ℕ}, ℝ → (Tempered.Distribution d →L[ℂ] Tempered.Distribution d)

def besselPotential : besselPotentialType := fun s => Tempered.multiplier (besselSymbol s)

def besselSymbolHasTemperateGrowthType : Prop :=
  ∀ (d : ℕ) (s : ℝ), (besselSymbol (d := d) s).HasTemperateGrowth

def besselSymbolZeroType : Prop :=
  ∀ (d : ℕ), besselSymbol (d := d) 0 = fun _ => 1

def besselSymbolMulType : Prop :=
  ∀ (d : ℕ) (s t : ℝ), besselSymbol (d := d) s * besselSymbol t = besselSymbol (s + t)

def besselPotentialApplyApplyType : Prop :=
  ∀ {d : ℕ} (s : ℝ) (u : Tempered.Distribution d) (φ : Schwartz d),
    besselPotential s u φ = u (schwartzFourier d
      (SchwartzMap.smulLeftCLM ℂ (besselSymbol s) ((schwartzFourier d).symm φ)))

def besselPotentialZeroType : Prop :=
  ∀ (d : ℕ), besselPotential (d := d) 0 = ContinuousLinearMap.id ℂ (Tempered.Distribution d)

def besselPotentialCompType : Prop :=
  ∀ (d : ℕ) (s t : ℝ),
    besselPotential (d := d) s ∘L besselPotential t = besselPotential (s + t)

end

end Specs.AN06.FunctionSpaces
