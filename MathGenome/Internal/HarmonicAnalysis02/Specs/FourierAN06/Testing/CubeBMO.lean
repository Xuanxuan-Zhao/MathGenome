import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Cubes
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.BMOData
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory
open scoped ENNReal

namespace Specs.FourierAN06.Testing

open Specs.AN06.Geometry (CubeValue cubeSetValue averageValue absAverageValue)
open Specs.AN06.Fourier (Euclidean)

noncomputable section

def CubeMeanType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℂ) → CubeValue d → ℂ

def cubeMeanValue : CubeMeanType := averageValue

def CubeMeanOscillationType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℂ) → CubeValue d → ℝ≥0∞

def cubeMeanOscillationValue : CubeMeanOscillationType := fun b Q =>
  absAverageValue (fun x => b x - cubeMeanValue b Q) Q

def CubeBMOENormType : Type := ∀ {d : ℕ}, (Euclidean d → ℂ) → ℝ≥0∞

def cubeBMOENormValue : CubeBMOENormType := fun b =>
  ⨆ Q, cubeMeanOscillationValue b Q

def CubeMeanOscillationFormula : Prop :=
  ∀ {d : ℕ} (b : Euclidean d → ℂ), LocallyIntegrable b volume → ∀ Q : CubeValue d,
    cubeMeanOscillationValue b Q =
      ENNReal.ofReal ((volume.real (cubeSetValue Q))⁻¹ *
        ∫ x in cubeSetValue Q, ‖b x - cubeMeanValue b Q‖)

def CubeBMOLeBallBMO : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ (b : Euclidean d → ℂ), LocallyIntegrable b volume →
      cubeBMOENormValue b ≤ ENNReal.ofReal C * Specs.AN06.Hardy.bmoENorm b

def BallBMOLeCubeBMO : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ (b : Euclidean d → ℂ), LocallyIntegrable b volume →
      Specs.AN06.Hardy.bmoENorm b ≤ ENNReal.ofReal C * cubeBMOENormValue b

/-- Both conventions select the same locally integrable representatives. -/
def CubeBMOFiniteIff : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ (b : Euclidean d → ℂ), LocallyIntegrable b volume →
      (cubeBMOENormValue b < ∞ ↔ Specs.AN06.Hardy.bmoENorm b < ∞)

/-- Each cube oscillation is unchanged by a.e. equality up to a constant. -/
def CubeOscillationInvariant : Prop :=
  ∀ {d : ℕ} (b g : Euclidean d → ℂ),
    LocallyIntegrable g volume → (∃ c : ℂ, ∀ᵐ x ∂volume, b x - g x = c) →
    ∀ Q : CubeValue d, cubeMeanOscillationValue b Q = cubeMeanOscillationValue g Q

/-- The cube seminorm on representatives descends to the shared BMO quotient. -/
def CubeBMOQuotient : Prop :=
  ∀ d : ℕ, ∃ N : Specs.AN06.Hardy.BMO d → ℝ≥0∞,
    ∀ b : Specs.AN06.Hardy.BMOFunction d,
      N (Specs.AN06.Hardy.classOf b) = cubeBMOENormValue b.val

def CubeL2MeanOscillationBound : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℝ, 0 < C ∧
    ∀ (b : Euclidean d → ℂ), LocallyIntegrable b volume → cubeBMOENormValue b < ∞ →
      ∀ Q : CubeValue d,
        IntegrableOn (fun x => ‖b x - cubeMeanValue b Q‖ ^ (2 : ℕ)) (cubeSetValue Q) volume ∧
        Real.sqrt ((volume.real (cubeSetValue Q))⁻¹ *
          ∫ x in cubeSetValue Q, ‖b x - cubeMeanValue b Q‖ ^ (2 : ℕ)) ≤
          C * (cubeBMOENormValue b).toReal

end

end Specs.FourierAN06.Testing
