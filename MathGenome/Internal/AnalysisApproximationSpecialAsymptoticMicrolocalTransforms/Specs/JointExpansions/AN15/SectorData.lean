import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C01_SCALE
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace JointExpansions.AN15.SectorSpec
noncomputable section
universe u v

def polarPoint (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (Complex.I * θ)

def polarPointType := ℝ → ℝ → ℂ

/-- The angle interval is in ℝ, without reduction modulo 2π. -/
def sector (radii angles : Set ℝ) : Set ℂ :=
  {z | ∃ r ∈ radii, 0 < r ∧ ∃ θ ∈ angles, z = polarPoint r θ}

def sectorType := Set ℝ → Set ℝ → Set ℂ

def openSector (radii : Set ℝ) (center width : ℝ) : Set ℂ :=
  sector radii {θ | |θ - center| < width}

def openSectorType := Set ℝ → ℝ → ℝ → Set ℂ

/-- Includes both boundary rays. The radial range is independent of this choice. -/
def closedSector (radii : Set ℝ) (center width : ℝ) : Set ℂ :=
  sector radii {θ | |θ - center| ≤ width}

def closedSectorType := Set ℝ → ℝ → ℝ → Set ℂ

/-- Power at a lifted polar point, for positive r and the chosen continuous angle. -/
def sectorPower (r θ : ℝ) (α : ℂ) : ℂ :=
  Complex.exp (α * ((Real.log r : ℂ) + Complex.I * θ))

def sectorPowerType := ℝ → ℝ → ℂ → ℂ

/-- Principal branch, used in particular for 0 < z.re. -/
def rightHalfPlanePower (z α : ℂ) : ℂ :=
  Complex.exp (α * Complex.log z)

def rightHalfPlanePowerType := ℂ → ℂ → ℂ

/-- Apply to each remainder separately so the constants may depend on its order.
The region S includes the specified angular and radial restrictions. -/
def SectorBigOAtZero {P : Type u} {E : Type v} [NormedAddCommGroup E]
    (S : Set ℂ) (F : ℂ → P → E) (ρ : ℝ → ℝ) : Prop :=
  ScaleSpec.PositiveComparison ρ ∧
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ z ∈ S, 0 < ‖z‖ → ‖z‖ < δ →
    ScaleSpec.uniformNorm (F z) ≤ ENNReal.ofReal (C * ρ ‖z‖)

def SectorBigOAtZeroType :=
  ∀ {P : Type u} {E : Type v} [NormedAddCommGroup E],
    Set ℂ → (ℂ → P → E) → (ℝ → ℝ) → Prop

def SectorBigOAtInfinity {P : Type u} {E : Type v} [NormedAddCommGroup E]
    (S : Set ℂ) (F : ℂ → P → E) (ρ : ℝ → ℝ) : Prop :=
  (∀ᶠ r in Filter.atTop, 0 < ρ r) ∧
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z ∈ S, R < ‖z‖ →
    ScaleSpec.uniformNorm (F z) ≤ ENNReal.ofReal (C * ρ ‖z‖)

def SectorBigOAtInfinityType := SectorBigOAtZeroType.{u,v}

end
end JointExpansions.AN15.SectorSpec
