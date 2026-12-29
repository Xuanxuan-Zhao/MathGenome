import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Mollify
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace FourVolumes.AN05.HalfChart

abbrev Tang (d : ℕ) := Fin d → ℝ
abbrev Chart (d : ℕ) := ℝ × Tang d
variable {d : ℕ}

def inside (d : ℕ) : Set (Chart d) := {z | z.1 < 0}

/-- Localized coefficients are viewed on the whole lower half-space, extended
by zero past the artificial edges. Values on and above the seam are ignored. -/
def HOne (f : Chart d → ℂ) (D : Chart d → Chart d → ℂ) : Prop :=
  MemLp f 2 (volume.restrict (inside d)) ∧
  ∀ v, MemLp (D v) 2 (volume.restrict (inside d)) ∧
    ∀ φ : Chart d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ inside d →
      (∫ z in inside d, (fderiv ℝ φ z v) • f z) =
        -(∫ z in inside d, φ z • D v z)

/-- Endpoint value of the continuous representative of each scalar pairing.
Real tests suffice for complex coefficients by taking real and imaginary parts. -/
def ZeroTrace (f : Chart d → ℂ) : Prop :=
  ∀ ψ : Tang d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∃ g : ℝ → ℂ, ContinuousOn g (Iic 0) ∧ g 0 = 0 ∧
      (fun t => ∫ x, ψ x • f (t,x)) =ᵐ[volume.restrict (Iio 0)] g

def Converges (u : ℕ → Chart d → ℂ) (f : Chart d → ℂ) : Prop :=
  Tendsto (fun j => eLpNorm (u j - f) 2 (volume.restrict (inside d))) atTop (𝓝 0)

def Density : Prop :=
  ∀ {d : ℕ} {ι : Type} [Finite ι] (N : Set ι)
    (f : ι → Chart d → ℂ) (D : ι → Chart d → Chart d → ℂ)
    (K U : Set (Chart d)), IsCompact K → IsOpen U → K ⊆ U →
    (∀ i, HOne (f i) (D i)) →
    (∀ i, ∀ᵐ z ∂volume.restrict (inside d), z ∉ K → f i z = 0) →
    (∀ i ∈ N, ZeroTrace (f i)) →
    ∃ L : Set (Chart d), IsCompact L ∧ K ⊆ L ∧ L ⊆ U ∧
      ∃ u : ℕ → ι → Chart d → ℂ,
        (∀ j i, ContDiff ℝ ∞ (u j i) ∧
          ∀ z : Chart d, z.1 ≤ 0 → z ∉ L → u j i z = 0) ∧
        (∀ j, ∀ i ∈ N, ∀ x, u j i (0,x) = 0) ∧
        ∀ i, Converges (fun j => u j i) (f i) ∧
          ∀ v, Converges (fun j z => fderiv ℝ (u j i) z v) (D i v)

end FourVolumes.AN05.HalfChart
