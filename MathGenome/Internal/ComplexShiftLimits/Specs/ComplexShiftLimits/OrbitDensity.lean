import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SpectralData
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.WithDensity

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ComplexShiftLimits.OrbitDensitySpec

noncomputable section

abbrev haar : Measure Circle := ShiftLimits.ProcessSpec.circleHaar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Signed moments, with the paper's convention that the observable after
applying the operator is in the linear slot. -/
def IsUnitarySpectralMeasure (U : H ≃ₗᵢ[ℂ] H) (F : H)
    (σ : FiniteMeasure Circle) : Prop :=
  ∀ n : ℤ, SpectralDataSpec.circleMoment σ n = inner ℂ F ((U ^ n) F)

def monomial (n : ℤ) : C(Circle, ℂ) :=
  ⟨fun z => (z : ℂ) ^ n, by
    rw [show (fun z : Circle => (z : ℂ) ^ n) =
      ((↑) : Circle → ℂ) ∘ (fun z : Circle => z ^ n) by
        funext z
        exact (Circle.coe_zpow z n).symm]
    exact continuous_subtype_val.comp (continuous_id.zpow n)⟩

/-- One term of the Hilbert-space-valued Fourier series. -/
def fourierTerm (j : ℤ) (v : H) : Lp H 2 haar :=
  ContinuousMap.toLp 2 haar ℂ
    ⟨fun z => monomial j z • v, (monomial j).continuous.smul continuous_const⟩

theorem memLp_squaredNorm (g : Lp H 2 haar) :
    MemLp (fun z => ‖g z‖ ^ 2) 1 haar := by
  have htwo : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  simpa only [MemLp, htwo, Real.rpow_natCast] using L2.eLpNorm_rpow_two_norm_lt_top g

/-- The squared pointwise norm, as a class in L¹. -/
def squaredNorm (g : Lp H 2 haar) : Lp ℝ 1 haar :=
  (memLp_squaredNorm g).toLp _

def orbitDensity : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H ≃ₗᵢ[ℂ] H) (H₀ : Submodule ℂ H),
    (∀ (i j : ℤ), i ≠ j → ∀ x y : H₀, inner ℂ ((U ^ i) (x : H)) ((U ^ j) (y : H)) = 0) →
    ∀ v : ℤ → H₀, Summable (fun j => ‖v j‖ ^ 2) →
    ∃ (F : H) (g : Lp H 2 haar) (σ : FiniteMeasure Circle),
      HasSum (fun j => (U ^ j) (v j : H)) F ∧
      HasSum (fun j => fourierTerm j (v j : H)) g ∧
      Tendsto (fun s : Finset ℤ => squaredNorm (∑ j ∈ s, fourierTerm j (v j : H)))
        atTop (𝓝 (squaredNorm g)) ∧
      (σ : Measure Circle) = haar.withDensity (fun z => ENNReal.ofReal (‖g z‖ ^ 2)) ∧
      IsUnitarySpectralMeasure U F σ

def circleMomentUnique : Prop :=
  ∀ σ τ : FiniteMeasure Circle,
    (∀ n : ℤ, SpectralDataSpec.circleMoment σ n = SpectralDataSpec.circleMoment τ n) → σ = τ

/-- Add the contributions of a countable orthogonal decomposition into
subspaces invariant under the operator and its inverse. -/
def spectralMeasureSum : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Countable ι] (U : H ≃ₗᵢ[ℂ] H) (V : ι → Submodule ℂ H),
    (∀ i j, i ≠ j → ∀ x : V i, ∀ y : V j, inner ℂ (x : H) (y : H) = 0) →
    (∀ i (n : ℤ) (x : V i), (U ^ n) (x : H) ∈ V i) →
    ∀ (F : H) (f : ∀ i, V i) (σ : ι → FiniteMeasure Circle),
      HasSum (fun i => (f i : H)) F →
      (∀ i, IsUnitarySpectralMeasure U (f i : H) (σ i)) →
      ∃ τ : FiniteMeasure Circle,
        (τ : Measure Circle) = Measure.sum (fun i => (σ i : Measure Circle)) ∧
        IsUnitarySpectralMeasure U F τ

def shiftSpectralMeasure : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] {μ : Measure (ShiftSpec.Path E)}
    (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (F : Lp ℂ 2 μ),
    (∀ n : ℤ, ∀ᵐ x ∂μ, ((U ^ n) F) x = F (SpectralDataSpec.shiftPower n x)) →
    ∀ σ : FiniteMeasure Circle,
      IsUnitarySpectralMeasure U F σ ↔ SpectralDataSpec.IsSpectralMeasure F σ

end
end ComplexShiftLimits.OrbitDensitySpec
