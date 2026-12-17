import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Trunc

open Filter MeasureTheory
open scoped Topology Polynomial ENNReal

namespace ArithmeticShiftLaws.TranslatedLogSpec

noncomputable section

abbrev Coeff (d : ℕ) := Fin (d + 1) → ℂ

def evalCoeffs {d : ℕ} (b : Coeff d) (x : ℝ) : ℂ :=
  ∑ j, b j * (x : ℂ) ^ (j : ℕ)

def row {d : ℕ} (a : ℂ) (b : Coeff d) (n : ℕ) : ℂ :=
  a * CoreSpec.pointMass 1 n + evalCoeffs b (Real.log n)

def centered {d : ℕ} (N : ℕ) (b : Coeff d) : Coeff d :=
  fun k => ∑ j, (Nat.choose j.val k.val : ℂ) * b j *
    (Real.log (N : ℝ) : ℂ) ^ (j.val - k.val)

abbrev logAlgebra (d : ℕ) := AdjoinRoot ((Polynomial.X : ℂ[X]) ^ (d + 1))

def expCoordinate (d : ℕ) (n : ℕ) : logAlgebra d :=
  AdjoinRoot.mk _ (PowerSeries.trunc (d + 1)
    (PowerSeries.rescale (Real.log (n : ℝ) : ℂ) (PowerSeries.exp ℂ)))

def representationMap (d : ℕ) (n : ℕ) : ℂ × logAlgebra d :=
  (CoreSpec.pointMass 1 n, expCoordinate d n)

def representationStatement : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
    FiniteDimensional ℂ (ℂ × logAlgebra d) ∧
    CoreSpec.IsCompletelyMultiplicative (representationMap d) ∧
    ∀ (a : ℂ) (b : Coeff d), ∃ L : (ℂ × logAlgebra d) →ₗ[ℂ] ℂ,
      CoreSpec.IsRepresentation (row a b) (representationMap d) L

def centeredIdentityStatement : Prop :=
  ∀ {d : ℕ} (N n : ℕ), 0 < N → 0 < n → ∀ (a : ℂ) (b : Coeff d),
    row a b n = a * CoreSpec.pointMass 1 n +
      evalCoeffs (centered N b) (Real.log ((n : ℝ) / N))

def tightIffStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (N : ℕ → ℕ+),
    ∀ hN : Tendsto (fun i => (N i : ℕ)) atTop atTop,
    ∀ (a : ℕ → ℂ) (b : ℕ → Coeff d),
      PhaseClassSpec.IsTight (fun i => (N i : ℕ)) ⟨fun i => (N i).property, hN⟩
        (fun i => row (a i) (b i)) ↔
      ∀ k, ∃ C : ℝ, ∀ i, ‖centered (N i) (b i) k‖ ≤ C

def seminormStatement : Prop :=
  ∀ (d N : ℕ), ∃ p : Seminorm ℂ (ℂ × Coeff d),
    ∀ z, p z = ‖centered N z.2‖

abbrev ObservingForm (d : ℕ) := (ℂ × logAlgebra d) →ₗ[ℂ] ℂ

def formCoeffs {d : ℕ} (L : ObservingForm d) : Coeff d :=
  fun k => L (0, AdjoinRoot.root ((Polynomial.X : ℂ[X]) ^ (d + 1)) ^ k.val) /
    (k.val.factorial : ℂ)

def observingSeminormStatement : Prop :=
  ∀ (d : ℕ), ∃ p : ℕ → Seminorm ℂ (ObservingForm d),
    (∀ N L, p N L = ‖centered N (formCoeffs L)‖) ∧
    (∀ (N : ℕ → ℕ+) (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop),
      ∀ L : ℕ → ObservingForm d,
        PhaseClassSpec.IsTight (fun i => (N i : ℕ)) ⟨fun i => (N i).property, hN⟩
          (fun i n => L i (representationMap d n)) ↔ ∃ C : ℝ, ∀ i, p (N i) (L i) ≤ C)

def uniformPosition : ProbabilityMeasure ℝ :=
  ⟨ResidueSpecs.positionMeasureValue, by
    constructor
    simp [ResidueSpecs.positionMeasureValue]⟩

def limitLaw {d : ℕ} (c : Coeff d) : ProbabilityMeasure (ℤ → ℂ) :=
  uniformPosition.map (fun u _ => evalCoeffs c (Real.log u))

def jointLimitStatement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (N : ℕ → ℕ+),
    Tendsto (fun i => (N i : ℕ)) atTop atTop →
    ∀ (a : ℕ → ℂ) (b : ℕ → Coeff d) (c : Coeff d) (default : ℂ),
      (∀ k, Tendsto (fun i => centered (N i) (b i) k) atTop (𝓝 (c k))) →
      Tendsto (fun i => ShiftLawSpec.ordinaryEmpiricalLaw default (row (a i) (b i)) (N i))
        atTop (𝓝 (limitLaw c))

def centeredPowerStatement : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (N : ℕ → ℕ+),
    ∀ hN : Tendsto (fun i => (N i : ℕ)) atTop atTop,
    ∀ (a : ℕ → ℂ) (default : ℂ),
      let F := fun i (n : ℕ) =>
        a i * CoreSpec.pointMass 1 n + ((Real.log (n : ℝ) - Real.log (N i : ℕ)) : ℝ) ^ d
      PhaseClassSpec.IsTight (fun i => (N i : ℕ)) ⟨fun i => (N i).property, hN⟩ F ∧
      Tendsto (fun i => ShiftLawSpec.ordinaryEmpiricalLaw default (F i) (N i))
        atTop (𝓝 (limitLaw (fun k : Fin (d + 1) => if k.val = d then 1 else 0)))

def centeredPowerGrowthStatement : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (N : ℕ → ℕ+),
    Tendsto (fun i => (N i : ℕ)) atTop atTop →
    Tendsto (fun i => ‖(Polynomial.taylor (-(Real.log (N i : ℕ) : ℝ) : ℂ)
      ((Polynomial.X : ℂ[X]) ^ d)).coeff (d - 1)‖) atTop atTop

end
end ArithmeticShiftLaws.TranslatedLogSpec
