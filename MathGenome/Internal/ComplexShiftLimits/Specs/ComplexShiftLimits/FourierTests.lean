import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.FiniteFourier
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.TorusTests
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.FourierTestsSpec
universe u

noncomputable section

/-- The closed complex unit disc with its subspace topology. -/
abbrev UnitDisc := Metric.closedBall (0 : ℂ) 1

/-- The monomial with separate nonnegative powers of the coordinate and its conjugate. -/
def discMonomial (a b : ℕ) : C(UnitDisc, ℂ) :=
  ⟨fun z => (z : ℂ) ^ a * (star (z : ℂ)) ^ b,
    (continuous_subtype_val.pow a).mul ((continuous_star.comp continuous_subtype_val).pow b)⟩

/-- A finite signed character of a torus, regarded as a continuous cylinder test. -/
def cylinderMonomial {ι : Type*} (H : Finset ι) (a : ι → ℤ) :
    C(ι → Circle, ℂ) :=
  ⟨ShiftLimits.MomentsSpec.circleMonomial H a, by
    unfold ShiftLimits.MomentsSpec.circleMonomial
    have hc (i : ι) : Continuous fun x : ι → Circle => (↑(x i ^ a i) : ℂ) :=
      continuous_subtype_val.comp ((continuous_apply i).zpow (a i))
    simpa only [Circle.coe_zpow] using continuous_finsetProd H (fun i _ => hc i)⟩

abbrev discMonomialType := type_of% discMonomial
abbrev cylinderMonomialType := type_of% @cylinderMonomial

def finiteTorusApproximation : Prop :=
  ShiftLimits.FiniteFourierSpec.approximationStatement.{u}

def discApproximation : Prop :=
  ∀ (f : C(UnitDisc, ℂ)) (ε : ℝ), 0 < ε →
    ∃ p ∈ Submodule.span ℂ (Set.range fun ab : ℕ × ℕ => discMonomial ab.1 ab.2),
      ‖p - f‖ < ε

def cylinderUniformDensity : Prop :=
  ∀ {ι : Type*},
    Dense (Submodule.span ℂ (Set.range fun Ha : Finset ι × (ι → ℤ) =>
      cylinderMonomial Ha.1 Ha.2) : Set C(ι → Circle, ℂ))

def cylinderL2Density : Prop :=
  ∀ {ι : Type*} [Countable ι] (μ : Measure (ι → Circle)) [IsFiniteMeasure μ],
    Dense (Submodule.span ℂ (Set.range fun Ha : Finset ι × (ι → ℤ) =>
      ContinuousMap.toLp 2 μ ℂ (cylinderMonomial Ha.1 Ha.2)) :
      Set (Lp ℂ 2 μ))

def torusLaw_eq_iff_moments : Prop :=
  ShiftLimits.TorusTestsSpec.uniquenessStatement.{u}

def torusLaw_weakConverges_iff_moments : Prop :=
  ShiftLimits.TorusTestsSpec.convergenceStatement.{u}

def processLaw_eq_iff_moments : Prop :=
  ∀ (μ ν : ShiftSpec.ProcessLaw Circle),
    μ = ν ↔ ∀ (H : Finset ℤ) (a : ℤ → ℤ),
      ShiftLimits.MomentsSpec.processMoment μ H a = ShiftLimits.MomentsSpec.processMoment ν H a

def processLaw_weakConverges_iff_moments : Prop :=
  ∀ (μs : ℕ → ShiftSpec.ProcessLaw Circle) (μ : ShiftSpec.ProcessLaw Circle),
    Tendsto μs atTop (𝓝 μ) ↔ ∀ (H : Finset ℤ) (a : ℤ → ℤ),
      Tendsto (fun j => ShiftLimits.MomentsSpec.processMoment (μs j) H a) atTop
        (𝓝 (ShiftLimits.MomentsSpec.processMoment μ H a))

end
end ComplexShiftLimits.FourierTestsSpec
