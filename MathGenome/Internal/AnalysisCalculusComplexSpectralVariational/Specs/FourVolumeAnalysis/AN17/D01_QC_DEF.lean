import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Fields
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Sobolev.MinorDivergence

/-! AN-17, §6.1. These tests for autonomous integrands are independent
of the growth exponent used in the subsequent Sobolev results. -/
noncomputable section
open MeasureTheory TopologicalSpace
open scoped ENNReal
open VariationalNotes.Sobolev (Domain VectorTest domainMeasure)
open VariationalNotes.Sobolev.MinorDivergence (classicalGradient)
open VariationalNotes.Sobolev.CaratheodorySpecs (extendedIntegral)
open VariationalNotes.Sobolev.Minors (Coordinates allMinors)

namespace FourVolumeAnalysis.AN17

def unitCube (n : ℕ) : Opens (Domain n) :=
  ⟨⋂ j : Fin n, (fun x : Domain n => x j) ⁻¹' Set.Ioo (0 : ℝ) 1,
    isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ j)⟩

def rankOne {m n : ℕ} (a : State m) (ν : State n) : Gradient m n :=
  WithLp.toLp 2 fun ij => a ij.1 * ν ij.2

namespace QCSpecs

def PredicateType := {m n : ℕ} → [NeZero m] → [NeZero n] → (Gradient m n → ℝ) → Prop

/-- The disjunction excludes the undefined difference of two infinite parts. -/
def quasiconvexValue : PredicateType :=
  fun {m n} [_] [_] f =>
    Measurable f ∧
    ∀ (A : Gradient m n) (φ : VectorTest (unitCube n) m),
      let μ := domainMeasure (unitCube n)
      let g := fun x => f (A + classicalGradient (φ : Domain n → State m) x)
      ((∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≠ ∞ ∨
       (∫⁻ x, ENNReal.ofReal (-g x) ∂μ) ≠ ∞) ∧
      (f A : EReal) ≤ extendedIntegral μ g

def rankOneConvexValue : PredicateType :=
  fun {m n} [_] [_] f =>
    Measurable f ∧
    ∀ (A : Gradient m n) (a : State m) (ν : State n),
      ConvexOn ℝ Set.univ (fun t : ℝ => f (A + t • rankOne a ν))

def polyconvexValue : PredicateType :=
  fun {m n} [_] [_] f =>
    Measurable f ∧
    ∃ G : Coordinates m n → ℝ, ConvexOn ℝ Set.univ G ∧ ∀ A, f A = G (allMinors A)

end QCSpecs
end FourVolumeAnalysis.AN17
