import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Erasure
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Extract

open Filter MeasureTheory Set
open scoped Topology
open ShiftLimits.ProcessSpec ShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.EmpiricalTestSpecs

open ShiftLawSpec (ordinaryEmpiricalLaw IsOrdinaryShiftLimit)
open ErasureSufficesSpecs ConditionalLawSpec

noncomputable section

/-- Site-zero entropy conditional on the restriction of the path to the given sites. -/
def siteEntropy {A : Type*} [MeasurableSpace A] [Finite A] (μ : ProcessLaw A)
    (J : Set ℤ) : ℝ :=
  conditionalEntropyBits (μ : Measure (Path A)) (siteField J) (fun x => x 0)

def pastWindow (m : ℕ) : Set ℤ := Ico (-(m : ℤ)) 0

def erasureWindow (b : ℕ) : Set ℤ := Icc (-(b : ℤ)) b \ {0}

def erasureGap {A : Type*} [MeasurableSpace A] [Finite A] (μ : ProcessLaw A) : ℝ :=
  siteEntropy μ (Iio 0) - siteEntropy μ ({0}ᶜ)

/-- The empirical criterion along any prescribed sequence of positive cutoffs
tending to infinity. The consecutive cutoffs are included. -/
def EmpiricalCriterion.{u} : Prop :=
  ∀ {A : Type u} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] (d : A) (a : ℕ → A) (N : ℕ → ℕ+),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    let law := fun j => ordinaryEmpiricalLaw d a (N j)
    let V : Set (ProcessLaw A) := {μ | IsOrdinaryShiftLimit d (fun _ => a) N μ}
    let D := fun b m => limsup (fun j =>
      siteEntropy (law j) (pastWindow m) - siteEntropy (law j) (erasureWindow b)) atTop
    let L := fun b => ⨅ m, D b m
    IsCompact V ∧ V.Nonempty ∧
      (∀ μ ∈ V, 0 ≤ erasureGap μ) ∧
      (∀ b m, IsGreatest ((fun μ =>
        siteEntropy μ (pastWindow m) - siteEntropy μ (erasureWindow b)) '' V) (D b m)) ∧
      (∀ b, Antitone (D b) ∧ Tendsto (D b) atTop (𝓝 (L b))) ∧
      (∀ b, IsGreatest ((fun μ =>
        siteEntropy μ (Iio 0) - siteEntropy μ (erasureWindow b)) '' V) (L b)) ∧
      Monotone L ∧ Tendsto L atTop (𝓝 (sSup (erasureGap '' V))) ∧
      ((∀ μ ∈ V, hasConditionalProductValue.{u,u} μ) ↔ Tendsto L atTop (𝓝 0))

def EntropyTest.{u} : Prop :=
  ErasureSpecs.FiniteCriterion.{u} ∧ ErasureSpecs.QuantizedCriterion.{u} ∧ EmpiricalCriterion.{u}

end

end ArithmeticShiftLaws.EmpiricalTestSpecs
