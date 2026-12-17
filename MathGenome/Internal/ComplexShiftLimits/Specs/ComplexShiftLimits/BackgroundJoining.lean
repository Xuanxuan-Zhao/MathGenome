import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ShiftLaws
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Disjoint
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ZeroBackground
import Mathlib.Topology.UnitInterval

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.BackgroundJoiningSpec

open ShiftLimits.ProcessSpec (Path ProcessLaw Stationary shift iid pairPaths
  firstProcessMarginal secondProcessMarginal)
open ShiftSpec (Positive MarkedLaw IsMarkedShiftLimitAlong markedEmpiricalLaw)
open ResidueSpec (ProfiniteInt translate)
open ZeroBackgroundSpec (profiniteResiduePath)
open EntropySpec (processEntropy)

noncomputable section

abbrev Marks := ProfiniteInt × unitInterval

/-- Translation of the observed word and its initial residue, with the position fixed. -/
def markedShift {A : Type*} (x : ProfiniteInt × ℝ × Path A) : ProfiniteInt × ℝ × Path A :=
  (translate 1 x.1, x.2.1, shift x.2.2)

/-- Expand a single residue and position into their paths. Positions in the empirical
law lie in the unit interval. The projection gives a continuous map on the ambient space. -/
def expand {E F : Type*} (x : ProfiniteInt × ℝ × Path (E × F)) :
    Path (E × (F × Marks)) :=
  fun h => ((x.2.2 h).1, (x.2.2 h).2, profiniteResiduePath x.1 h,
    Set.projIcc 0 1 (by norm_num) x.2.1)

/-- Recover the marks at the origin and retain the two observed words. -/
def collect {E F : Type*} (x : Path (E × (F × Marks))) :
    ProfiniteInt × ℝ × Path (E × F) :=
  ((x 0).2.2.1, ((x 0).2.2.2 : ℝ), fun h => ((x h).1, (x h).2.1))

def expandedLaw {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : MarkedLaw (E × F)) : ProcessLaw (E × (F × Marks)) :=
  μ.map expand

def expandedEmpiricalLaw {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (a : Path (E × F)) (N : Positive) : ProcessLaw (E × (F × Marks)) :=
  expandedLaw (markedEmpiricalLaw a N)

/-- The full marked limit is invariant under one translation. -/
def markedStationaryStatement : Prop :=
  ∀ {A : Type*} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (a : ℕ → Path A) (N : ℕ → Positive) (μ : MarkedLaw A),
    IsMarkedShiftLimitAlong a N μ → μ.map markedShift = μ

/-- Every marked limit is recovered from its expanded path, which is stationary. -/
def expandedStationaryStatement : Prop :=
  ∀ {E F : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
    (a : ℕ → Path (E × F)) (N : ℕ → Positive) (μ : MarkedLaw (E × F)),
    IsMarkedShiftLimitAlong a N μ →
    Stationary (expandedLaw μ) ∧ (expandedLaw μ).map collect = μ

/-- The background includes the original residue and position along with the
background row. Its entropy vanishes when the background row has zero entropy. -/
def backgroundEntropyZeroStatement : Prop :=
  ∀ {E F : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
    (a : ℕ → Path (E × F)) (N : ℕ → Positive) (μ : MarkedLaw (E × F)),
    IsMarkedShiftLimitAlong a N μ →
    let ρ := secondProcessMarginal (expandedLaw μ)
    processEntropy (firstProcessMarginal ρ) = 0 → processEntropy ρ = 0

/-- The entire background is independent of the iid path. The iid alphabet
can itself be a finite product, with arbitrary dependence within one letter. -/
def iidLimitStatement : Prop :=
  ∀ {E F : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
    (a : ℕ → Path (E × F)) (N : ℕ → Positive) (μ : MarkedLaw (E × F))
    (ν : ProbabilityMeasure E) (ρ : ProcessLaw (F × Marks)),
    IsMarkedShiftLimitAlong a N μ →
    firstProcessMarginal (expandedLaw μ) = iid ν →
    secondProcessMarginal (expandedLaw μ) = ρ →
    processEntropy ρ = 0 →
    (μ : Measure (ProfiniteInt × ℝ × Path (E × F))) =
      (((iid ν : ProcessLaw E) : Measure (Path E)).prod (ρ : Measure (Path (F × Marks)))).map
        (fun p => collect (pairPaths p.1 p.2))

/-- Convergence of the two marginals yields convergence of the original marked
laws to the product model, using one joint background limit. -/
def iidConvergenceStatement : Prop :=
  ∀ {E F : Type*} [TopologicalSpace E] [PolishSpace E] [CompactSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PolishSpace F] [CompactSpace F] [MeasurableSpace F] [BorelSpace F]
    (a : ℕ → Path (E × F)) (N : ℕ → Positive)
    (ν : ProbabilityMeasure E) (ρ : ProcessLaw (F × Marks)),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => firstProcessMarginal (expandedEmpiricalLaw (a j) (N j))) atTop (𝓝 (iid ν)) →
    Tendsto (fun j => secondProcessMarginal (expandedEmpiricalLaw (a j) (N j))) atTop (𝓝 ρ) →
    processEntropy ρ = 0 →
    let product : ProbabilityMeasure (Path E × Path (F × Marks)) :=
      ⟨((iid ν : ProcessLaw E) : Measure (Path E)).prod (ρ : Measure (Path (F × Marks))),
        inferInstance⟩
    IsMarkedShiftLimitAlong a N (product.map (fun p => collect (pairPaths p.1 p.2)))

abbrev markedShiftType := type_of% @markedShift
abbrev expandType := type_of% @expand
abbrev collectType := type_of% @collect
abbrev expandedLawType := type_of% @expandedLaw
abbrev expandedEmpiricalLawType := type_of% @expandedEmpiricalLaw

end
end ComplexShiftLimits.BackgroundJoiningSpec
