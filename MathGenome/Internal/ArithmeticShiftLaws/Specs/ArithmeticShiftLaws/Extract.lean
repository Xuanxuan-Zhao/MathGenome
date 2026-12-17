import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace ArithmeticShiftLaws.ExtractSpec

open ShiftLawSpec
open ShiftLimits.ProcessSpec (empiricalLaw shiftedRow shift finiteProjection finiteMarginal
  marginal uniformPrefix)

noncomputable section

abbrev TightLaws {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (laws : ℕ → ProbabilityMeasure E) : Prop :=
  IsTightMeasureSet (range fun j => (laws j : Measure E))

def compactClosureIffTightStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (laws : Set (ProbabilityMeasure E)),
    IsCompact (closure laws) ↔ IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ laws}

def weakLimitTightStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (laws : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E),
    Tendsto laws atTop (𝓝 μ) → TightLaws laws

def probabilitySubsequenceStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (laws : ℕ → ProbabilityMeasure E), TightLaws laws →
      ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure E), StrictMono φ ∧ Tendsto (laws ∘ φ) atTop (𝓝 μ)

def tightNormTailsStatement : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] (N : ℕ → ℕ+) (d : E) (rows : ℕ → ℕ → E)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop),
    PhaseClassSpec.IsTight (fun j => (N j : ℕ)) ⟨fun j => (N j).2, hN⟩ rows ↔
      TightLaws (fun j => marginal 0 (ordinaryEmpiricalLaw d (rows j) (N j)))

def tightTranslateStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+) (rows : ℕ → Path E),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    TightLaws (fun j => marginal 0 (empiricalLaw (rows j) (N j))) →
    ∀ h : ℤ, TightLaws (fun j => marginal h (empiricalLaw (rows j) (N j)))

def tightCountableProductStatement : Prop :=
  ∀ {ι : Type*} [Countable ι] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    [∀ i, T2Space (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, OpensMeasurableSpace (E i)]
    (laws : ℕ → ProbabilityMeasure (∀ i, E i)),
    (∀ i, TightLaws (fun j => (laws j).map (fun x => x i))) → TightLaws laws

def ordinaryExtractionStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+) (d : E) (rows : ℕ → ℕ → E),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    TightLaws (fun j => marginal 0 (ordinaryEmpiricalLaw d (rows j) (N j))) →
    TightLaws (fun j => ordinaryEmpiricalLaw d (rows j) (N j)) ∧
    ∃ μ, IsOrdinaryShiftLimit d rows N μ

def jointExtractionStatement : Prop :=
  ∀ {ι : Type*} [Countable ι] {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    [∀ i, PolishSpace (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (N : ℕ → ℕ+) (d : ∀ i, E i) (rows : ℕ → ∀ i, ℕ → E i),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ i, TightLaws (fun j => marginal 0 (ordinaryEmpiricalLaw (d i) (rows j i) (N j)))) →
    TightLaws (fun j => jointEmpiricalLaw d (rows j) (N j)) ∧
    ∃ μ, IsJointShiftLimit d rows N μ

def preserveMarginalStatement : Prop :=
  ∀ {A E : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space (ProbabilityMeasure E)]
    (laws : ℕ → ProbabilityMeasure A) (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure E)
    (f : A → E) (φ : ℕ → ℕ), Continuous f → StrictMono φ →
    Tendsto (fun j => (laws j).map f) atTop (𝓝 ν) →
    Tendsto (laws ∘ φ) atTop (𝓝 μ) → μ.map f = ν

def finiteWindowTestsStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (d : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : ProcessLaw E),
    IsOrdinaryShiftLimitAlong d rows N μ ↔
    Tendsto (fun j => (N j : ℕ)) atTop atTop ∧
    ∀ (H : Finset ℤ) (g : BoundedContinuousFunction (H → E) ℝ),
      Tendsto
        (fun j => ∫ x, g x ∂(finiteMarginal H (ordinaryEmpiricalLaw d (rows j) (N j)) :
          Measure (H → E))) atTop (𝓝 (∫ x, g x ∂(finiteMarginal H μ : Measure (H → E))))

def stationaryLimitStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (d : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : ProcessLaw E),
    IsOrdinaryShiftLimit d rows N μ → Stationary μ

def defaultIndependentStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (d d' : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : ProcessLaw E),
    IsOrdinaryShiftLimit d rows N μ ↔ IsOrdinaryShiftLimit d' rows N μ

def shiftEndpointBoundStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (a : Path E) (N : ℕ+) (g : BoundedContinuousFunction (Path E) ℝ),
    ‖(∫ x, g (shift x) ∂(empiricalLaw a N : Measure (Path E))) -
      (∫ x, g x ∂(empiricalLaw a N : Measure (Path E)))‖ ≤ 2 * ‖g‖ / (N : ℕ)

def windowBoundaryBoundStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (a b : Path E) (N : ℕ+) (H : Finset ℤ) (g : BoundedContinuousFunction (H → E) ℝ),
    (∀ z ∈ Icc (1 : ℤ) ((N : ℕ) : ℤ), a z = b z) →
    ‖(∫ x, g x ∂(finiteMarginal H (empiricalLaw b N) : Measure (H → E))) -
      (∫ x, g x ∂(finiteMarginal H (empiricalLaw a N) : Measure (H → E)))‖ ≤
      2 * ‖g‖ * ((2 * (∑ h ∈ H, h.natAbs) : ℕ) : ℝ) / (N : ℕ)

abbrev Zhat : Type := OrdinaryV89.ProfiniteInt
abbrev Marked (E : Type*) := Zhat × ℝ × Path E
abbrev Expanded (E : Type*) := Path (Zhat × ℝ × E)

def expandMarks {E : Type*} (x : Marked E) : Expanded E :=
  fun h => (ResidueSpecs.translateValue h x.1, x.2.1, x.2.2 h)

def collapseMarks {E : Type*} (x : Expanded E) : Marked E :=
  ((x 0).1, (x 0).2.1, fun h => (x h).2.2)

abbrev expandMarksType := type_of% @expandMarks
abbrev collapseMarksType := type_of% @collapseMarks

def markedExtractionStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (d : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : ProcessLaw E),
    IsOrdinaryShiftLimit d rows N μ →
    ∃ ν, IsMarkedShiftLimit d rows N ν ∧ ν.map (fun x => x.2.2) = μ

def markedExpansionStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (d : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : MarkedLaw E),
    IsMarkedShiftLimit d rows N μ →
    IsExpandedMarkedShiftLimit d rows N (μ.map expandMarks)

def expandedCollapseStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (d : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : ProcessLaw (Zhat × ℝ × E)),
    IsExpandedMarkedShiftLimit d rows N μ →
    IsMarkedShiftLimit d rows N (μ.map collapseMarks) ∧
    (μ.map collapseMarks).map expandMarks = μ ∧ Stationary μ ∧
    (∀ᵐ x ∂(μ : Measure (Expanded E)), ∀ h : ℤ,
      (x h).1 = ResidueSpecs.translateValue h (x 0).1 ∧ (x h).2.1 = (x 0).2.1)

def markedBaseLawStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (d : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : MarkedLaw E),
    IsMarkedShiftLimit d rows N μ →
    μ.map (fun x => (x.1, x.2.1)) = ResidueSpecs.residuePositionLawValue


def markedStationaryStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (d : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : MarkedLaw E),
    IsMarkedShiftLimit d rows N μ →
    μ.map (fun x => (ResidueSpecs.translateValue 1 x.1, x.2.1, shift x.2.2)) = μ

def markedDefaultIndependentStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (d d' : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : MarkedLaw E),
    IsMarkedShiftLimit d rows N μ ↔ IsMarkedShiftLimit d' rows N μ

def expandedDefaultIndependentStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (d d' : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : ProcessLaw (Zhat × ℝ × E)),
    IsExpandedMarkedShiftLimit d rows N μ ↔ IsExpandedMarkedShiftLimit d' rows N μ

def markedWindowTestsStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (d : E) (rows : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : MarkedLaw E),
    Tendsto (fun j => markedEmpiricalLaw d (rows j) (N j)) atTop (𝓝 μ) ↔
    ∀ (H : Finset ℤ) (g : BoundedContinuousFunction ((Zhat × ℝ) × (H → E)) ℝ),
      let project (x : Marked E) := ((x.1, x.2.1), finiteProjection H x.2.2)
      Tendsto (fun j => ∫ x, g x ∂((markedEmpiricalLaw d (rows j) (N j)).map project :
        Measure ((Zhat × ℝ) × (H → E)))) atTop
        (𝓝 (∫ x, g x ∂(μ.map project : Measure ((Zhat × ℝ) × (H → E)))))

end
end ArithmeticShiftLaws.ExtractSpec
