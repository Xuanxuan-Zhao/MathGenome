import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.Haar
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

namespace Specs.GeoEleven.D03.BochnerTranslations

open _root_.AN06.Groups (UnitaryRepresentation)
open _root_.AN06.Groups.Haar (compactHaar)
open MeasureTheory
open scoped ENNReal

noncomputable section

variable (G : Type*) (E : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E]

/-- Bochner square-integrable classes for Haar probability. -/
abbrev HaarL2 := Lp E 2 (compactHaar G)

variable [SecondCountableTopology G] [InnerProductSpace ℂ E]

/-- The map sending a continuous function to its square-integrable class. -/
def continuousToL2 : C(G, E) →L[ℂ] HaarL2 G E :=
  ContinuousMap.toLp 2 (compactHaar G) ℂ

set_option linter.checkUnivs false in
def haarL2Type := type_of% (@HaarL2)
set_option linter.checkUnivs false in
def continuousToL2Type := type_of% (@continuousToL2)

end

noncomputable section

def continuousToL2_denseRange : Prop :=
  ∀ (G : Type*) (E : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [NormedAddCommGroup E] [InnerProductSpace ℂ E],
  DenseRange (continuousToL2 G E)

def continuousToL2_injective : Prop :=
  ∀ (G : Type*) (E : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [NormedAddCommGroup E] [InnerProductSpace ℂ E],
  Function.Injective (continuousToL2 G E)

/-- The commuting regular actions are strongly continuous unitary representations.
The formulas hold on classes and the continuous-function map intertwines translation. -/
def regularTranslations : Prop :=
  ∀ (G : Type*) (E : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E],
  ∃ left right : UnitaryRepresentation G (HaarL2 G E),
    (∀ (a : G) (f : HaarL2 G E),
      (left a f : G → E) =ᵐ[compactHaar G] fun x => f (a⁻¹ * x)) ∧
    (∀ (b : G) (f : HaarL2 G E),
      (right b f : G → E) =ᵐ[compactHaar G] fun x => f (x * b)) ∧
    (∀ (a b : G) (f : HaarL2 G E), left a (right b f) = right b (left a f)) ∧
    (∀ (a : G) (f : C(G, E)),
      left a (continuousToL2 G E f) =
        continuousToL2 G E (f.comp ⟨fun x => a⁻¹ * x, continuous_const.mul continuous_id⟩)) ∧
    (∀ (b : G) (f : C(G, E)),
      right b (continuousToL2 G E f) =
        continuousToL2 G E (f.comp ⟨fun x => x * b, continuous_id.mul continuous_const⟩))

end

end Specs.GeoEleven.D03.BochnerTranslations
