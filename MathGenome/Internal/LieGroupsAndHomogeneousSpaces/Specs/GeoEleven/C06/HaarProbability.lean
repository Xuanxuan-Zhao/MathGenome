import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.Haar
import Mathlib.MeasureTheory.Measure.Support

namespace Specs.GeoEleven.C06.HaarProbability

open MeasureTheory Set
open Specs.AN06.Groups.Haar (compactHaar_expected)
open Specs.D11.Ch21.HaarDefinition (leftHaarValue rightHaarValue)
open Specs.D11.Ch21.ModularFunction (modularFunction_value)

universe u

section Borel

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

/-- On second countable locally compact Hausdorff groups the native Haar class
is equivalent to the nonzero Radon left Haar predicate. -/
def isLeftHaarMeasure_iff_isHaarMeasure : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ : @Measure G (borel G)), leftHaarValue μ ↔ μ.IsHaarMeasure

def isLeftHaarMeasure_compactHaar : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G], leftHaarValue (compactHaar_expected G)

def eq_compactHaar_iff : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] (μ : @Measure G (borel G)),
    μ = compactHaar_expected G ↔ leftHaarValue μ ∧ μ univ = 1

def isRightHaarMeasure_compactHaar : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G], rightHaarValue (compactHaar_expected G)

def compact_modularFunction_eq_one : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] (μ : @Measure G (borel G)),
    leftHaarValue μ → ∀ a : G, modularFunction_value μ a = 1

end Borel

def compactHaar_measurePreserving_mul_left : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (a : G),
    MeasurePreserving (fun x => a * x) (compactHaar_expected G) (compactHaar_expected G)

def compactHaar_measurePreserving_mul_right : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (a : G),
    MeasurePreserving (fun x => x * a) (compactHaar_expected G) (compactHaar_expected G)

def compactHaar_measurePreserving_inv : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    MeasurePreserving (fun x : G => x⁻¹) (compactHaar_expected G) (compactHaar_expected G)

def compactHaar_support : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    (compactHaar_expected G).support = univ

end Specs.GeoEleven.C06.HaarProbability
