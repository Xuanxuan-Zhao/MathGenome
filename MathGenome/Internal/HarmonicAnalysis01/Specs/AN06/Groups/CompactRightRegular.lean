import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.Haar
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.UnitaryRepresentationData
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace AN06.Groups

universe u

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The normalized Borel Haar measure from the Haar specifications. -/
noncomputable abbrev compactHaarMeasure : Measure G :=
  Specs.AN06.Groups.Haar.compactHaar_expected G

noncomputable abbrev CompactL1 := Lp ℂ 1 (compactHaarMeasure G)
noncomputable abbrev CompactL2 := Lp ℂ 2 (compactHaarMeasure G)

/-- The continuous function considered as an almost-everywhere class. -/
noncomputable def compactContinuousToLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(G, ℂ) →L[ℂ] Lp ℂ p (compactHaarMeasure G) :=
  letI : IsProbabilityMeasure (compactHaarMeasure G) :=
    ⟨by
      simpa only [compactHaarMeasure, Specs.AN06.Groups.Haar.compactHaar_expected,
        PositiveCompacts.coe_top] using
        (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G)))⟩
  ContinuousMap.toLp p (compactHaarMeasure G) ℂ

variable {G}

/-- Right translation of a continuous function by `a`. -/
def rightTranslateContinuous (a : G) (f : C(G, ℂ)) : C(G, ℂ) where
  toFun x := f (x * a)
  continuous_toFun := f.continuous.comp (continuous_id.mul continuous_const)

/-- The operator acts by the specific right-translation formula on Haar classes. -/
def IsRightRegular (ρ : UnitaryRepresentation G (CompactL2 G)) : Prop :=
  ∀ (a : G) (f : CompactL2 G),
    ⇑(ρ a f) =ᵐ[compactHaarMeasure G] fun x => f (x * a)

namespace CompactRightRegularSpecs

def rightRegularExistsProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    ∃! ρ : UnitaryRepresentation G (CompactL2 G), IsRightRegular ρ

def rightTranslateContinuousProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (f : C(G, ℂ)), Continuous fun a : G => rightTranslateContinuous a f

def continuousToLpDenseProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → DenseRange (compactContinuousToLp G p)

/-- In particular, representatives of any `L²` class are unique when continuous. -/
def continuousToLpInjectiveProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (p : ℝ≥0∞) [Fact (1 ≤ p)], Function.Injective (compactContinuousToLp G p)

def continuousToLpAeProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : C(G, ℂ)),
    ⇑(compactContinuousToLp G p f) =ᵐ[compactHaarMeasure G] ⇑f

def rightRegularContinuousToLpProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (ρ : UnitaryRepresentation G (CompactL2 G)), IsRightRegular ρ →
    ∀ (a : G) (f : C(G, ℂ)),
      ρ a (compactContinuousToLp G 2 f) =
        compactContinuousToLp G 2 (rightTranslateContinuous a f)

end CompactRightRegularSpecs
end AN06.Groups
