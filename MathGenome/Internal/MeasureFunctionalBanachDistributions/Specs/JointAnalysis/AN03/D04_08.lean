import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D04_01
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

open MeasureTheory
namespace Specs.JointAnalysis.AN03.D04_08

open D04_01
universe u v

def analytic_universal : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {A : Set X},
    analyticSetValue A → universallyMeasurableSetValue A

def analytic_completion : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {A : Set X}
    [m : MeasurableSpace X] [BorelSpace X] (μ : Measure X) [SigmaFinite μ],
    analyticSetValue A → MeasurableSet[eventuallyMeasurableSpace m (ae μ)] A

def universal_iSup : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [Nonempty Y]
    {h : X × Y → EReal}, Measurable[borel (X × Y), borel EReal] h →
      universallyMeasurableValue (fun x => ⨆ y, h (x, y))

end Specs.JointAnalysis.AN03.D04_08
