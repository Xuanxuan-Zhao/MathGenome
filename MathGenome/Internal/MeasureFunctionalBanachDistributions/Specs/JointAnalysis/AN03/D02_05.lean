import MathGenome.Internal.RealAnalysis.D11.Ch20.PairingNormEndpoint
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory D11.Ch20.PairingNormEndpoint
open scoped ENNReal
universe u

namespace Specs.JointAnalysis.AN03.D02_05

def sFinite_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X), SFinite μ ↔
    ∃ m : ℕ → Measure X, (∀ n, IsFiniteMeasure (m n)) ∧ μ = Measure.sum m

def sFinite_of_sigmaFinite : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X), SigmaFinite μ → SFinite μ

def infiniteAtom : Prop :=
  let μ := Measure.sum (fun _ : ℕ => Measure.dirac ())
  μ Set.univ = ∞ ∧ SFinite μ ∧ ¬ semifinite μ ∧ ¬ SigmaFinite μ

def fullCounting : Prop :=
  letI : MeasurableSpace ℝ := ⊤
  semifinite (Measure.count : Measure ℝ) ∧ ¬ SFinite (Measure.count : Measure ℝ)

end Specs.JointAnalysis.AN03.D02_05
