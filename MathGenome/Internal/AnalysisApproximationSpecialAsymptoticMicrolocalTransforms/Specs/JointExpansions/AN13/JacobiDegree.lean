import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacobiParts
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.WithDensity

open Polynomial MeasureTheory
namespace Specs.JointExpansions.AN13

noncomputable def jacobiMeasure (α β : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (jacobiWeight α β x)

def jacobiMeasureType : Type := ℝ → ℝ → Measure ℝ

def jacobiFiniteType : Prop :=
  ∀ (α β : ℝ), -1 < α → -1 < β → IsFiniteMeasure (jacobiMeasure α β)

def jacobiInfiniteSupportType : Prop :=
  ∀ (α β : ℝ), -1 < α → -1 < β → (jacobiMeasure α β).support.Infinite

def jacobiDegreeType : Prop :=
  ∀ (α β : ℝ) (n : ℕ), -1 < α → -1 < β → (jacobi α β n).degree = n

def jacobiOrthogonalType : Prop :=
  ∀ (α β : ℝ) (n : ℕ), -1 < α → -1 < β → ∀ q : ℝ[X], q.degree < n →
    (∫ x in (-1 : ℝ)..1, q.eval x * (jacobi α β n).eval x * jacobiWeight α β x) = 0

end Specs.JointExpansions.AN13
