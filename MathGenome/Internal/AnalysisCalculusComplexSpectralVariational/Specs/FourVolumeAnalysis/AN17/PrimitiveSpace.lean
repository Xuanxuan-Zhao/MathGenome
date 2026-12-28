import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval RealInnerProductSpace Topology

namespace FourVolumeAnalysis.AN17.PrimitiveSpace

abbrev Velocity := Lp ℝ 2 (volume : Measure I)

def meanZero : Submodule ℝ Velocity :=
  (innerSL ℝ (indicatorConstLp 2 (MeasurableSet.univ : MeasurableSet (univ : Set I))
    (measure_ne_top volume _) (1 : ℝ))).ker

/-- Derivative coordinates for primitives vanishing at both ends. -/
abbrev X := ↥meanZero

def primitive (u : X) (t : I) : ℝ := ∫ x in Iic t, (u.val : Velocity) x

namespace Specs

def space : Prop :=
  (∀ v : Velocity, v ∈ meanZero ↔ (∫ x, v x) = 0) ∧
  IsClosed (meanZero : Set Velocity) ∧ CompleteSpace X ∧
  ∀ u : X, ‖u‖ = ‖u.val‖ ∧ primitive u 0 = 0 ∧ primitive u 1 = 0

def modulus : Prop :=
  ∀ (u : X) (s t : I), |primitive u t - primitive u s| ≤
    ‖u‖ * Real.sqrt |(t : ℝ) - s|

def embedding : Prop :=
  ∃ P : X →L[ℝ] C(I, ℝ), Function.Injective P ∧
    ∀ u, (∀ t, P u t = primitive u t) ∧ ‖P u‖ ≤ ‖u‖

def compactness : Prop :=
  ∀ (u : ℕ → X) (R : ℝ), (∀ n, ‖u n‖ ≤ R) →
    ∃ (g : C(I, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformly (fun n => primitive (u (φ n))) g atTop

end Specs
end FourVolumeAnalysis.AN17.PrimitiveSpace
