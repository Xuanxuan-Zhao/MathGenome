import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Bounded

namespace Specs.JointAnalysis.AN08

universe u

def sliceCutType :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X],
    Set X → (X →L[ℝ] ℝ) → ℝ → Set X

def IsSliceDataType :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X],
    Set X → (X →L[ℝ] ℝ) → ℝ → Prop

def DentableType :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X], Set X → Prop

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Use the underlying real space also for a complex normed space. -/
def sliceCut (S : Set X) (φ : X →L[ℝ] ℝ) (α : ℝ) : Set X :=
  {x ∈ S | α < φ x}

/-- Valid parameters for a slice, including the case of the zero functional. -/
def IsSliceData (S : Set X) (φ : X →L[ℝ] ℝ) (α : ℝ) : Prop :=
  S.Nonempty ∧ Bornology.IsBounded S ∧ α < sSup (φ '' S)

/-- Dentability in the norm metric, with the domain conditions included. -/
def Dentable (S : Set X) : Prop :=
  S.Nonempty ∧ Bornology.IsBounded S ∧
    ∀ ε : ℝ, 0 < ε → ∃ (φ : X →L[ℝ] ℝ) (α : ℝ),
      α < sSup (φ '' S) ∧ Metric.diam (sliceCut S φ α) < ε

end Specs.JointAnalysis.AN08
