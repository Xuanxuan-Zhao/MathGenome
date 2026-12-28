import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory Filter Metric Topology

namespace Specs.FourVolumeAnalysis.AN17

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

def concentrationType : Type :=
  ∀ {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ], ℝ → ℝ

def tightType : Type :=
  ∀ {d : ℕ} (μ : ℕ → Measure (E d)) [∀ j, IsFiniteMeasure (μ j)], ℝ → Prop

def splittingType : Type :=
  ∀ {d : ℕ} (μ : ℕ → Measure (E d)) [∀ j, IsFiniteMeasure (μ j)], ℝ → ℝ → Prop

/-- Evaluate at μ = μⱼ and r > 0 for Qⱼ(r). -/
noncomputable def concentration {d : ℕ} (μ : Measure (E d)) [IsFiniteMeasure μ]
    (r : ℝ) : ℝ :=
  ⨆ y : E d, μ.real (ball y r)

def tight {d : ℕ} (μ : ℕ → Measure (E d)) [∀ j, IsFiniteMeasure (μ j)]
    (m : ℝ) : Prop :=
  ∃ y : ℕ → E d, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ᶠ j in atTop, m - ε < (μ j).real (ball (y j) R)

/-- On the relabeled subsequence, m is the limiting total mass and a the inner mass. -/
def splitting {d : ℕ} (μ : ℕ → Measure (E d)) [∀ j, IsFiniteMeasure (μ j)]
    (m a : ℝ) : Prop :=
  ∃ (y : ℕ → E d) (r R : ℕ → ℝ),
    (∀ j, 0 < r j ∧ r j < R j) ∧
    Tendsto r atTop atTop ∧ Tendsto (fun j => R j - r j) atTop atTop ∧
    Tendsto (fun j => (μ j).real (ball (y j) (r j))) atTop (𝓝 a) ∧
    Tendsto (fun j => (μ j).real (ball (y j) (R j) \ ball (y j) (r j))) atTop (𝓝 0) ∧
    Tendsto (fun j => (μ j).real (ball (y j) (R j))ᶜ) atTop (𝓝 (m - a))

end Specs.FourVolumeAnalysis.AN17
