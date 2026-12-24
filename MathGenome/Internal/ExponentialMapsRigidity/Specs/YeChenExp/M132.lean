import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHorizontalLift

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.M132

open Base (disk planeArea)
open MHorizontal (HorizontalChart)

abbrev Charts (c : Exp.Parameter) (E : Set ℂ) := (n : ℕ) → (x : E) → HorizontalChart c x

structure ChartHypotheses {c : Exp.Parameter} {E : Set ℂ}
    (R : ℝ) (μ : ℂ → ℂ) (P : Charts c E) : Prop where
  invariant : Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ
  measurableSet : NullMeasurableSet E planeArea
  subset : E ⊆ Julia.J c ∩ disk 0 R
  lebesguePoint : ∀ x : E, Field.IsLebesguePoint μ x
  unit : ∀ x : E, ‖μ x‖ = 1
  height : ∀ x : E, Tendsto (fun n => (P n x).h) atTop atBot
  depth : ∀ x : E, Tendsto (fun n => (P n x).B) atTop atTop
  radius : ∀ x : E, Tendsto (fun n => (P n x).S) atTop (𝓝 ∞)

structure StretchHypotheses {c : Exp.Parameter} {E : Set ℂ}
    (P : Charts c E) (N : ℝ) (K : ℕ) (A : ℕ → Set ℂ) : Prop where
  one_lt : 1 < N
  countable_labels : ∀ n, (range fun x : E => ((P n x).k, (P n x).h)).Countable
  measurable_fiber : ∀ n (l : ℕ × ℝ),
    NullMeasurableSet {x : ℂ | ∃ hx : x ∈ E, ((P n ⟨x, hx⟩).k, (P n ⟨x, hx⟩).h) = l}
      planeArea
  measurable_A : ∀ n, NullMeasurableSet (A n) planeArea
  subset : ∀ n, A n ⊆ E
  radius : ∀ n (x : A n), ENNReal.ofReal (Real.log N) < (P n ⟨x, subset n x.property⟩).S
  /-- Convergence to one of the membership indicators is eventual membership
  at almost every point of the restricted measure. -/
  eventually_mem : ∀ᵐ x ∂planeArea.restrict E, ∀ᶠ n in atTop, x ∈ A n
  multiplicity : ∀ n y, ({x : ℂ | ∃ hx : x ∈ A n,
    (P n ⟨x, subset n hx⟩).P (-(N : ℂ)) = y} : Set ℂ).encard ≤ K

/-- The two limits of Lemma 13.2 at every marked Lebesgue point. -/
def horizontal_stretch_limits_type : Prop :=
  ∀ (c : Exp.Parameter) (R : ℝ) (μ : ℂ → ℂ) (E : Set ℂ) (P : Charts c E),
    ChartHypotheses R μ P →
    ∀ (x : E) (N : ℝ), 1 < N →
      Tendsto (fun n => (P n x).P (-(N : ℂ))) atTop (𝓝 (x : ℂ)) ∧
      Tendsto (fun n => deriv (P n x).P (-(N : ℂ)) / deriv (P n x).P (-1)) atTop (𝓝 1)

/-- The area bound for a fixed horizontal stretch factor. -/
def horizontal_stretch_area_type : Prop :=
  ∀ (c : Exp.Parameter) (R : ℝ) (μ : ℂ → ℂ) (E : Set ℂ) (P : Charts c E),
    ChartHypotheses R μ P →
    ∀ (N : ℝ) (K : ℕ) (A : ℕ → Set ℂ), StretchHypotheses P N K A →
      ENNReal.ofReal N * planeArea E ≤ (K : ℝ≥0∞) * ENNReal.ofReal (Real.pi * (R + 1) ^ 2)

/-- The source set has zero area if the stretch factors are unbounded
with a common source set, radius and multiplicity bound. -/
def horizontal_stretch_null_type : Prop :=
  ∀ (c : Exp.Parameter) (R : ℝ) (μ : ℂ → ℂ) (E : Set ℂ) (K : ℕ),
    (∀ L : ℝ, ∃ N > L, ∃ (P : Charts c E) (A : ℕ → Set ℂ),
      ChartHypotheses R μ P ∧ StretchHypotheses P N K A) →
    planeArea E = 0

end Specs.YeChenExp.M132
