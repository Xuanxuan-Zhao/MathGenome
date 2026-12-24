import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MThreeMetric
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHorizontal
import Mathlib.Analysis.Convex.PathConnected

open Set Filter Function
open scoped Asymptotics ENNReal Topology

namespace Specs.YeChenExp.MThreeLift

open Base Exp MThreeData Geometry MHorizontal

/-- The exception is the union of the backward orbits of all deleted points
over the sequence of scales, including time zero. -/
def liftException (c : Parameter) (s : ℕ → ThreeMarkedOrbitData) : Set ℂ :=
  ⋃ k : ℕ, ⋃ j : ℕ, ((f (c : ℂ))^[j]) ⁻¹' punctures c (s k)

def threeMarked_liftException_type : Prop :=
  ∀ (c : Parameter) (s : ℕ → ThreeMarkedOrbitData),
    (liftException c s).Countable ∧ planeArea (liftException c s) = 0

/-- Every sufficiently small radius has a first entry, with the uniform
logarithmic overshoot bound (8.5). -/
def FirstEntryBound (c : Parameter) (E : Set ℂ) (C : ℝ) : Prop :=
  ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) r₀, ∀ x ∈ E,
    ∃ n : ℕ, ‖(f (c : ℂ))^[n] x‖ < r ∧
      (∀ j < n, r ≤ ‖(f (c : ℂ))^[j] x‖) ∧
      Real.exp (-C) * r ≤ ‖(f (c : ℂ))^[n] x‖

noncomputable def entryRadius (s : ThreeMarkedOrbitData) (A : ℝ) : ℝ :=
  ‖s.z 2‖ * Real.exp (-A)

/-- The time is the first crossing of the line, one step before disk entry. -/
def FirstCrossing (c : Parameter) (x : ℂ) (h A : ℝ) (n : ℕ) : Prop :=
  ((f (c : ℂ))^[n] x).re < h - A ∧
    ∀ j < n, h - A ≤ ((f (c : ℂ))^[j] x).re

def threeMarked_firstCrossing_type : Prop :=
  ∀ {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData} {A : ℕ → ℝ}
    {E : Set ℂ} {C : ℝ},
    Admissible c l s → Tendsto A l atTop →
    (∃ r > (0 : ℝ), ∀ x ∈ E, r ≤ ‖x‖) → FirstEntryBound c E C →
    ∀ᶠ k in l, ∀ x ∈ E, ∃ n : ℕ,
      FirstCrossing c x (h c (s k)) (A k) n ∧
      (let T := h c (s k) - ((f (c : ℂ))^[n] x).re
       A k < T ∧ T ≤ A k + C) ∧
      (∀ j ≤ n, entryRadius (s k) (A k) ≤ ‖(f (c : ℂ))^[j] x‖) ∧
      ‖(f (c : ℂ))^[n + 1] x‖ < entryRadius (s k) (A k)

def threeMarked_barrierDistance_type : Prop :=
  ∀ {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData} {A : ℕ → ℝ},
    Admissible c l s → Tendsto A l atTop → A =o[l] (fun k => J (s k)) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in l, ∀ z ∈ Y c (s k),
      entryRadius (s k) (A k) ≤ ‖z‖ → h c (s k) - A k ≤ z.re →
      ∀ w ∈ Y c (s k), (‖w‖ = d (s k) ∨ w.re = h c (s k) - 2 * A k) →
        ENNReal.ofReal ε ≤ hyperbolicDistance (Y c (s k)) z w

def threeMarked_radialLength_type : Prop :=
  ∀ {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData} {A : ℕ → ℝ},
    Admissible c l s → Tendsto A l atTop → A =o[l] (fun k => J (s k)) →
    ∀ (C S : ℝ), 0 < S → ∃ K > (0 : ℝ), ∀ᶠ k in l,
      ∀ σ : ℂ, A k < h c (s k) - σ.re → h c (s k) - σ.re ≤ A k + C →
        ∀ z ∈ hyperbolicBall {w : ℂ | w.re < h c (s k)} σ (ENNReal.ofReal S),
          range (Path.segment σ z) ⊆ X c (s k) ∧
          hyperbolicLength (X c (s k)) (Path.segment σ z) ≤
            ENNReal.ofReal (K * (A k / J (s k)))

/-- Every earlier image of the chart is in the strict comparison region. -/
def StaysInside (c : Parameter) (s : ThreeMarkedOrbitData) (A : ℝ)
    {x : ℂ} (P : HorizontalChart c x) : Prop :=
  ∀ j < P.k, ∀ ζ ∈ horizontalChartDomain P.S,
    let w := (f (c : ℂ))^[j] (P.P ζ)
    w ∈ Y c s ∧ d s < ‖w‖ ∧ h c s - 2 * A < w.re

def threeMarked_horizontalCharts_type : Prop :=
  ∀ {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData} {A : ℕ → ℝ}
    {E : Set ℂ} {C : ℝ},
    l ≤ atTop → Admissible c l s → Tendsto A l atTop → A =o[l] (fun k => J (s k)) →
    Bornology.IsBounded E → (∃ r > (0 : ℝ), ∀ x ∈ E, r ≤ ‖x‖) →
    FirstEntryBound c E C →
    ∃ S : ℕ → ℝ, Tendsto S l atTop ∧ Tendsto (fun k => h c (s k)) l atBot ∧
      ∀ᶠ k in l, ∀ x ∈ E \ liftException c s, ∃ P : HorizontalChart c x,
        P.h = h c (s k) ∧ P.S = ENNReal.ofReal (S k) ∧
        FirstCrossing c x (h c (s k)) (A k) P.k ∧
        A k < P.B ∧ P.B ≤ A k + C ∧ StaysInside c (s k) (A k) P

end Specs.YeChenExp.MThreeLift
