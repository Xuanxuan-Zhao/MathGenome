import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch01.AutonomousParameters
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch04.MaximalSolutionMap
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch05.CompactTube
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set Metric D13Unified
open scoped ContDiff
open Specs.D13Unified.Ch01.AutonomousParameters
open Specs.D13Unified.Ch04.MaximalSolutionMap

namespace Specs.YeChenII.FlowExist

/-- The open state domain is measured in the Euclidean plane `ℂ`, with
real differentiation. Autonomous evaluation uses the shared D13 convention. -/
abbrev Field := AutonomousODE ℂ

abbrev dynamics (X : Field) := autonomousToODEValue X
abbrev velocity (X : Field) := autonomousEvalValue X
abbrev C1 (X : Field) := ContDiffOn ℝ 1 (velocity X) X.domain
abbrev Trajectory (X : Field) := classicalAutonomousSolutionOnValue X

/-- The interval and curve are the shared canonical maximal solution at time zero.
Only values at times in the interval have a dynamical interpretation. -/
abbrev timeInterval (X : Field) (x : ℂ) := maximalIntervalValue (dynamics X) 0 x
abbrev flow (X : Field) (t : ℝ) (x : ℂ) := solutionCurveValue (dynamics X) 0 x t

def LocalExistence : Prop :=
  ∀ (X : Field), C1 X → ∀ x ∈ X.domain,
    ∃ r h : ℝ, 0 < r ∧ 0 < h ∧ closedBall x r ⊆ X.domain ∧
      ∀ y ∈ closedBall x (r / 2),
        Icc (-h) h ⊆ (timeInterval X y).carrier ∧
          MapsTo (fun t => flow X t y) (Icc (-h) h) (closedBall x r)

def MaximalTrajectory : Prop :=
  ∀ (X : Field), C1 X → ∀ x ∈ X.domain,
    let I := timeInterval X x
    let u := fun t => flow X t x
    Trajectory X I u ∧ 0 ∈ I.carrier ∧ u 0 = x ∧
      ∀ (J : OpenTimeInterval) (v : ℝ → ℂ), Trajectory X J v →
        0 ∈ J.carrier → v 0 = x → J.carrier ⊆ I.carrier ∧ EqOn u v J.carrier

def Uniqueness : Prop :=
  ∀ (X : Field), C1 X → ∀ (I J : OpenTimeInterval) (u v : ℝ → ℂ),
    Trajectory X I u → Trajectory X J v →
    ∀ s ∈ I.carrier ∩ J.carrier, u s = v s → EqOn u v (I.carrier ∩ J.carrier)

def FlowLaw : Prop :=
  ∀ (X : Field), C1 X → ∀ x ∈ X.domain, ∀ s ∈ (timeInterval X x).carrier,
    flow X s x ∈ X.domain ∧
      ∀ t : ℝ, (t ∈ (timeInterval X (flow X s x)).carrier ↔
        s + t ∈ (timeInterval X x).carrier) ∧
        (t ∈ (timeInterval X (flow X s x)).carrier →
          flow X t (flow X s x) = flow X (s + t) x)

def RightContinuation : Prop :=
  ∀ (X : Field), C1 X → ∀ (I : OpenTimeInterval) (u : ℝ → ℂ)
    (a : EReal) (b : ℝ), Trajectory X I u →
      I.carrier = {t : ℝ | a < (t : EReal) ∧ t < b} →
      ∀ (K : Set ℂ), IsCompact K → K ⊆ X.domain →
        (∃ c < b, MapsTo u (I.carrier ∩ Ici c) K) →
        ∃ ε > 0, ∃ (J : OpenTimeInterval) (v : ℝ → ℂ),
          J.carrier = {t : ℝ | a < (t : EReal) ∧ t < b + ε} ∧
          Trajectory X J v ∧ EqOn v u I.carrier

def LeftContinuation : Prop :=
  ∀ (X : Field), C1 X → ∀ (I : OpenTimeInterval) (u : ℝ → ℂ)
    (a : ℝ) (b : EReal), Trajectory X I u →
      I.carrier = {t : ℝ | a < t ∧ (t : EReal) < b} →
      ∀ (K : Set ℂ), IsCompact K → K ⊆ X.domain →
        (∃ c > a, MapsTo u (I.carrier ∩ Iic c) K) →
        ∃ ε > 0, ∃ (J : OpenTimeInterval) (v : ℝ → ℂ),
          J.carrier = {t : ℝ | a - ε < t ∧ (t : EReal) < b} ∧
          Trajectory X J v ∧ EqOn v u I.carrier

def CompleteFlow : Prop :=
  ∀ (X : Field), X.domain = univ → ContDiff ℝ ∞ (velocity X) →
    HasCompactSupport (velocity X) → ∀ x : ℂ, (timeInterval X x).carrier = univ

/-- A comparison on any common state box, with no Lipschitz requirement on
the second field beyond the stated solution and its continuous velocity. -/
def Comparison : Prop :=
  ∀ (X Y : Field) (B : Set ℂ), B ⊆ X.domain → B ⊆ Y.domain →
    ∀ (a b s L δ : ℝ) (u v : ℝ → ℂ), s ∈ Icc a b → 0 ≤ L → 0 ≤ δ →
      MapsTo u (Icc a b) B → MapsTo v (Icc a b) B →
      (∀ t ∈ Icc a b, HasDerivWithinAt u (velocity X (u t)) (Icc a b) t) →
      (∀ t ∈ Icc a b, HasDerivWithinAt v (velocity Y (v t)) (Icc a b) t) →
      (∀ z ∈ B, ∀ w ∈ B, ‖velocity X z - velocity X w‖ ≤ L * ‖z - w‖) →
      (∀ z ∈ B, ‖velocity X z - velocity Y z‖ ≤ δ) →
      ∀ t ∈ Icc a b,
        ‖u t - v t‖ ≤ Real.exp (L * |t - s|) * (‖u s - v s‖ + |t - s| * δ)

/-- A compact tube with a positive state margin, and persistence with a
quantitative bound on the entire fixed time interval. -/
def CompactTimeStability : Prop :=
  ∀ (X : Field), C1 X → ∀ x ∈ X.domain, ∀ a b : ℝ, 0 ∈ Icc a b →
    Icc a b ⊆ (timeInterval X x).carrier →
    let u := fun t => flow X t x
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 ≤ L ∧ IsCompact (closedTube u a b ρ) ∧
      closedTube u a b ρ ⊆ (dynamics X).domain ∧
      ∀ (Y : Field), C1 Y → closedTube u a b ρ ⊆ (dynamics Y).domain →
        ∀ δ : ℝ, 0 ≤ δ →
        (∀ q ∈ closedTube u a b ρ, ‖velocity Y q.2 - velocity X q.2‖ ≤ δ) →
        ∀ y : ℂ, Real.exp (L * (b - a)) * (‖y - x‖ + (b - a) * δ) < ρ / 2 →
          Icc a b ⊆ (timeInterval Y y).carrier ∧ y ∈ Y.domain ∧
          ∀ t ∈ Icc a b,
            ‖flow Y t y - u t‖ ≤
              Real.exp (L * |t|) * (‖y - x‖ + |t| * δ) ∧
            ‖flow Y t y - u t‖ < ρ / 2

end Specs.YeChenII.FlowExist
