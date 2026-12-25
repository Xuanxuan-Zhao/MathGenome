import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Secants
import Mathlib.Analysis.Analytic.Basic

namespace Specs.JointGeometry.GEO13_D02_02

open _root_.JointGeometry.OrderedRing
open Specs.JointGeometry.GEO13_Secants
open Set Filter
open scoped Topology Asymptotics

/-- A Nash arc on a two-sided neighborhood, lying in the set for positive time
and having the prescribed nonzero-order leading term. -/
def HasNashLeadingTerm {n : ℕ} (S : Set (Coordinates n)) (a v : Coordinates n) : Prop :=
  ∃ (δ : ℝ) (γ : ℝ → Coordinates n) (k : ℕ),
    0 < δ ∧ 0 < k ∧ AnalyticOnNhd ℝ γ (Ioo (-δ) δ) ∧
    IsSemialgebraicMap
      (fun x : {x : Fin 1 → ℝ | x 0 ∈ Ioo (-δ) δ} => γ (x.val 0)) ∧
    γ 0 = a ∧ (∀ t ∈ Ioo 0 δ, γ t ∈ S) ∧
    (fun t => WithLp.toLp 2 (γ t - a - t ^ k • v)) =O[𝓝 (0 : ℝ)] (fun t => t ^ (k + 1))

def ConeNashLeadingTerm : Prop :=
  ∀ {n : ℕ} {S : Set (Coordinates n)} {a v : Coordinates n},
    IsSemialgebraic S → a ∈ closure S → v ≠ 0 →
    (v ∈ tangentCone S a ↔ HasNashLeadingTerm S a v)

def SecantConclusions : Prop :=
  SecantGraphSemialgebraic ∧ DirectionsClosed ∧ DirectionsSemialgebraic ∧
    ConeClosedSemialgebraic ∧ ConeSequence ∧ DirectionsIsolated

end Specs.JointGeometry.GEO13_D02_02
