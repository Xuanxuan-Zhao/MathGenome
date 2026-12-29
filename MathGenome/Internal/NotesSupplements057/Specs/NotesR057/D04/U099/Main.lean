import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C07.FiniteSheetCounting
import Mathlib.Data.Set.Card

open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C07.FiniteSheetCounting.Model
open Specs.D04.C07.CoordinateCharts.Model
open Real

namespace Specs.NotesR057.D04.U099

/-- R057-D04-099. Fibers in the original open rectangle, including the rays. -/
def exactFibersType : Prop := ∀ y : E 2,
  let F := {p ∈ doubleDomain | polar p = y}
  let P := fun θ : ℝ => (WithLp.toLp 2 ![‖y‖, θ] : E 2)
  (y ∉ annulus → F = ∅) ∧
  (∀ p ∈ F, p 0 = ‖y‖) ∧
  (y ∈ annulus →
    ((0 < y 0 ∧ y 1 = 0) → F = {P (2 * π)} ∧ F.ncard = 1) ∧
    ((y 0 < 0 ∧ y 1 = 0) → F = {P π, P (3 * π)}) ∧
    (¬ (0 < y 0 ∧ y 1 = 0) →
      (∃ θ : ℝ, 0 < θ ∧ θ < 2 * π ∧ F = {P θ, P (θ + 2 * π)}) ∧
      F.ncard = 2))

end Specs.NotesR057.D04.U099
