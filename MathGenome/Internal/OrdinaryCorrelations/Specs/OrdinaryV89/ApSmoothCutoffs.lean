import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApBoxOuter
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Set
open Specs.OrdinaryV89.ApBoxOuter

namespace Specs.OrdinaryV89.ApSmoothCutoffs

abbrev flatExpType := ℝ → ℝ

noncomputable def flatExp : flatExpType := fun t =>
  if 0 < t then Real.exp (-1 / t) else 0

abbrev transitionType := ℝ → ℝ

noncomputable def transition : transitionType := fun t =>
  flatExp t / (flatExp t + flatExp (1 - t))

/-- A product of two outward transitions in each coordinate, of width `δ`. -/
abbrev boxCutoffType := ∀ {d : ℕ}, Box d → ℝ → Coordinates d → ℝ

noncomputable def boxCutoff : boxCutoffType := fun B δ x =>
  ∏ i, transition (1 + (x i - B.1 i) / δ) * transition (1 + (B.2 i - x i) / δ)

def FlatExpSmoothAndFlat : Prop :=
  ContDiff ℝ ∞ flatExp ∧ ∀ n : ℕ, iteratedDeriv n flatExp 0 = 0

def TransitionProperties : Prop :=
  ContDiff ℝ ∞ transition ∧ (∀ t, transition t ∈ Icc 0 1) ∧
    (∀ t ≤ 0, transition t = 0) ∧ (∀ t ≥ 1, transition t = 1)

def BoxCutoffProperties : Prop :=
  ∀ {d : ℕ} (B : Box d) {δ : ℝ}, 0 < δ →
    ContDiff ℝ ∞ (boxCutoff B δ) ∧ HasCompactSupport (boxCutoff B δ) ∧
    (∀ x, boxCutoff B δ x ∈ Icc 0 1) ∧ EqOn (boxCutoff B δ) 1 (boxSet B)

def BoxCutoffApproximation : Prop :=
  ∀ {d : ℕ} (B : Box d) {p : ℝ≥0∞}, 1 ≤ p → p ≠ (⊤ : ℝ≥0∞) →
    ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ δ > 0,
      eLpNorm (boxCutoff B δ - (boxSet B).indicator (fun _ => (1 : ℝ))) p
        (completedVolume d) < ε

/-- Approximation on an arbitrary open set, using ambient smooth functions with
compact topological support contained in that open set. The whole space is
included by taking `U = univ`. This includes real and complex functions. -/
def SmoothDenseOnOpen : Prop :=
  ∀ {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (Coordinates d)}, IsOpen U →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ (⊤ : ℝ≥0∞) →
    ∀ {f : Coordinates d → F}, MemLp f p ((completedVolume d).restrict U) →
    ∀ {ε : ℝ≥0∞}, 0 < ε → ∃ g : Coordinates d → F,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
        eLpNorm (f - g) p ((completedVolume d).restrict U) < ε

end Specs.OrdinaryV89.ApSmoothCutoffs
