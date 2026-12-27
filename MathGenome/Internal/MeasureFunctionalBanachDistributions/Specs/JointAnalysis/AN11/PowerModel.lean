import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_01
import Mathlib.MeasureTheory.Function.LpSpace.Basic

noncomputable section
open MeasureTheory
open scoped ENNReal
open P102.Specs.U3 (Euclidean WeakTempered)
namespace Specs.JointAnalysis.AN11.PowerModel
open Diagonal

/- The ambient dimension is n+1, with n positive in both trace ranges. -/
variable {n : ℕ}

def tangential (x : Euclidean (n+1)) : Euclidean n :=
  WithLp.toLp 2 fun i => x i.castSucc
def vertical (x : Euclidean (n+1)) : ℝ := x (Fin.last n)
def joinPoint (y : Euclidean n) (t : ℝ) : Euclidean (n+1) :=
  WithLp.toLp 2 (Fin.snoc (fun i => y i) t)
def tangentialAxis (a : Axis (n+1)) : Axis n := fun i => a i.castSucc
def linePower (γ t : ℝ) := |t| ^ γ
def weight (γ : ℝ) (x : Euclidean (n+1)) := linePower γ (vertical x)
def sigma (a : Axis (n+1)) (γ : ℝ) (p : ℝ≥0∞) : ℝ :=
  if p = ∞ then 0 else a (Fin.last n) * (1 + γ) / p.toReal
def besovRange (a : Axis (n+1)) (γ : ℝ) (p q : ℝ≥0∞) :=
  0 < n ∧ Valid a ∧ -1 < γ ∧ 1 ≤ p ∧ 1 ≤ q
def triebelRange (a : Axis (n+1)) (γ : ℝ) (p q : ℝ≥0∞) :=
  besovRange a γ p q ∧ p < ∞
def slice (g : Euclidean (n+1) → ℂ) (y : Euclidean n) := g (joinPoint y 0)
def traceBlock (φ : ℕ → Symbol (n+1)) (u : WeakTempered (n+1)) (j : ℕ) :=
  slice (blockFun φ u j)
/-- Graph of the dyadic trace on its domain of Lᵖ summation. -/
def HasTrace (φ : ℕ → Symbol (n+1)) (u : WeakTempered (n+1)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Lp ℂ p (volume : Measure (Euclidean n))) :=
  ∃ h : ∀ j, MemLp (traceBlock φ u j) p volume,
    HasSum (fun j => (h j).toLp (traceBlock φ u j)) v

def lineAhType : Prop := ∀ {γ h : ℝ}, -1 < γ → 1 < h → 1 + γ < h →
  LineAh h (linePower γ)
def allowedType : Prop := ∀ {n : ℕ} (a : Axis (n+1)) {γ : ℝ}, -1 < γ →
  Allowed a (weight γ)
def powerAhType : Prop := ∀ {n : ℕ} (a : Axis (n+1)) {γ h : ℝ},
  -1 < γ → 1 < h → 1 + γ < h → Ah a h (weight γ)
abbrev tangentialType := type_of% @tangential
abbrev verticalType := type_of% @vertical
abbrev joinPointType := type_of% @joinPoint
abbrev tangentialAxisType := type_of% @tangentialAxis
abbrev linePowerType := type_of% @linePower
abbrev weightType := type_of% @weight
abbrev sigmaType := type_of% @sigma
abbrev besovRangeType := type_of% @besovRange
abbrev triebelRangeType := type_of% @triebelRange
abbrev sliceType := type_of% @slice
abbrev traceBlockType := type_of% @traceBlock
abbrev HasTraceType := type_of% @HasTrace
end Specs.JointAnalysis.AN11.PowerModel
