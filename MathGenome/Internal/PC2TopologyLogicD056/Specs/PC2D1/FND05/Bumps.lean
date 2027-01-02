import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RealOperations
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace PC2D1.FND05.Bumps
open Enumeration MetricNames RationalCodes
noncomputable section
open scoped Classical

def entered (e s : ℕ) : Prop := e ∈ WStage e s
def first (e : ℕ) := if p : ∃ s, entered e s then Nat.find p else 0
def h := error
def c (e : ℕ) := error (e+1)
def w (e s : ℕ) := error (e+s+5)
def b (t : ℝ) := t * max 0 (1-t^2)^2
def bump (e s : ℕ) (x : ℝ) := h e * w e s * b ((x-c e)/w e s)
def term (e : ℕ) (x : ℝ) := if e ∈ K then bump e (first e) x else 0
def series (x : ℝ) := ∑' e, term e x
def partialSum (S : ℕ) (x : ℝ) :=
  ∑ e ∈ Finset.range (S+1), if entered e S then bump e (first e) x else 0

def profileSpec : Prop :=
  ∀ t, |b t| ≤ 1 ∧ HasDerivAt b (max 0 (1-t^2) * (1-5*t^2)) t
def geometrySpec : Prop :=
  (∀ e, e ∈ K ↔ entered e (first e)) ∧
  (∀ e s, entered e s → first e ≤ s) ∧
  (∀ e s, w e s ≤ c e / 16) ∧
  (∀ e s x, w e s < |x-c e| → bump e s x = 0) ∧
  (∀ e d s t x, |x-c e| ≤ w e s → |x-c d| ≤ w d t → e = d) ∧
  (∀ e s x, |x-c e| ≤ w e s →
    |bump e s x / x| ≤ h e * w e s / (c e - w e s)) ∧
  (∀ e s x, |deriv (bump e s) x| ≤ 4 * h e)
def tailSpec : Prop :=
  (∀ x, Summable fun e => term e x) ∧
  ∀ S x, |series x - partialSum S x| < error S
def smoothSpec : Prop :=
  ContDiff ℝ 1 series ∧ HasDerivAt series 0 0 ∧
  ∀ e, deriv series (c e) = if e ∈ K then h e else 0
def effectiveSpec : Prop := ComputableMap center center ∅ series

end
end PC2D1.FND05.Bumps
