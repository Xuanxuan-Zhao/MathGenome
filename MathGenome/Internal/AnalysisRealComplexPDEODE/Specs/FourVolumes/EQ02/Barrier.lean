import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.EReal.Lemmas

open Set Filter
open scoped Topology

noncomputable section
namespace FourVolumes.EQ02
universe u

/-! For a continuous scalar function on an interval, use any total representative
at points where the indicated side lies locally in the interval. -/

def diniUpperRight (u : ℝ → ℝ) (t : ℝ) : EReal :=
  limsup (fun h : ℝ => (((u (t + h) - u t) / h : ℝ) : EReal)) (𝓝[>] 0)

def diniLowerRight (u : ℝ → ℝ) (t : ℝ) : EReal :=
  liminf (fun h : ℝ => (((u (t + h) - u t) / h : ℝ) : EReal)) (𝓝[>] 0)

def diniUpperLeft (u : ℝ → ℝ) (t : ℝ) : EReal :=
  limsup (fun h : ℝ => (((u (t + h) - u t) / h : ℝ) : EReal)) (𝓝[<] 0)

def diniLowerLeft (u : ℝ → ℝ) (t : ℝ) : EReal :=
  liminf (fun h : ℝ => (((u (t + h) - u t) / h : ℝ) : EReal)) (𝓝[<] 0)

section

def BarrierField {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : Set ℝ) (U : Set (ℝ × E)) (f : ℝ → E → E) : Prop :=
  SolutionInterval T ∧ RelativelyOpenDomain T U ∧ ContinuousOn (Function.uncurry f) U

def BarrierCurve {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set (ℝ × E)) (I : Set ℝ) (u : ℝ → E) : Prop :=
  SolutionInterval I ∧ GraphIn U I u ∧ DifferentiableOn ℝ u I

/-- Evaluate on the curve's interval I, including its one-sided endpoints. -/
def barrierResidual {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E) (I : Set ℝ) (u : ℝ → E) (t : ℝ) : E :=
  derivWithin u I t - f t (u t)
end

section
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

def ComponentLE (x y : V) : Prop := ∀ i, x i ≤ y i

def ComponentLT (x y : V) : Prop := ∀ i, x i < y i

def ExteriorBallAt (K : Set V) (z p : V) : Prop :=
  z ∈ K ∧ p ≠ z ∧ Disjoint (Metric.ball p (dist p z)) K

def ExteriorNormal (K : Set V) (z v : V) : Prop :=
  ∃ p, ExteriorBallAt K z p ∧ v = p - z

/-- Nagumo's cone at z in a nonempty closed set K. -/
def nagumoCone (K : Set V) (z : V) : Set V :=
  {v | z ∈ K ∧ liminf (fun h : ℝ =>
    ((Metric.infDist (z + h • v) K / h : ℝ) : EReal)) (𝓝[>] 0) = 0}
end

namespace BarrierTypes

def diniUpperRight := (ℝ → ℝ) → ℝ → EReal
def diniLowerRight := (ℝ → ℝ) → ℝ → EReal
def diniUpperLeft := (ℝ → ℝ) → ℝ → EReal
def diniLowerLeft := (ℝ → ℝ) → ℝ → EReal

def BarrierField := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  Set ℝ → Set (ℝ × E) → (ℝ → E → E) → Prop

def BarrierCurve := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  Set (ℝ × E) → Set ℝ → (ℝ → E) → Prop

def barrierResidual := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  (ℝ → E → E) → Set ℝ → (ℝ → E) → ℝ → E

local notation "V" n:max => EuclideanSpace ℝ (Fin n)
def ComponentLE := ∀ {n : ℕ}, V n → V n → Prop
def ComponentLT := ∀ {n : ℕ}, V n → V n → Prop
def ExteriorBallAt := ∀ {n : ℕ}, Set (V n) → V n → V n → Prop
def ExteriorNormal := ∀ {n : ℕ}, Set (V n) → V n → V n → Prop
def nagumoCone := ∀ {n : ℕ}, Set (V n) → V n → Set (V n)

end BarrierTypes
end FourVolumes.EQ02
