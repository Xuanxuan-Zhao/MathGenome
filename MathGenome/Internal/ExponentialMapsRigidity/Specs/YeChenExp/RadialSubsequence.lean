import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CircleParseval
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Specs.YeChenExp.RadialSubsequence

open CircleParseval (trace)
open Base (unitDisk)

/-- Angular Lebesgue measure representing arc length. Its normalization by
(2pi) gives the same (L^2) convergence, summability and null sets. -/
def angleMeasure : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))

abbrev BoundaryL2 := Lp ℂ 2 angleMeasure

/-- A square-integrable angular function as an (L^2) class. -/
def angularL2 (f : ℝ → ℂ) : BoundaryL2 := by
  classical
  exact if h : MemLp f 2 angleMeasure then h.toLp f else 0

def weightedDerivative (g : ℂ → ℂ) (r t : ℝ) : ℂ :=
  ((1 - r : ℝ) : ℂ) * trace (deriv g) r t

def BoundedHolomorphic (g : ℂ → ℂ) : Prop :=
  D12Complex.HolomorphicOn unitDisk g ∧ ∃ M : ℝ, ∀ z ∈ unitDisk, ‖g z‖ ≤ M

def radialL2Limit_type : Prop :=
  ∀ g, BoundedHolomorphic g →
    ∃ G : BoundaryL2, Tendsto (fun r ↦ angularL2 (trace g r)) (𝓝[<] (1 : ℝ)) (𝓝 G)

def radialDerivativeL2_type : Prop :=
  ∀ g, BoundedHolomorphic g →
    Tendsto (fun r ↦ angularL2 (weightedDerivative g r)) (𝓝[<] (1 : ℝ)) (𝓝 0)

def commonRadialSubsequence_type : Prop :=
  ∀ p b, BoundedHolomorphic p → BoundedHolomorphic b →
    ∃ (P B : BoundaryL2) (r : ℕ → ℝ),
      Tendsto (fun s ↦ angularL2 (trace p s)) (𝓝[<] (1 : ℝ)) (𝓝 P) ∧
      Tendsto (fun s ↦ angularL2 (trace b s)) (𝓝[<] (1 : ℝ)) (𝓝 B) ∧
      StrictMono r ∧ (∀ j, r j ∈ Ioo 0 1) ∧ Tendsto r atTop (𝓝 1) ∧
      Summable (fun j ↦ ‖angularL2 (trace p (r j)) - P‖ ^ 2 +
        ‖angularL2 (trace b (r j)) - B‖ ^ 2 +
        ‖angularL2 (weightedDerivative p (r j))‖ ^ 2) ∧
      ∀ᵐ t ∂angleMeasure,
        Tendsto (fun j ↦ trace p (r j) t) atTop (𝓝 (P t)) ∧
        Tendsto (fun j ↦ trace b (r j) t) atTop (𝓝 (B t)) ∧
        Tendsto (fun j ↦ weightedDerivative p (r j) t) atTop (𝓝 0)

/-- The boundary assertion applies pointwise to any direction with the two
convergences, hence in particular to the common subsequence almost everywhere. -/
def radialCoverLimit_mem_frontier_type : Prop :=
  ∀ (U : Set ℂ) (p : ℂ → ℂ), Geometry.PlaneHolomorphicCover unitDisk U p →
    ∀ (r : ℕ → ℝ), (∀ j, r j ∈ Ioo 0 1) →
    ∀ (t : ℝ) (q : ℂ),
      Tendsto (fun j ↦ trace p (r j) t) atTop (𝓝 q) →
      Tendsto (fun j ↦ weightedDerivative p (r j) t) atTop (𝓝 0) →
      q ∈ frontier U

end Specs.YeChenExp.RadialSubsequence
