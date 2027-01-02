import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.SchauderDirichlet
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.BallSchauderSolvability
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section
open Set Metric
open scoped ContDiff
open P201Specs P201Specs.Elliptic
open P201Specs.Elliptic.NewtonHessian P201Specs.Elliptic.ConstantSchauder
open P201Specs.Elliptic.VariableSchauder P201Specs.Elliptic.SchauderDirichlet
namespace IndexGeometry.GEO12.DiskDirichlet

abbrev Plane := Space 2
def disk : Domain 2 := BallSchauderSolvability.ballDomain 0 1
def D : Set Plane := closedBall 0 1

/-- The metric is specified by its dual on covectors, in Cartesian coordinates. -/
structure MetricData where
  a : Plane → Matrix (Fin 2) (Fin 2) ℝ
  positive : ∀ x ∈ D, (a x).PosDef
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) D

def density (g : MetricData) (x : Plane) : ℝ := (Real.sqrt (g.a x).det)⁻¹

/-- First-order part of div grad, bʲ = ρ⁻¹ ∂ᵢ(ρ gⁱʲ). -/
def drift (g : MetricData) (x : Plane) : Plane :=
  WithLp.toLp 2 fun j => (density g x)⁻¹ *
    ∑ i, firstPartialWithin (fun y => density g y * g.a y i j) D i x

def Solution (α : ℝ) (g : MetricData) (f u : Plane → ℝ) : Prop :=
  IsDirichletSolution α disk g.a (drift g) 0 f 0 u

def solvabilityType : Prop :=
  ∀ (g : MetricData) (α : ℝ), 0 < α → α < 1 →
  ∃ C : ℝ, 0 < C ∧ ∀ f : Plane → ℝ, IsHolderOn α f D →
    ∃ u, Solution α g f u ∧
      c2HolderUpToNormOn α u D ≤ C * holderNormOn α f D ∧
      ∀ v, Solution α g f v → EqOn v u D

def smoothnessType : Prop :=
  ∀ (g : MetricData) (α : ℝ), 0 < α → α < 1 →
  ∀ f u : Plane → ℝ, ContDiffOn ℝ ∞ f D → Solution α g f u → ContDiffOn ℝ ∞ u D

end IndexGeometry.GEO12.DiskDirichlet
