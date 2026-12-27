import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.RealCouple
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.Complex.Hadamard

noncomputable section
open Set Complex.HadamardThreeLines
open scoped ENNReal

namespace JointAnalysis.AN11.RealCouple
universe u v w
variable {V : Type u} {X₀ : Type v} {X₁ : Type w}
  [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  (C : RealCouple ℂ V X₀ X₁)

def sumMap : WithLp 1 (X₀ × X₁) →ₗ[ℂ] V :=
  (C.left.coprod C.right).comp (WithLp.linearEquiv 1 ℂ (X₀ × X₁)).toLinearMap

instance closed_sumKer : IsClosed (LinearMap.ker C.sumMap : Set (WithLp 1 (X₀ × X₁))) :=
  C.closed_kernel.preimage (WithLp.prod_continuous_ofLp 1 X₀ X₁)

abbrev StripSum := WithLp 1 (X₀ × X₁) ⧸ LinearMap.ker C.sumMap

def sumValue : C.StripSum →ₗ[ℂ] V :=
  (LinearMap.range C.sumMap).subtype.comp C.sumMap.quotKerEquivRange.toLinearMap

/-- Values outside the closed strip are immaterial. The two traces are
recorded in their original norms and identified in the common ambient space. -/
structure Strip where
  map : ℂ → C.StripSum
  cont : ContinuousOn map (verticalClosedStrip 0 1)
  bounded : BddAbove ((norm ∘ map) '' verticalClosedStrip 0 1)
  holo : DifferentiableOn ℂ map (verticalStrip 0 1)
  trace₀ : ℝ → X₀
  trace₁ : ℝ → X₁
  cont₀ : Continuous trace₀
  cont₁ : Continuous trace₁
  bounded₀ : BddAbove (range (norm ∘ trace₀))
  bounded₁ : BddAbove (range (norm ∘ trace₁))
  eq₀ : ∀ t : ℝ, C.sumValue (map (t * Complex.I)) = C.left (trace₀ t)
  eq₁ : ∀ t : ℝ, C.sumValue (map (1 + t * Complex.I)) = C.right (trace₁ t)

def boundaryNorm (F : C.Strip) : ℝ :=
  max (⨆ t, ‖F.trace₀ t‖) (⨆ t, ‖F.trace₁ t‖)

def complexSpace (θ : ℝ) : Set V :=
  {x | θ ∈ Ioo (0 : ℝ) 1 ∧ ∃ F : C.Strip, C.sumValue (F.map θ) = x}

def complexNorm (θ : ℝ) (x : C.complexSpace θ) : ℝ :=
  sInf {r | ∃ F : C.Strip, C.sumValue (F.map θ) = x.val ∧ r = C.boundaryNorm F}

namespace Spec
abbrev stripFamily := @Strip
abbrev StripSumType :=
  ∀ {V : Type u} {X₀ : Type v} {X₁ : Type w}
  [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  (_C : RealCouple ℂ V X₀ X₁), Type (max v w)
abbrev sumValueType :=
  ∀ {V : Type u} {X₀ : Type v} {X₁ : Type w}
  [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  (C : RealCouple ℂ V X₀ X₁), C.StripSum →ₗ[ℂ] V
abbrev StripType :=
  ∀ {V : Type u} {X₀ : Type v} {X₁ : Type w}
  [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  (_C : RealCouple ℂ V X₀ X₁), Type (max v w)
abbrev boundaryNormType :=
  ∀ {V : Type u} {X₀ : Type v} {X₁ : Type w}
  [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  (C : RealCouple ℂ V X₀ X₁), C.Strip → ℝ
abbrev complexSpaceType :=
  ∀ {V : Type u} {X₀ : Type v} {X₁ : Type w}
  [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  (_C : RealCouple ℂ V X₀ X₁), ℝ → Set V
abbrev complexNormType :=
  ∀ {V : Type u} {X₀ : Type v} {X₁ : Type w}
  [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  (C : RealCouple ℂ V X₀ X₁), ∀ θ : ℝ, C.complexSpace θ → ℝ
def sumKType :=
  ∀ {V : Type u} {X₀ : Type v} {X₁ : Type w}
  [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  (C : RealCouple ℂ V X₀ X₁), ∀ x : C.StripSum, ‖x‖ₑ = C.K 1 (C.sumValue x)
end Spec
end JointAnalysis.AN11.RealCouple
