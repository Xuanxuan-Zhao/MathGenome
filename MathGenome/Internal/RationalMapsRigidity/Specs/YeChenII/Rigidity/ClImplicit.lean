import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.OpenPartialHomeomorph.Defs

namespace YeChenII.ClImplicitSpec

universe u v

/-- The complex derivative on an open set depends continuously on the point. -/
def holomorphicFDerivContinuous_type : Prop :=
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Set E} {f : E → F}, IsOpen U → DifferentiableOn ℂ f U →
    ContinuousOn (fderiv ℂ f) U

/-- A local inverse on open neighborhoods, with its complex derivative at the base point. -/
def holomorphicLocalInverse_type : Prop :=
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Set E} {f : E → F} {a : E} {L : E ≃L[ℂ] F},
    IsOpen U → a ∈ U → DifferentiableOn ℂ f U →
    HasFDerivAt f (L : E →L[ℂ] F) a →
    ∃ e : OpenPartialHomeomorph E F,
      (e : E → F) = f ∧ a ∈ e.source ∧ e.source ⊆ U ∧
        DifferentiableOn ℂ e.symm e.target ∧
        HasFDerivAt e.symm (L.symm : F →L[ℂ] E) (f a)

/-- The zeros near a scalar simple zero form the graph of a holomorphic function
of the parameters. -/
def holomorphicSimpleZero_type : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set (E × ℂ)} {P : E × ℂ → ℂ} {b₀ : E} {z₀ : ℂ},
    IsOpen U → (b₀, z₀) ∈ U → DifferentiableOn ℂ P U →
    P (b₀, z₀) = 0 → deriv (fun z => P (b₀, z)) z₀ ≠ 0 →
    ∃ (V : Set E) (W : Set ℂ) (g : E → ℂ),
      IsOpen V ∧ IsOpen W ∧ b₀ ∈ V ∧ z₀ ∈ W ∧ V ×ˢ W ⊆ U ∧
        g b₀ = z₀ ∧ DifferentiableOn ℂ g V ∧ Set.MapsTo g V W ∧
        ∀ b ∈ V, ∀ z ∈ W, P (b, z) = 0 ↔ z = g b

end YeChenII.ClImplicitSpec
