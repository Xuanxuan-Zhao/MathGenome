import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

namespace OrdinaryV89.ApRiesz.Specs

open InnerProductSpace MeasureTheory
open scoped ComplexConjugate

universe u v w

/-- The nonzero Gram–Schmidt residuals of a dense sequence, normalized and indexed
by their original positions, form a complete orthonormal family. -/
def DenseGramSchmidt : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (f : ℕ → E), DenseRange f →
    let e : {n : ℕ // gramSchmidt 𝕜 f n ≠ 0} → E := fun n => gramSchmidtNormed 𝕜 f n
    Orthonormal 𝕜 e ∧ (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤

/-- In a separable Hilbert space the Gram–Schmidt family from a dense sequence
has a Hilbert basis structure. Its index set is a subtype of the naturals,
allowing both the finite case (including the empty case) and the infinite case. -/
def SeparableHilbertBasis : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E],
    ∃ f : ℕ → E, DenseRange f ∧
      ∃ b : HilbertBasis {n : ℕ // gramSchmidt 𝕜 f n ≠ 0} 𝕜 E,
        ∀ n, b n = gramSchmidtNormed 𝕜 f n

/-- Parseval's identity for a complete orthonormal family, with convergence of
the sum of squared coefficient norms. -/
def Parseval : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {ι : Type w} (e : ι → E), Orthonormal 𝕜 e →
    (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤ →
    ∀ x : E, HasSum (fun i => ‖inner 𝕜 (e i) x‖ ^ 2) (‖x‖ ^ 2)

/-- A nonzero functional attains 1. For any such input, the projection residual
is nonzero and gives the paper's formula for the functional. -/
def KernelProjectionRepresentation : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (ℓ : E →L[𝕜] 𝕜), ℓ ≠ 0 →
    (∃ x : E, ℓ x = 1) ∧
    (∀ x : E, ℓ x = 1 →
      let w := x - ℓ.ker.starProjection x
      w ≠ 0 ∧ ∀ y : E, ℓ y = inner 𝕜 w y / (‖w‖ : 𝕜) ^ 2)

/-- Riesz representation, with the zero functional represented by the zero vector. -/
def RieszRepresentation : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (ℓ : E →L[𝕜] 𝕜),
    ∃! v : E, (∀ y : E, ℓ y = inner 𝕜 v y) ∧ (ℓ = 0 → v = 0)

/-- Existence and uniqueness of the bounded adjoint with the second-slot convention. -/
def Adjoint : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (A : E →L[𝕜] F),
    ∃! B : F →L[𝕜] E, ∀ (h : F) (x : E), inner 𝕜 h (A x) = inner 𝕜 (B h) x

/-- On complex L², the paper's pairing ⟨h,u⟩ is the companion's first-slot pairing
(u,h), given by the integral of u times the conjugate of h. -/
def CompanionInnerProduct : Prop :=
  ∀ {M : Type u} [MeasurableSpace M] (μ : Measure M) (h u : Lp ℂ 2 μ),
    inner ℂ h u = ∫ m, u m * conj (h m) ∂μ

end OrdinaryV89.ApRiesz.Specs
