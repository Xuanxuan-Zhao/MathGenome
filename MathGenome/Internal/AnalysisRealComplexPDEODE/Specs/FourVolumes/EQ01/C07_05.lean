import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace FourVolumes.EQ01.C07_05.Spec
open FourVolumes.EQ01.Forms.Spec

def removingCompactShift : Prop :=
  ∀ {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (j : V →L[𝕜] H), Function.Injective j → IsCompactOperator j →
    ∀ (A : Form 𝕜 V V) (ω : ℝ) (S : V ≃L[𝕜] Antidual 𝕜 V),
    (∀ u v, S u v = A u v + (ω : 𝕜) * paperInner 𝕜 (j u) (j v)) →
    IsClosed (A.range : Set (Antidual 𝕜 V)) ∧
    FiniteDimensional 𝕜 A.ker ∧ FiniteDimensional 𝕜 (Antidual 𝕜 V ⧸ A.range) ∧
    Module.finrank 𝕜 A.ker = Module.finrank 𝕜 (Antidual 𝕜 V ⧸ A.range) ∧
    ∀ f : Antidual 𝕜 V,
      ((∃ u, A u = f) ↔ ∀ w, (∀ v, A v w = 0) → f w = 0) ∧
      ∀ u, A u = f → ∀ x, A x = f ↔ x - u ∈ A.ker

def zeroExample : Prop :=
  ∀ (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [FiniteDimensional 𝕜 V] [Nontrivial V],
    let j := ContinuousLinearMap.id 𝕜 V
    let A : Form 𝕜 V V := 0
    Function.Injective j ∧ IsCompactOperator j ∧
    (∃ S : V ≃L[𝕜] Antidual 𝕜 V, ∀ u v, S u v = A u v + paperInner 𝕜 (j u) (j v)) ∧
    (∃ f : Antidual 𝕜 V, ¬ ∃ u, A u = f) ∧ ¬ Function.Injective A

end FourVolumes.EQ01.C07_05.Spec
