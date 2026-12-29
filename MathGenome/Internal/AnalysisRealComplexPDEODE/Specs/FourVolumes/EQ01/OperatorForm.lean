import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Triple
import Mathlib.LinearAlgebra.LinearPMap

noncomputable section
namespace FourVolumes.EQ01.OperatorForm.Spec
open Forms.Spec Triple.Spec
universe u v w

def partGraphType :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (a : Form 𝕜 V V), Submodule 𝕜 (H × H)

def partGraph {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (a : Form 𝕜 V V) : Submodule 𝕜 (H × H) where
  carrier := {p | ∃ v, i.val v = p.1 ∧ a v = j i p.2}
  zero_mem' := ⟨0, map_zero _, by change a 0 = j i 0; rw [map_zero, map_zero]⟩
  add_mem' := by
    rintro x y ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩
    exact ⟨v + w, by rw [map_add, hv, hw]; rfl,
      by rw [map_add, hv', hw']; exact (map_add (j i) _ _).symm⟩
  smul_mem' := by
    rintro c x ⟨v, hv, hv'⟩
    exact ⟨c • v, by rw [map_smul, hv]; rfl,
      by rw [map_smul, hv']; exact (map_smul (j i) _ _).symm⟩

def partType :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (a : Form 𝕜 V V), H →ₗ.[𝕜] H

def part {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (a : Form 𝕜 V V) : H →ₗ.[𝕜] H :=
  (partGraph i a).toLinearPMap

def shiftedFormType :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (a : Form 𝕜 V V) (ω : ℝ), Form 𝕜 V V

def shiftedForm {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (a : Form 𝕜 V V) (ω : ℝ) : Form 𝕜 V V :=
  a + (ω : 𝕜) • J i

def SymmetricCoerciveType :=
  ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (a : Form ℝ V V), Prop

def SymmetricCoercive {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (a : Form ℝ V V) : Prop :=
  (∀ v w, a v w = a w v) ∧ ∃ α : ℝ, 0 < α ∧ ∀ v, α * ‖v‖ ^ 2 ≤ a v v

def mem_part_graphType : Prop :=
  ∀ {𝕜 : Type u} {V : Type v} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (a : Form 𝕜 V V) (x h : H),
    (x, h) ∈ (part i a).graph ↔ ∃ v, i.val v = x ∧ a v = j i h

end FourVolumes.EQ01.OperatorForm.Spec
