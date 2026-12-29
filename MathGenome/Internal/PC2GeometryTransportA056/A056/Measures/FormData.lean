import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FormData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorData

noncomputable section
open TopologicalSpace
namespace A056

namespace FormData
abbrev TestForm := @A056.TestForm
abbrev scalarTestForm := @A056.scalarTestForm
abbrev formD := @A056.formD
abbrev formPullback := @A056.formPullback
abbrev wedgeDifferential := @A056.wedgeDifferential
end FormData

variable {N k : ℕ} {U : Opens (E N)} {m : ℤ}

theorem testForm_outside (h : m < 0 ∨ (N : ℤ) < m) : Subsingleton (TestForm U m) := by
  letI := covector_outside h
  exact ⟨fun _ _ => TestFunction.ext fun _ => Subsingleton.elim _ _⟩

theorem formD_endpoint (h : m < 0 ∨ (N : ℤ) ≤ m) : formD U m = 0 := by
  rcases h with h | h
  · letI := testForm_outside (U := U) (Or.inl h)
    exact ContinuousLinearMap.ext fun α => by
      rw [Subsingleton.elim α 0, map_zero, map_zero]
  · letI := testForm_outside (U := U) (m := m+1) (Or.inr (by omega))
    exact ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _

theorem formD_apply (α : TestForm U k) (x : E N) :
    formD U k α x = extDeriv (n := k) α x := by
  change ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ (E N) ℝ
    (TestFunction.fderivCLM ℝ ⊤ ⊤ α x) = _
  rw [TestFunction.fderivCLM_apply_of_le α le_top]
  rfl

end A056
