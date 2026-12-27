import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.RealCouple

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace JointAnalysis.AN11.RealCouple

abbrev methodMeasure := parameterMeasure
abbrev methodSum := @sumSpace
abbrev methodK := @K
abbrev methodProfile := @profile
abbrev methodSize := @size
abbrev methodSpace := @space
abbrev methodNorm := @interpolationNorm

variable {𝕜 V X₀ X₁ : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  (C : RealCouple 𝕜 V X₀ X₁)

theorem mem_sumSpace_iff (f : V) :
    f ∈ C.sumSpace ↔ ∃ x y, C.left x + C.right y = f := by
  rw [sumSpace, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, h⟩
    exact ⟨x, y, h⟩
  · rintro ⟨x, y, h⟩
    exact ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, h⟩

theorem K_le_cost (t : ℝ) (x : X₀) (y : X₁) :
    C.K t (C.left x + C.right y) ≤ ‖x‖ₑ + ENNReal.ofReal t * ‖y‖ₑ :=
  sInf_le ⟨x, y, rfl, rfl⟩

theorem K_lt_top_iff (t : ℝ) (f : V) : C.K t f < ∞ ↔ f ∈ C.sumSpace := by
  rw [mem_sumSpace_iff]
  constructor
  · intro h
    by_contra hn
    apply h.not_ge
    apply le_sInf
    rintro _ ⟨x, y, hxy, _⟩
    exact (hn ⟨x, y, hxy⟩).elim
  · rintro ⟨x, y, rfl⟩
    exact lt_of_le_of_lt (C.K_le_cost t x y)
      (ENNReal.add_lt_top.mpr ⟨enorm_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top⟩)


theorem monotone_K (f : V) : Monotone (fun t => C.K t f) := by
  intro s t h
  apply le_sInf
  rintro _ ⟨x, y, rfl, rfl⟩
  exact (C.K_le_cost s x y).trans
    (add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _))

/-- Continuous linear injections into any common Hausdorff topological vector
space supply the compatibility condition used by the K method. -/
def ofEmbeddings [TopologicalSpace V] [T2Space V] [ContinuousAdd V]
    (i : X₀ →L[𝕜] V) (j : X₁ →L[𝕜] V)
    (hi : Function.Injective i) (hj : Function.Injective j) : RealCouple 𝕜 V X₀ X₁ where
  left := i.toLinearMap
  right := j.toLinearMap
  left_injective := hi
  right_injective := hj
  closed_kernel := isClosed_eq
    ((i.continuous.comp continuous_fst).add (j.continuous.comp continuous_snd)) continuous_const

end JointAnalysis.AN11.RealCouple
