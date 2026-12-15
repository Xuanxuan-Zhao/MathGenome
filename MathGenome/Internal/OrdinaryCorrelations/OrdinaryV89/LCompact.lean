import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LCompact
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticCoefficients
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Topology.MetricSpace.Thickening

namespace OrdinaryV89.LCompact

open Set Complex

private theorem width_of_continuous {f : ℂ → ℂ} (hf : Continuous f)
    (hn : ∀ s : ℂ, 1 ≤ s.re → |s.im| ≤ 2 → f s ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, 1 - δ < s.re → |s.im| ≤ 2 → f s ≠ 0 := by
  let point (t : ℝ) : ℂ := 1 + (t : ℂ) * I
  have hpoint : Continuous point := by
    dsimp [point]
    fun_prop
  have hcompact := (isCompact_Icc (α := ℝ) (a := -2) (b := 2)).image hpoint
  have hopen : IsOpen {s : ℂ | f s ≠ 0} := isClosed_singleton.isOpen_compl.preimage hf
  have hsub : point '' Icc (-2 : ℝ) 2 ⊆ {s : ℂ | f s ≠ 0} := by
    rintro _ ⟨t, ht, rfl⟩
    exact hn _ (by simp [point]) (by simpa [point, abs_le] using ht)
  obtain ⟨δ, hδ, hthicken⟩ := hcompact.exists_thickening_subset_open hopen hsub
  refine ⟨δ, hδ, fun s hs him ↦ ?_⟩
  by_cases hre : 1 ≤ s.re
  · exact hn s hre him
  apply hthicken
  refine Metric.mem_thickening_iff.mpr ⟨point s.im, ⟨s.im, abs_le.mp him, rfl⟩, ?_⟩
  have hdiff : s - point s.im = (s.re : ℂ) - 1 := by
    dsimp [point]
    nth_rw 1 [← Complex.re_add_im s]
    ring
  rw [dist_eq_norm, hdiff, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonpos (sub_nonpos.mpr (le_of_not_ge hre))]
  linarith

private theorem principal_width :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, 1 - δ < s.re → |s.im| ≤ 2 → s ≠ 1 →
      DirichletCharacter.LFunctionTrivChar 1 s ≠ 0 := by
  open DirichletCharacter in
  have hnonzero : ∀ s : ℂ, 1 ≤ s.re → |s.im| ≤ 2 → LFunctionTrivChar₁ 1 s ≠ 0 := by
    intro s hs _
    by_cases h : s = 1
    · subst s
      exact LFunctionTrivChar₁_apply_one_ne_zero 1
    · rw [LFunctionTrivChar₁, Function.update_of_ne h]
      exact mul_ne_zero (sub_ne_zero.mpr h) (LFunction_ne_zero_of_one_le_re 1 (.inr h) hs)
  obtain ⟨δ, hδ, hstrip⟩ := width_of_continuous
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous hnonzero
  refine ⟨δ, hδ, fun s hs him hp ↦ ?_⟩
  have hn := hstrip s hs him
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hp, mul_ne_zero_iff] at hn
  exact hn.2

private theorem epsilonThree_width :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, 1 - δ < s.re → |s.im| ≤ 2 →
      epsilonThree.LFunction s ≠ 0 := by
  have hne : epsilonThree ≠ 1 := by
    intro heq
    have hcond := DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
    have hprim : epsilonThree.conductor = 3 := epsilonThree_primitive
    omega
  exact width_of_continuous (DirichletCharacter.differentiable_LFunction hne).continuous
    (fun s hs _ ↦ epsilonThree.LFunction_ne_zero_of_one_le_re (.inl hne) hs)

theorem exceptionalZeroFreeStrip : LCompactSpec.exceptionalZeroFreeStrip := by
  obtain ⟨d₁, hd₁, h₁⟩ := principal_width
  obtain ⟨d₃, hd₃, h₃⟩ := epsilonThree_width
  refine ⟨min d₁ d₃, lt_min hd₁ hd₃, ?_⟩
  intro q _ ψ s hpair hs hp
  obtain ⟨hψ, him⟩ := hpair
  rw [sexticExceptionalCharacters, Set.mem_insert_iff, Set.mem_singleton_iff] at hψ
  rcases hψ with hψ | hψ
  · cases hψ
    exact h₁ s (lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) 1) hs) him
      (hp.resolve_left (not_not_intro rfl))
  · cases hψ
    exact h₃ s (lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) 1) hs) him

end OrdinaryV89.LCompact
