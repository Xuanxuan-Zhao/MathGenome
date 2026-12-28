import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

open Set Metric
open scoped NNReal

namespace FourVolumeAnalysis.AN17

private lemma negField {X : Type*} [NormedAddCommGroup X] {W : X → X}
    {K : ℝ≥0} {s : Set X} (h : LipschitzOnWith K W s) :
    LipschitzOnWith K (fun x => -W x) s := by
  rw [← one_mul K]
  exact LipschitzWith.id.neg.comp_lipschitzOnWith h

theorem localFlow :
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (W : X → X), LocallyLipschitz W → (∀ x, ‖W x‖ ≤ 1) →
    ∀ x₀ : X, ∃ r T : ℝ, 0 < r ∧ 0 < T ∧ ∃ F : X → ℝ → X,
      (∀ x ∈ closedBall x₀ r, F x 0 = x ∧
        ∀ t ∈ Ioo (-T) T, HasDerivAt (F x) (-W (F x t)) t) ∧
      ContinuousOn (Function.uncurry F) (closedBall x₀ r ×ˢ Ioo (-T) T) ∧
      ∃ C : ℝ≥0, ∀ t ∈ Ioo (-T) T, LipschitzOnWith C (F · t) (closedBall x₀ r) := by
  intro X _ _ _ W hW hb x₀
  obtain ⟨K, U, hU, hK⟩ := hW x₀
  obtain ⟨a, ha, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let T := a / 2
  have hT : 0 < T := half_pos ha
  let z : Icc (-T) T := ⟨0, neg_nonpos.mpr hT.le, hT.le⟩
  have hp : IsPicardLindelof (fun _ x => -W x) z x₀ ⟨a, ha.le⟩ ⟨T, hT.le⟩ 1 K := by
    apply IsPicardLindelof.of_time_independent
    · intro x _
      simpa using hb x
    · exact negField (hK.mono hsub)
    · change ((1 : ℝ≥0) : ℝ) * max (T - 0) (0 - -T) ≤ a - T
      simp only [NNReal.coe_one, one_mul, sub_zero, zero_sub, neg_neg, max_self]
      dsimp [T]
      linarith
  obtain ⟨F, hF, C, hC⟩ :=
    hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  refine ⟨T, T, hT, hT, F, ?_, ?_, C, fun t ht => hC t (Ioo_subset_Icc_self ht)⟩
  · intro x hx
    refine ⟨(hF x hx).1, fun t ht => ?_⟩
    exact ((hF x hx).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · have hc : ContinuousOn (Function.uncurry F) (closedBall x₀ T ×ˢ Icc (-T) T) := by
      apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ C _ hC
      exact fun x hx => HasDerivWithinAt.continuousOn (hF x hx).2
    exact hc.mono (prod_mono Subset.rfl Ioo_subset_Icc_self)

theorem flowUnique :
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : X → X), LocallyLipschitz W →
    ∀ {s : Set ℝ}, OrdConnected s → ∀ {f g : ℝ → X} {a : ℝ}, a ∈ s →
      (∀ t ∈ s, HasDerivAt f (-W (f t)) t) →
      (∀ t ∈ s, HasDerivAt g (-W (g t)) t) →
      f a = g a → EqOn f g s := by
  intro X _ _ W hW s hs f g a ha hf hg he b hb
  -- The two trajectories together have compact image on the segment.
  have sub : uIcc a b ⊆ s := hs.uIcc_subset ha hb
  have cf : ContinuousOn f (uIcc a b) := HasDerivAt.continuousOn fun t ht => hf t (sub ht)
  have cg : ContinuousOn g (uIcc a b) := HasDerivAt.continuousOn fun t ht => hg t (sub ht)
  have hc := (isCompact_uIcc.image_of_continuousOn cf).union
    (isCompact_uIcc.image_of_continuousOn cg)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hW.locallyLipschitzOn
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at sub cf cg hK
    exact ODE_solution_unique_of_mem_Icc_right
      (v := fun _ x => -W x) (s := fun _ => f '' Icc a b ∪ g '' Icc a b)
      (fun _ _ => negField hK) cf
      (fun t ht => (hf t (sub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => Or.inl (mem_image_of_mem f (Ico_subset_Icc_self ht))) cg
      (fun t ht => (hg t (sub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => Or.inr (mem_image_of_mem g (Ico_subset_Icc_self ht))) he (right_mem_Icc.mpr h)
  · rw [uIcc_of_ge h] at sub cf cg hK
    exact ODE_solution_unique_of_mem_Icc_left
      (v := fun _ x => -W x) (s := fun _ => f '' Icc b a ∪ g '' Icc b a)
      (fun _ _ => negField hK) cf
      (fun t ht => (hf t (sub (Ioc_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => Or.inl (mem_image_of_mem f (Ioc_subset_Icc_self ht))) cg
      (fun t ht => (hg t (sub (Ioc_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => Or.inr (mem_image_of_mem g (Ioc_subset_Icc_self ht))) he (left_mem_Icc.mpr h)

end FourVolumeAnalysis.AN17
