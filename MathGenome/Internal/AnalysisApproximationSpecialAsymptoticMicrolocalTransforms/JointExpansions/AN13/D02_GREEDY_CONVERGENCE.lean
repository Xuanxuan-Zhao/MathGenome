import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Greedy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open Filter Topology

namespace JointExpansions.AN13
universe u v

theorem greedy_convergence (𝕂 : Type u) [RCLike 𝕂] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕂 X] [CompleteSpace X] (F : Set X) (γ : ℝ)
    (hne : F.Nonempty) (hc : IsCompact F) (hg : 0 < γ) (hg1 : γ ≤ 1) :
    kolmogorovWidth 𝕂 F 0 = (⨆ f : F, ‖(f : X)‖) ∧
    (∃ (V : ℕ → Submodule 𝕂 X) (f : ℕ → X), IsWeakGreedy F γ V f) ∧
    Antitone (kolmogorovWidth 𝕂 F) ∧
    Tendsto (kolmogorovWidth 𝕂 F) atTop (𝓝 0) ∧
    ∀ (V : ℕ → Submodule 𝕂 X) (f : ℕ → X), IsWeakGreedy F γ V f →
      (∀ j, FiniteDimensional 𝕂 (V j) ∧ Module.finrank 𝕂 (V j) ≤ j) ∧
      (∀ i j, i ≤ j → subspaceError F (V i) = 0 →
        V j = V i ∧ subspaceError F (V j) = 0) ∧
      (∀ j, kolmogorovWidth 𝕂 F j ≤ subspaceError F (V j)) ∧
      Antitone (fun j => subspaceError F (V j)) ∧
      Tendsto (fun j => subspaceError F (V j)) atTop (𝓝 0) := by

  classical
  let : Nonempty F := hne.to_subtype
  have maximum (W : Submodule 𝕂 X) :
      ∃ x ∈ F, subspaceError F W = Metric.infDist x W ∧
        ∀ y ∈ F, Metric.infDist y W ≤ Metric.infDist x W := by
    obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn hne
      (Metric.continuous_infDist_pt (W : Set X)).continuousOn
    refine ⟨x, hx, ?_, fun _ hy => hm hy⟩
    unfold subspaceError Specs.JointExpansions.AN13.subspaceError
    exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun y => hm y.property)
      (fun _ hw => ⟨⟨x, hx⟩, hw⟩)
  choose p hp he hm using maximum
  have nn (W : Submodule 𝕂 X) : 0 ≤ subspaceError F W := by
    rw [he]
    exact Metric.infDist_nonneg
  have existsRun : ∃ (V : ℕ → Submodule 𝕂 X) (f : ℕ → X), IsWeakGreedy F γ V f := by
    let step (W : Submodule 𝕂 X) :=
      if 0 < subspaceError F W then W ⊔ Submodule.span 𝕂 {p W} else W
    let V : ℕ → Submodule 𝕂 X := Nat.rec ⊥ (fun _ W => step W)
    refine ⟨V, fun j => p (V j), hne, hc, hg, hg1, rfl, fun j => ⟨?_, ?_⟩⟩
    · intro hj
      refine ⟨hp _, (mul_le_of_le_one_left (nn _) hg1).trans (he _).le, ?_⟩
      change step (V j) = _
      exact ite_eq_left hj
    · intro hj
      change step (V j) = _
      exact ite_eq_right (not_lt.mpr (le_of_eq hj))
  have upper (n : ℕ) (W : Submodule 𝕂 X) (hd : FiniteDimensional 𝕂 W)
      (hr : Module.finrank 𝕂 W ≤ n) : kolmogorovWidth 𝕂 F n ≤ subspaceError F W := by
    unfold kolmogorovWidth Specs.JointExpansions.AN13.kolmogorovWidth
    refine ciInf_le (f := fun U : {U : Submodule 𝕂 X //
      FiniteDimensional 𝕂 U ∧ Module.finrank 𝕂 U ≤ n} => subspaceError F U.val)
      ?_ ⟨W, hd, hr⟩
    exact ⟨0, by rintro _ ⟨U, rfl⟩; exact nn U.val⟩
  have lower (n : ℕ) (r : ℝ) (h : ∀ W : Submodule 𝕂 X, FiniteDimensional 𝕂 W →
      Module.finrank 𝕂 W ≤ n → r ≤ subspaceError F W) : r ≤ kolmogorovWidth 𝕂 F n := by
    let : Nonempty {W : Submodule 𝕂 X // FiniteDimensional 𝕂 W ∧ Module.finrank 𝕂 W ≤ n} :=
      ⟨⟨⊥, inferInstance, by simp⟩⟩
    unfold kolmogorovWidth Specs.JointExpansions.AN13.kolmogorovWidth
    exact le_ciInf fun W => h W.val W.property.1 W.property.2
  refine ⟨kolmogorovWidth_zero 𝕂 F, existsRun, ?_, ?_⟩
  · exact fun i j hij => lower i _ fun W hd hr => upper j W hd (hr.trans hij)
  suffices runs : ∀ (V : ℕ → Submodule 𝕂 X) (f : ℕ → X), IsWeakGreedy F γ V f →
      (∀ j, FiniteDimensional 𝕂 (V j) ∧ Module.finrank 𝕂 (V j) ≤ j) ∧
      (∀ i j, i ≤ j → subspaceError F (V i) = 0 →
        V j = V i ∧ subspaceError F (V j) = 0) ∧
      (∀ j, kolmogorovWidth 𝕂 F j ≤ subspaceError F (V j)) ∧
      Antitone (fun j => subspaceError F (V j)) ∧
      Tendsto (fun j => subspaceError F (V j)) atTop (𝓝 0) by
    obtain ⟨V, f, hv⟩ := existsRun
    obtain ⟨_, _, hle, _, ht⟩ := runs V f hv
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => lower n 0 fun W _ _ => nn W) hle, runs⟩
  intro V f hv
  obtain ⟨_, _, _, _, h0, hs⟩ := hv
  have nest : Monotone V := by
    apply monotone_nat_of_le_succ
    intro i
    rcases (nn (V i)).eq_or_lt with h | h
    · exact ((hs i).2 h.symm).symm.le
    · rw [((hs i).1 h).2.2]
      exact le_sup_left
  have dim (j : ℕ) : FiniteDimensional 𝕂 (V j) ∧ Module.finrank 𝕂 (V j) ≤ j := by
    induction j with
    | zero => rw [h0]; exact ⟨inferInstance, by simp⟩
    | succ i ih =>
      obtain ⟨hd, hr⟩ := ih
      rcases (nn (V i)).eq_or_lt with h | h
      · rw [(hs i).2 h.symm]
        exact ⟨hd, Nat.le_succ_of_le hr⟩
      · rw [((hs i).1 h).2.2]
        refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
          (Nat.add_le_add hr ?_)⟩
        simpa using (finrank_span_le_card (R := 𝕂) ({f i} : Set X))
  have anti : Antitone (fun j => subspaceError F (V j)) := by
    intro i j hij
    dsimp
    rw [he (V j), he (V i)]
    exact (Metric.infDist_le_infDist_of_subset (show (V i : Set X) ⊆ V j from nest hij)
      ⟨0, (V i).zero_mem⟩).trans (hm _ _ (hp _))
  refine ⟨dim, ?_, fun j => upper j _ (dim j).1 (dim j).2, anti, ?_⟩
  · intro i j hij hi
    induction j, hij using Nat.le_induction with
    | base => exact ⟨rfl, hi⟩
    | succ j _ ih =>
      rw [(hs j).2 ih.2]
      exact ih
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have small : ∃ n, subspaceError F (V n) < ε := by
    by_contra! bound
    have pos (i : ℕ) := hε.trans_le (bound i)
    obtain ⟨a, _, φ, hφ, ht⟩ := hc.tendsto_subseq (x := f) fun i => ((hs i).1 (pos i)).1
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (γ * ε) (mul_pos hg hε)
    have sep (i j : ℕ) (hij : i < j) : γ * ε ≤ dist (f j) (f i) := by
      have mem : f i ∈ V (i+1) := by
        rw [((hs i).1 (pos i)).2.2]
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      exact (mul_le_mul_of_nonneg_left (bound j) hg.le).trans
        (((hs j).1 (pos j)).2.1.trans (Metric.infDist_le_dist_of_mem (nest hij mem)))
    exact (sep _ _ (hφ (Nat.lt_succ_self N))).not_gt
      (hN (N+1) (Nat.le_succ N) N le_rfl)
  obtain ⟨N, hN⟩ := small
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nn _)]
  exact (anti hn).trans_lt hN

end JointExpansions.AN13
