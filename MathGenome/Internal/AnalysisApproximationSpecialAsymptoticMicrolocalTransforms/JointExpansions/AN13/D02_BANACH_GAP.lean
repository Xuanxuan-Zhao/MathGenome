import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GapLower
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GapUpper
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D02_GREEDY_CONVERGENCE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D02_BANACH_GAP

namespace JointExpansions.AN13
universe u

private theorem coordinate_steps (𝕂 : Type u) [RCLike 𝕂] (n : ℕ)
    (γ : ℝ) (V : ℕ → Submodule 𝕂 (Fin n → 𝕂)) (f : ℕ → Fin n → 𝕂)
    (h : IsWeakGreedy (Set.range (fun i : Fin n => Pi.single i (1 : 𝕂))) γ V f) :
    let F := Set.range (fun i : Fin n => Pi.single i (1 : 𝕂))
    ∀ j < n, subspaceError F (V j) = 1 ∧ f j ∈ F ∧ f j ∉ V j := by
  intro F
  obtain ⟨hne, _, hg, _, h0, step⟩ := h
  have : Nonempty F := hne.to_subtype
  have support (j : ℕ) : ∃ S : Finset (Fin n), S.card ≤ j ∧
      ∀ y ∈ V j, ∀ i ∉ S, y i = 0 := by
    induction j with
    | zero =>
      refine ⟨∅, le_rfl, ?_⟩
      simp [h0]
    | succ j ih =>
      obtain ⟨S, hc, hs⟩ := ih
      have hn : 0 ≤ subspaceError F (V j) :=
        Real.iSup_nonneg fun _ => Metric.infDist_nonneg
      rcases hn.eq_or_lt with hz | hp
      · rw [(step j).2 hz.symm]
        exact ⟨S, hc.trans (Nat.le_succ j), hs⟩
      obtain ⟨⟨a, ha⟩, _, hv⟩ := (step j).1 hp
      refine ⟨insert a S, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc), ?_⟩
      rw [hv, ← ha]
      intro y hy i hi
      obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      simp only [Finset.mem_insert, not_or] at hi
      simp [hs x hx i hi.2, Pi.single_eq_of_ne hi.1]
  intro j hj
  obtain ⟨S, hc, hs⟩ := support j
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset (Fin n)).card by simpa using hc.trans_lt hj)
  have he : subspaceError F (V j) = 1 := by
    unfold subspaceError Specs.JointExpansions.AN13.subspaceError
    apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    · rintro ⟨_, a, rfl⟩
      refine (Metric.infDist_le_dist_of_mem (V j).zero_mem).trans ?_
      rw [dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro b
      by_cases hab : b = a
      · simp [hab]
      · simp [Pi.single_eq_of_ne hab]
    · intro r hr
      refine ⟨⟨Pi.single i 1, i, rfl⟩, hr.trans_le ?_⟩
      apply (Metric.le_infDist ⟨0, (V j).zero_mem⟩).mpr
      intro y hy
      rw [dist_eq_norm]
      exact le_trans (by simp [hs y hy i hi]) (norm_le_pi_norm (Pi.single i (1 : 𝕂) - y) i)
  have hp : 0 < subspaceError F (V j) := he.symm ▸ zero_lt_one
  obtain ⟨hf, hd, _⟩ := (step j).1 hp
  refine ⟨he, hf, fun hm => ?_⟩
  exact (mul_pos hg hp).not_ge (hd.trans (Metric.infDist_zero_of_mem hm).le)

theorem banach_gap :
  ∀ (𝕂 : Type u) [RCLike 𝕂] (k : ℕ),
    let m : ℕ := 2 ^ k
    let F := Set.range (fun i : Fin (2*m) => Pi.single i (1 : 𝕂))
    (1 / (8 * Real.sqrt m) ≤ kolmogorovWidth 𝕂 F m ∧
      kolmogorovWidth 𝕂 F m ≤ 1 / Real.sqrt m) ∧
    ∀ (γ : ℝ) (V : ℕ → Submodule 𝕂 (Fin (2*m) → 𝕂)) (f : ℕ → Fin (2*m) → 𝕂),
      IsWeakGreedy F γ V f →
      subspaceError F (V m) = 1 ∧
      ∀ j < 2*m, subspaceError F (V j) = 1 ∧ f j ∈ F ∧ f j ∉ V j := by
  intro 𝕂 _ k m F
  refine ⟨⟨coordinateWidth_lower 𝕂 k, coordinate_width_upper 𝕂 m k rfl⟩, ?_⟩
  intro γ V f h
  have hs := coordinate_steps 𝕂 (2*m) γ V f h
  have hm : 0 < m := by unfold m; positivity
  exact ⟨(hs m (by omega)).1, hs⟩

theorem banach_gap_unbounded :
  ∀ (𝕂 : Type u) [RCLike 𝕂] (γ : ℝ), 0 < γ → γ ≤ 1 → ∀ (C : ℝ) (N : ℕ),
    ∃ k ≥ N, let m : ℕ := 2 ^ k
             let F := Set.range (fun i : Fin (2*m) => Pi.single i (1 : 𝕂))
             ∃ (V : ℕ → Submodule 𝕂 (Fin (2*m) → 𝕂)) (f : ℕ → Fin (2*m) → 𝕂),
               IsWeakGreedy F γ V f ∧ C * kolmogorovWidth 𝕂 F m < subspaceError F (V m) := by
  intro 𝕂 _ γ hg hg1 C N
  obtain ⟨a, ha⟩ := exists_nat_gt (C ^ 2)
  let k := a + N
  refine ⟨k, Nat.le_add_left _ _, ?_⟩
  intro m F
  have hm : 0 < m := by unfold m; positivity
  have hc : |C| < Real.sqrt m := by
    apply Real.lt_sqrt_of_sq_lt
    rw [sq_abs]
    exact ha.trans (by exact_mod_cast (Nat.le_add_right a N).trans_lt (Nat.lt_two_pow_self (n := k)))
  have hn : F.Nonempty := ⟨_, (⟨0, by omega⟩ : Fin (2*m)), rfl⟩
  obtain ⟨V, f, h⟩ := (greedy_convergence 𝕂 F γ hn (Set.finite_range _).isCompact hg hg1).2.1
  refine ⟨V, f, h, ?_⟩
  obtain ⟨⟨hl, hu⟩, hs⟩ := banach_gap 𝕂 k
  change 1 / (8 * Real.sqrt m) ≤ kolmogorovWidth 𝕂 F m at hl
  have hd : 0 ≤ kolmogorovWidth 𝕂 F m := le_trans (by positivity) hl
  calc
    _ ≤ |C| * (1 / Real.sqrt m) := mul_le_mul (le_abs_self _) hu hd (abs_nonneg _)
    _ < 1 := by
      rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity), one_mul]
      exact hc
    _ = _ := (hs γ V f h).1.symm

end JointExpansions.AN13
