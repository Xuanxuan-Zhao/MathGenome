import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_DISTANCE_DUAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D02_GREEDY_CONVERGENCE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.GreedyBanach

namespace JointExpansions.AN13

theorem greedyBanachBlock : Specs.JointExpansions.AN13.greedyBanachBlock := by
  intro 𝕂 X _ _ _ _ F γ V f hrun N K hpos
  obtain ⟨hne, hc, hg, hg1, _, hs⟩ := id hrun
  have anti := ((greedy_convergence 𝕂 F γ hne hc hg hg1).2.2.2.2 V f hrun).2.2.2.1
  have step (j : Fin K) := (hs (N + j.val)).1 (hpos j)
  have pos (j : Fin K) : 0 < Metric.infDist (f (N + j.val)) (V (N + j.val) : Set X) :=
    (mul_pos hg (hpos j)).trans_le (step j).2.1
  choose φ hnorm hzero heq using fun j : Fin K =>
    (distanceDual (V (N + j.val)) (f (N + j.val))).2.1 (pos j)
  let L : X →L[𝕂] EuclideanSpace 𝕂 (Fin K) :=
    (PiLp.continuousLinearEquiv 2 𝕂 (fun _ : Fin K => 𝕂)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi φ)
  have coord (x : X) (j : Fin K) : L x j = φ j x := rfl
  have bound (i j : Fin K) : ‖L (f (N + i.val)) j‖ ≤ subspaceError F (V (N + j.val)) := by
    rw [coord]
    apply le_trans ((distanceDual (V (N + j.val)) (f (N + i.val))).1.2
      (show ‖φ j (f (N + i.val))‖ ∈ _ from ⟨φ j, (hnorm j).le, hzero j, rfl⟩))
    obtain ⟨x, _, hm⟩ := hc.exists_isMaxOn hne
      (Metric.continuous_infDist_pt (V (N + j.val) : Set X)).continuousOn
    unfold subspaceError Specs.JointExpansions.AN13.subspaceError
    refine le_ciSup (f := fun y : F => Metric.infDist (y : X) (V (N + j.val) : Set X))
      ?_ ⟨_, (step i).1⟩
    exact ⟨Metric.infDist x (V (N + j.val) : Set X), by
      rintro _ ⟨y, rfl⟩
      exact hm y.property⟩
  refine ⟨L, φ, coord, fun j => ⟨hnorm j, hzero j, heq j⟩, ?_, ?_, ?_, bound, ?_⟩
  · apply L.opNorm_le_bound (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ ∑ _j : Fin K, ‖x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [coord]
        exact pow_le_pow_left₀ (norm_nonneg _) (by
          simpa only [hnorm, one_mul] using (φ j).le_opNorm x) _
      _ = _ := by simp
  · intro i j hij
    rw [coord]
    apply hzero
    have incl : ∀ n, N + i.val + 1 ≤ n → n ≤ N + j.val → f (N + i.val) ∈ V n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        intro _
        rw [(step i).2.2]
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      | succ n _ ih =>
        intro hn
        have hle := (Nat.le_succ n).trans hn
        rw [((hs n).1 ((hpos j).trans_le (anti hle))).2.2]
        exact Submodule.mem_sup_left (ih hle)
    exact incl _ (Nat.add_lt_add_left hij N) le_rfl
  · intro i
    rw [coord, heq, RCLike.norm_ofReal, abs_of_pos (pos i)]
    exact (step i).2.1
  · intro i
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (bound i j) _

end JointExpansions.AN13
