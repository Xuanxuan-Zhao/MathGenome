import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_12
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.TrotterKatoApproximation

open Filter Topology Set ExpandedFA.Semigroups TrotterKatoSpec

namespace FourVolumeAnalysis.AN09

private theorem orbit_sup_iff {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (S : ℕ → C0Semigroup 𝕜 X)
    (T : C0Semigroup 𝕜 X) (x : X) (b : ℝ) (hb : 0 ≤ b) :
    TendstoUniformlyOn (fun n (t : ℝ) => (S n).operators t.toNNReal x)
      (fun t : ℝ => T.operators t.toNNReal x) atTop (Icc 0 b) ↔
    Tendsto (fun n => sSup ((fun t : ℝ =>
      ‖(S n).operators t.toNNReal x - T.operators t.toNNReal x‖) '' Icc 0 b))
      atTop (𝓝 0) := by
  let d := fun n (t : ℝ) => ‖(S n).operators t.toNNReal x - T.operators t.toNNReal x‖
  have hc (U : C0Semigroup 𝕜 X) : Continuous (fun t : ℝ => U.operators t.toNNReal x) :=
    (SemigroupGrowthAndGenerator.strong_continuity U x).comp continuous_real_toNNReal
  have hd (n) : ContinuousOn (d n) (Icc 0 b) :=
    ((hc (S n)).sub (hc T)).norm.continuousOn
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb⟩
  have hn (n) : 0 ≤ sSup (d n '' Icc 0 b) :=
    (norm_nonneg _).trans (le_csSup (isCompact_Icc.bddAbove_image (hd n))
      (mem_image_of_mem (d n) h0))
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendsto_nhds]
  refine forall_congr' fun ε => forall_congr' fun _ => eventually_congr ?_
  filter_upwards [] with n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn n),
    isCompact_Icc.sSup_lt_iff_of_continuous ⟨0, h0⟩ (hd n)]
  simp only [d, dist_eq_norm, norm_sub_rev]

theorem trotterKato : ApproximationSpec.trotterKatoFull := by
  intro 𝕜 X _ _ _ _ S T M ω hT hS
  have grow (U : C0Semigroup 𝕜 X)
      (h : ∀ t, ‖U.operators t‖ ≤ M * Real.exp (ω * (t : ℝ))) :
      C0SemigroupSpec.exponentialBoundValue U (max 1 M) ω :=
    ⟨le_max_left _ _, fun t => (h t).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩
  have ht := grow T hT
  have hs : C0SemigroupSpec.commonExponentialBoundValue S (max 1 M) ω :=
    ⟨ht.1, fun n => (grow (S n) (hS n)).2⟩
  obtain ⟨hone, hall⟩ := TrotterKatoApproximation.one_every_resolvent S T _ ω ht hs
  refine ⟨?_, hone.trans hall, hall.symm.trans ?_⟩
  · intro r hr
    have inv (U : C0Semigroup 𝕜 X)
        (h : C0SemigroupSpec.exponentialBoundValue U (max 1 M) ω) :=
      (LaplaceResolvent.canonical_resolvent U _ ω (algebraMap ℝ 𝕜 r) h
        (by simpa using hr)).1
    exact ⟨inv T ht, fun n => inv (S n) (grow (S n) (hS n))⟩
  · exact forall_congr' fun x => forall_congr' fun b =>
      forall_congr' fun hb => orbit_sup_iff S T x b hb

end FourVolumeAnalysis.AN09
