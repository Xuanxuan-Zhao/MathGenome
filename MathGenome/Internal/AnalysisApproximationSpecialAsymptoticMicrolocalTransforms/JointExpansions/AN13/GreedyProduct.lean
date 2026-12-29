import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.GreedyProduct
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Greedy
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D02_DETERMINANT
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Module Filter Topology
namespace JointExpansions.AN13

variable {𝕜 : Type*} [RCLike 𝕜] {K m : ℕ}

private lemma enlarge (W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin K)))
    (h : finrank 𝕜 W ≤ m) (hk : m < K) :
    ∃ U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin K)), W ≤ U ∧ finrank 𝕜 U = m := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨W, le_rfl, rfl⟩
  | succ n _ ih =>
    obtain ⟨U, hu, hn⟩ := ih (by omega)
    have hd : finrank 𝕜 U < finrank 𝕜 (EuclideanSpace 𝕜 (Fin K)) := by
      rw [finrank_euclideanSpace, Fintype.card_fin, hn]
      omega
    obtain ⟨x, hx⟩ := U.exists_of_finrank_lt hd
    have hx' : x ∉ U := by simpa using hx 1 one_ne_zero
    exact ⟨_, hu.trans le_sup_left, (Submodule.finrank_sup_span_singleton hx').trans
      (congrArg Nat.succ hn)⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma approxRows {F : Set X} (hc : IsCompact F)
    (L : X →L[𝕜] EuclideanSpace 𝕜 (Fin K)) {A t : ℝ} (ha : ‖L‖ ≤ A)
    (hk : m < K) (ht : kolmogorovWidth 𝕜 F m < t) :
    ∃ U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin K)), finrank 𝕜 U = m ∧
      ∀ x ∈ F, ‖L x - U.starProjection (L x)‖ ≤ A * t := by
  have : Nonempty {Y : Submodule 𝕜 X // FiniteDimensional 𝕜 Y ∧ finrank 𝕜 Y ≤ m} :=
    ⟨⟨⊥, inferInstance, by simp⟩⟩
  unfold kolmogorovWidth Specs.JointExpansions.AN13.kolmogorovWidth at ht
  obtain ⟨⟨Y, hY, hd⟩, hy⟩ := exists_lt_of_ciInf_lt ht
  obtain ⟨U, hu, he⟩ := enlarge (Y.map L.toLinearMap)
    ((Submodule.finrank_map_le _ _).trans hd) hk
  refine ⟨U, he, fun x hx => ?_⟩
  have hb : BddAbove (Set.range fun z : F => Metric.infDist (z : X) (Y : Set X)) := by
    obtain ⟨b, hb⟩ := hc.bddAbove_image continuous_norm.continuousOn
    refine ⟨b, ?_⟩
    rintro _ ⟨z, rfl⟩
    refine (Metric.infDist_le_dist_of_mem (Y.zero_mem)).trans ?_
    rw [dist_zero_right]
    exact hb ⟨z, z.property, rfl⟩
  have hl : Metric.infDist x (Y : Set X) < t :=
    lt_of_le_of_lt (le_ciSup hb (⟨x, hx⟩ : F)) hy
  obtain ⟨y, hym, hxy⟩ := (Metric.infDist_lt_iff ⟨0, Y.zero_mem⟩).mp hl
  rw [← dist_eq_norm, U.dist_starProjection_eq_infDist]
  refine (Metric.infDist_le_dist_of_mem (show L y ∈ U from hu ⟨y, hym, rfl⟩)).trans ?_
  rw [dist_eq_norm, ← map_sub]
  rw [dist_eq_norm] at hxy
  exact (L.le_opNorm _).trans (mul_le_mul ha hxy.le (norm_nonneg _) ((norm_nonneg _).trans ha))

private lemma sumSquares (z : Fin K → ℝ) (B : ℝ) (h : ∀ i, 0 ≤ z i)
    (hb : ∀ i, z i ≤ B) : (∑ i, z i ^ 2) ≤ (K : ℝ) * B ^ 2 := by
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (h i) (hb i) 2)

theorem greedyProduct : Specs.JointExpansions.AN13.greedyProduct := by
  intro 𝕜 _ X _ _ _ F γ V f hw N K m hm hk hp L A R ha hr G hg htri hd
  obtain ⟨_, hc, hγ, _, _, steps⟩ := hw
  rw [le_inv_mul_iff₀ (pow_pos hγ _)]
  have diag := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => sq_nonneg (γ * Specs.JointExpansions.AN13.subspaceError F (V (N + (i : Fin K).val))))
    (fun i _ => pow_le_pow_left₀ (mul_nonneg hγ.le (hp i).le) (hd i) 2)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul] at diag
  refine diag.trans ?_
  let B := fun t : ℝ => ((K : ℝ) * R ^ 2 / m) ^ m *
    ((K : ℝ) * A ^ 2 * t ^ 2 / ((K - m : ℕ) : ℝ)) ^ (K - m)
  have cb : Continuous B := by unfold B; fun_prop
  apply ge_of_tendsto (cb.continuousWithinAt (s := Set.Ioi (Specs.JointExpansions.AN13.kolmogorovWidth 𝕜 F m)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨U, hu, hres⟩ := approxRows hc L ha hk (show kolmogorovWidth 𝕜 F m < t from ht)
  have det := determinantBound G htri U hu hm hk
  dsimp only at det
  simp_rw [hg] at det
  refine det.trans ?_
  have h1 := sumSquares (fun i : Fin K => ‖U.starProjection (L (f (N + i.val)))‖)
    R (fun _ => norm_nonneg _) (fun i => (U.norm_starProjection_apply_le _).trans (hr i))
  have h2 := sumSquares (fun i : Fin K =>
    ‖L (f (N + i.val)) - U.starProjection (L (f (N + i.val)))‖)
    (A * t) (fun _ => norm_nonneg _) (fun i => hres _ (((steps _).1 (hp i)).1))
  rw [mul_pow, ← mul_assoc] at h2
  unfold B
  exact mul_le_mul
    (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)) (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg m)) _)
    (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)) (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg (K-m))) _)
    (pow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)) _) (by positivity)

end JointExpansions.AN13
