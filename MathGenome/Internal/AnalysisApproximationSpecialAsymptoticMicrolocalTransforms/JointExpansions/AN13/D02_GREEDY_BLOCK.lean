import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D02_GREEDY_BLOCK
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GreedyProduct
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GreedyHilbert
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GreedyBanach
import Mathlib.Analysis.MeanInequalities

namespace JointExpansions.AN13

private lemma blockRoot {σ : ℕ → ℝ} {γ d C : ℝ} {N K m : ℕ}
    (hm : 1 ≤ m) (hk : m < K) (hg : 0 < γ) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (ha : Antitone σ) (hs : ∀ i, 0 ≤ σ i)
    (hp : (∏ i : Fin K, σ (N + i.val) ^ 2) ≤
      (γ ^ (2 * K))⁻¹ * (((K : ℝ) * (C * σ N ^ 2) / m) ^ m *
        ((K : ℝ) * C * d ^ 2 / ((K - m : ℕ) : ℝ)) ^ (K - m))) :
    σ (N + K) ≤ Real.sqrt 2 * γ⁻¹ * σ N ^ ((m : ℝ) / K) *
      d ^ (1 - (m : ℝ) / K) * Real.sqrt C := by
  have hK : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hM : 0 < (m : ℝ) := by exact_mod_cast hm
  have hL : 0 < ((K - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  let δ := (m : ℝ) / K
  have e : 1 - δ = ((K - m : ℕ) : ℝ) / K := by
    unfold δ
    rw [Nat.cast_sub hk.le, sub_div, div_self hK.ne']
  have hm' : δ * K = m := div_mul_cancel₀ _ hK.ne'
  have hl' : (1 - δ) * K = ((K - m : ℕ) : ℝ) := by rw [e, div_mul_cancel₀ _ hK.ne']
  have ratio : ((K : ℝ) / m) ^ m * ((K : ℝ) / ((K - m : ℕ) : ℝ)) ^ (K - m) ≤ 2 ^ K := by
    have h := Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ δ by unfold δ; positivity) (show 0 ≤ 1 - δ by rw [e]; positivity)
      (show 0 ≤ (K : ℝ) / m by positivity)
      (show 0 ≤ (K : ℝ) / ((K - m : ℕ) : ℝ) by positivity) (by ring)
    rw [← mul_div_assoc, hm', div_self hM.ne', ← mul_div_assoc, hl', div_self hL.ne',
      one_add_one_eq_two] at h
    have b := pow_le_pow_left₀ (by positivity) h K
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), hm', Real.rpow_natCast,
      ← Real.rpow_mul_natCast (by positivity), hl', Real.rpow_natCast] at b
    exact b
  have lower : (σ (N + K) ^ 2) ^ K ≤ ∏ i : Fin K, σ (N + i.val) ^ 2 := by
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
      (fun (_ : Fin K) _ => sq_nonneg (σ (N + K)))
      (fun (i : Fin K) _ => pow_le_pow_left₀ (hs _) (ha (Nat.add_le_add_left i.isLt.le N)) 2))
  have hn := hs N
  apply le_of_pow_le_pow_left₀ (show 2 ≠ (0 : ℕ) by decide) (by positivity)
  apply le_of_pow_le_pow_left₀ (show K ≠ 0 by omega) (by positivity)
  refine (lower.trans hp).trans ?_
  rw [show (K : ℝ) * (C * σ N ^ 2) / m = (K / (m : ℝ)) * C * σ N ^ 2 by ring,
      show (K : ℝ) * C * d ^ 2 / ((K - m : ℕ) : ℝ) =
        (K / ((K - m : ℕ) : ℝ)) * C * d ^ 2 by ring]
  simp only [mul_pow, Real.sq_sqrt hc, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [pow_right_comm (σ N ^ δ) 2 K, pow_right_comm (d ^ (1 - δ)) 2 K,
    ← Real.rpow_mul_natCast hn, hm', Real.rpow_natCast,
    ← Real.rpow_mul_natCast hd, hl', Real.rpow_natCast,
    pow_mul γ, inv_pow, inv_pow, pow_right_comm (σ N) 2 m, pow_right_comm d 2 (K - m)]
  have ce : C ^ m * C ^ (K - m) = C ^ K := by rw [← pow_add, Nat.add_sub_of_le hk.le]
  convert mul_le_mul_of_nonneg_right ratio
    (show 0 ≤ ((γ ^ 2) ^ K)⁻¹ * (C ^ m * C ^ (K - m)) * (σ N ^ m) ^ 2 *
      (d ^ (K - m)) ^ 2 by positivity) using 1
  · ring
  · rw [ce]; ring

private lemma blockProduct {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] {F : Set X} {γ : ℝ}
    {V : ℕ → Submodule 𝕜 X} {f : ℕ → X} (run : IsWeakGreedy F γ V f)
    {N K m : ℕ} (hm : 1 ≤ m) (hk : m < K) (A R : ℝ)
    (hs : ∀ j, 0 ≤ subspaceError F (V j))
    (maps : (∀ i : Fin K, 0 < subspaceError F (V (N + i.val))) →
      ∃ L : X →L[𝕜] EuclideanSpace 𝕜 (Fin K), ‖L‖ ≤ A ∧
      (∀ i : Fin K, ‖L (f (N + i.val))‖ ≤ R) ∧
      (∀ i j : Fin K, i < j → L (f (N + i.val)) j = 0) ∧
      (∀ i : Fin K, γ * subspaceError F (V (N + i.val)) ≤ ‖L (f (N + i.val)) i‖)) :
    (∏ i : Fin K, subspaceError F (V (N + i.val)) ^ 2) ≤
      (γ ^ (2 * K))⁻¹ * (((K : ℝ) * R ^ 2 / m) ^ m *
        ((K : ℝ) * A ^ 2 * kolmogorovWidth 𝕜 F m ^ 2 / ((K - m : ℕ) : ℝ)) ^ (K - m)) := by
  by_cases pos : ∀ i : Fin K, 0 < subspaceError F (V (N + i.val))
  · obtain ⟨L, ha, hr, ht, hd⟩ := maps pos
    exact greedyProduct run hm hk pos L A R ha hr
      (Matrix.of fun i j => L (f (N + i.val)) j) (fun _ => rfl)
      (.inr (fun i j h => ht i j h)) hd
  push Not at pos
  obtain ⟨i, hi⟩ := pos
  have hg := run.2.2.1
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [le_antisymm hi (hs _)]; simp)]
  positivity

theorem greedyBlockHilbert : Specs.JointExpansions.AN13.greedyBlockHilbert := by
  intro 𝕜 _ X _ _ _ F γ V f run N K m hm hk σ d δ
  have hg := run.2.2.1
  have conv := greedy_convergence 𝕜 F γ run.1 run.2.1 hg run.2.2.2.1
  have h := (conv.2.2.2.2 V f run).2.2.2
  have hs : ∀ j, 0 ≤ σ j := h.1.le_of_tendsto h.2
  have hd : 0 ≤ d := conv.2.2.1.le_of_tendsto conv.2.2.2.1 m
  have hp := blockProduct (N := N) run hm hk 1 (σ N) hs (by
    intro pos
    obtain ⟨L, hl, _, ht, hdiag, hr, _⟩ := greedyHilbert run N K pos
    exact ⟨L, L.opNorm_le_bound zero_le_one (fun x => by simpa using hl x), hr, ht, hdiag⟩)
  simp only [one_pow, mul_one] at hp
  refine ⟨hp, ?_⟩
  have b := blockRoot (N := N) (σ := σ) hm hk hg hd zero_le_one h.1 hs
    (by simp only [one_mul, mul_one]; exact hp)
  simpa only [Real.sqrt_one, mul_one] using b

theorem greedyBlockBanach : Specs.JointExpansions.AN13.greedyBlockBanach := by
  intro 𝕜 _ X _ _ _ F γ V f run N K m hm hk σ d δ S
  have hg := run.2.2.1
  have conv := greedy_convergence 𝕜 F γ run.1 run.2.1 hg run.2.2.2.1
  have h := (conv.2.2.2.2 V f run).2.2.2
  have ha : Antitone σ := h.1
  have hs : ∀ j, 0 ≤ σ j := ha.le_of_tendsto h.2
  have hd : 0 ≤ d := conv.2.2.1.le_of_tendsto conv.2.2.2.1 m
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp := blockProduct (N := N) run hm hk (Real.sqrt K) (Real.sqrt S) hs (by
    intro pos
    obtain ⟨L, _, _, _, hl, ht, hdiag, _, hr⟩ := greedyBanachBlock run N K pos
    exact ⟨L, hl, fun i => Real.le_sqrt_of_sq_le (hr i), ht, hdiag⟩)
  rw [Real.sq_sqrt hS, Real.sq_sqrt (Nat.cast_nonneg K)] at hp
  refine ⟨by rw [sq (K : ℝ)]; exact hp, ?_⟩
  have upper : S ≤ K * σ N ^ 2 := by
    simpa [S] using (Finset.sum_le_sum (s := Finset.univ) fun (i : Fin K) _ =>
      pow_le_pow_left₀ (hs _) (ha (Nat.le_add_right N i.val)) 2)
  apply blockRoot (σ := σ) hm hk hg hd (Nat.cast_nonneg K) ha hs
  refine hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (by positivity))
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left upper (by positivity)) (by positivity)) _

end JointExpansions.AN13
