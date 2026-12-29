import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.BasisBest
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace JointExpansions.AN13
open Finset
universe u v w

private theorem powerSumBound {p x : ℝ} (hp : 1 < p) (hx : 0 < x) (N : ℕ) :
    ∑ k ∈ range N, (x + ↑(k + 1)) ^ (-p) ≤ x ^ (-p + 1) / (p - 1) := by
  have anti : AntitoneOn (fun t : ℝ => t ^ (-p)) (Set.Icc x (x + N)) :=
    fun _ ha _ _ hab => Real.rpow_le_rpow_of_nonpos (hx.trans_le ha.1) hab (by linarith)
  refine anti.sum_le_integral.trans ?_
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by simp)]
    exact fun h => hx.not_ge h.1⟩)]
  generalize x ^ (-p + 1) = A
  have h := Real.rpow_nonneg (show 0 ≤ x + N by positivity) (-p + 1)
  rw [show -p + 1 = -(p - 1) by ring] at *
  rw [div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ h) (by linarith)

private theorem rankBound {τ S : ℝ} {c : ℕ → ℝ} (ht : 0 < τ)
    (hn : ∀ m, 0 ≤ c m) (hd : AntitoneOn c (Set.Ici 1))
    (hs : HasSum (fun m => c m ^ τ) S) (m : ℕ) (hm : 1 ≤ m) :
    c m ^ 2 ≤ (S ^ (1 / τ)) ^ 2 * (m : ℝ) ^ (-(2 / τ)) := by
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have h : (m : ℝ) * c m ^ τ ≤ S := by
    calc
      _ = ∑ _i ∈ Icc 1 m, c m ^ τ := by simp
      _ ≤ ∑ i ∈ Icc 1 m, c i ^ τ := sum_le_sum fun i hi =>
        Real.rpow_le_rpow (hn m) (hd (mem_Icc.mp hi).1 hm (mem_Icc.mp hi).2) ht.le
      _ ≤ S := (hs.summable.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (hn i) _)).trans_eq hs.tsum_eq
  have sn := (mul_nonneg mp.le (Real.rpow_nonneg (hn m) τ)).trans h
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hn m) τ)
    ((le_div_iff₀' mp).mpr h) (inv_pos.mpr ht).le
  rw [Real.rpow_rpow_inv (hn m) ht.ne', Real.div_rpow sn mp.le] at hr
  refine (pow_le_pow_left₀ (hn m) hr 2).trans_eq ?_
  rw [div_pow, one_div, Real.rpow_neg mp.le, ← Real.rpow_mul_natCast mp.le,
    div_eq_mul_inv]
  norm_num
  ring_nf
  simp

private theorem rpowSupport {τ : ℝ} (ht : 0 < τ) {X : Type*} (a : X → ℝ) (h : ∀ i, 0 ≤ a i) :
    Function.support (fun i => a i ^ τ) ⊆ {i | 0 < a i} := by
  intro i hi
  exact (h i).lt_of_ne fun hz => hi (by simp [← hz, Real.zero_rpow ht.ne'])

theorem strongTail :
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H] [CompleteSpace H] [Countable ι]
    (b : HilbertBasis ι 𝕂 H) (f : H) (α τ : ℝ), 0 < α → 0 < τ →
    1 / τ = 1 / 2 + α → Summable (fun i => coeffModulus b f i ^ τ) →
    ∀ n : ℕ, 1 ≤ n →
      termError b n f ≤ (2 / τ - 1) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-α) *
        (∑' i, coeffModulus b f i ^ τ) ^ (1 / τ) := by
  intro ι 𝕂 H _ _ _ _ _ b f α τ ha ht he hs n hn
  obtain ⟨c,hc⟩ := exists_coeffRearrangement b f
  let S := ∑' i, coeffModulus b f i ^ τ
  have sn : 0 ≤ S := tsum_nonneg fun i => Real.rpow_nonneg (norm_nonneg _) _
  have ranked : HasSum (fun m => c m ^ τ) S := by
    obtain ⟨e,heq⟩ := hc.2.2.2
    apply (hasSum_subtype_iff_of_support_subset (rpowSupport ht c hc.2.1)).mp
    have hh := (hasSum_subtype_iff_of_support_subset
      (rpowSupport ht (coeffModulus b f) (fun _ => norm_nonneg _))).mpr hs.hasSum
    simpa only [Function.comp_def, heq] using! (e.hasSum_iff.mpr hh)
  have hτ : 2 / τ = 2 * (1 / 2 + α) := by rw [← he]; ring
  have hp : 1 < 2 / τ := by linarith
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have dp := sub_pos.mpr hp
  change termError b n f ≤ _ * S ^ (1 / τ)
  apply le_of_sq_le_sq _ (by positivity)
  refine le_of_tendsto (basisBest b f c hc n).1.tendsto_sum_nat
    (Filter.Eventually.of_forall fun N => ?_)
  calc
    _ ≤ ∑ k ∈ range N, (S ^ (1 / τ)) ^ 2 * ((n : ℝ) + ↑(k + 1)) ^ (-(2 / τ)) := by
      apply sum_le_sum
      intro k _
      have h := rankBound ht hc.2.1 hc.2.2.1 ranked (k + (n + 1)) (by omega)
      rw [show k + (n + 1) = n + (k + 1) by omega, Nat.cast_add] at h
      simpa only [Nat.add_left_comm k n] using h
    _ ≤ (S ^ (1 / τ)) ^ 2 * ((n : ℝ) ^ (-(2 / τ) + 1) / (2 / τ - 1)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (powerSumBound hp np N) (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast dp.le, ← Real.rpow_mul_natCast np.le,
        show -(1 / 2 : ℝ) * ↑(2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
        show -(2 / τ) + 1 = -α * ↑(2 : ℕ) by push_cast; linarith]
      ring

end JointExpansions.AN13
