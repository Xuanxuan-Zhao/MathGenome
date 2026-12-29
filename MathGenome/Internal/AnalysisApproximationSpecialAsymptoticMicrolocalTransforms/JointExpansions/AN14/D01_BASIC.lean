import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D01_BASIC
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.QProducts
import Mathlib.Analysis.SpecificLimits.Normed

open Filter Topology
namespace JointExpansions.AN14
noncomputable def basicTerm : Specs.basicTermType := @Specs.basicTerm
noncomputable def basicPhi : Specs.basicPhiType := @Specs.basicPhi

private def tri (n : ℕ) := n*(n-1)/2

private lemma tri_succ (n : ℕ) : tri (n+1) = tri n + n := by
  unfold tri
  cases n with
  | zero => decide
  | succ n =>
    simp only [Nat.add_sub_cancel]
    rw [show (n+1+1)*(n+1) = (n+1)*n + 2*(n+1) by ring]
    omega

private lemma decay {u v : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (hv : 0 ≤ v) :
    Summable (fun n => u ^ tri n * v ^ n) := by
  refine summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num) ?_
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hu hu').mul_const v
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn
  simp only [Real.norm_of_nonneg (show 0 ≤ u ^ tri (n+1) * v ^ (n+1) by positivity),
    Real.norm_of_nonneg (show 0 ≤ u ^ tri n * v ^ n by positivity)]
  rw [tri_succ, pow_add, pow_succ v, show u ^ tri n * u ^ n * (v ^ n * v) =
    (u ^ n * v) * (u ^ tri n * v ^ n) by ring]
  exact mul_le_mul_of_nonneg_right hn.le (by positivity)

variable {q : ℂ} {r s : ℕ} (a : Fin r → ℂ) (b : Fin s → ℂ)

private noncomputable def frac (q : ℂ) (n : ℕ) :=
  (∏ i, qProd (a i) q n) / (qProd q q n * ∏ j, qProd (b j) q n)

private lemma term_norm (q z : ℂ) (n : ℕ) :
    ‖Specs.basicTerm a b q z n‖ =
    ‖frac a b q n‖ * ((‖q‖ ^ ((1 : ℤ) + s - r)) ^ tri n * ‖z‖ ^ n) := by
  change ‖frac a b q n * (((-1 : ℂ)^n * q^tri n)^((1 : ℤ)+s-r)) * z^n‖ = _
  simp only [norm_mul, norm_zpow, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_assoc]
  rw [← zpow_natCast ‖q‖, ← zpow_mul, mul_comm (tri n : ℤ), zpow_mul, zpow_natCast]

private lemma frac_limit (hq : ‖q‖ < 1)
    (ha : ∀ i (m : ℕ), a i ≠ (q^m)⁻¹) (hb : ∀ j (m : ℕ), b j ≠ (q^m)⁻¹) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => ‖frac a b q n‖) atTop (𝓝 L) := by
  have lim (x : ℂ) : Tendsto (qProd x q) atTop (𝓝 (qProdInf x q)) :=
    (qProd_converges hq).tendsto_at (Set.mem_univ x)
  have family {k : ℕ} (c : Fin k → ℂ) (hc : ∀ i (m : ℕ), c i ≠ (q^m)⁻¹) :
      (∏ i, qProdInf (c i) q) ≠ 0 ∧ Tendsto (fun n => ∏ i, qProd (c i) q n)
        atTop (𝓝 (∏ i, qProdInf (c i) q)) := by
    refine ⟨Finset.prod_ne_zero_iff.mpr fun i _ => qProdInf_ne_zero hq fun m hm =>
      hc i m (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp hm).symm), ?_⟩
    exact tendsto_finsetProd _ fun i _ => lim (c i)
  have hqq : qProdInf q q ≠ 0 := by
    apply qProdInf_ne_zero hq
    intro m hm
    have h := congrArg norm (sub_eq_zero.mp hm)
    rw [norm_one, ← pow_succ', norm_pow] at h
    exact (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)).ne h.symm
  obtain ⟨na, la⟩ := family a ha
  obtain ⟨nb, lb⟩ := family b hb
  have nd := mul_ne_zero hqq nb
  exact ⟨_, norm_pos_iff.mpr (div_ne_zero na nd), (la.div ((lim q).mul lb) nd).norm⟩

private lemma entire_of_summable
    (hs : ∀ z, Summable (Specs.basicTerm a b q z)) :
    Differentiable ℂ (Specs.basicPhi a b q) := by
  intro z
  let R := ‖z‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have ho : IsOpen {w : ℂ | ‖w‖ < R} := isOpen_lt continuous_norm continuous_const
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n w => Specs.basicTerm a b q w n)
    (hs (R : ℂ)).norm (by intro n; unfold Specs.basicTerm; fun_prop) ho
    (by
      intro n w hw
      rw [term_norm, term_norm, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) (le_of_lt hw) n)
          (by positivity)) (norm_nonneg _))
  exact hd.differentiableAt (ho.mem_nhds (show z ∈ {w : ℂ | ‖w‖ < R} from
    lt_add_one ‖z‖))

theorem basicConvergence : Specs.basicConvergence := by
  intro q h0 hq
  have nq := norm_pos_iff.mp h0
  have hz (m : ℕ) : 1 - (q^m)⁻¹ * q^m = 0 := by
    rw [inv_mul_cancel₀ (pow_ne_zero m nq), sub_self]
  refine ⟨qProd_converges hq, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      by_contra! hn
      exact qProdInf_ne_zero hq (fun j h => hn j
        (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h).symm)) hx
    · rintro ⟨m, rfl⟩
      exact tprod_of_exists_eq_zero (f := fun j : ℕ => 1 - (q^m)⁻¹ * q^j) ⟨m, hz m⟩
  intro r s a b hb
  constructor
  · intro i m hi z
    have ht (n : ℕ) (hn : n > m) : Specs.basicTerm a b q z n = 0 := by
      have hp : Specs.qProd (a i) q n = 0 := by
        rw [hi]
        exact Finset.prod_eq_zero (f := fun j : ℕ => 1 - (q^m)⁻¹ * q^j)
          (Finset.mem_range.mpr hn) (hz m)
      unfold Specs.basicTerm
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hp, zero_div, zero_mul, zero_mul]
    refine ⟨ht, ?_⟩
    have he (n : ℕ) : Specs.basicTerm a b q 1 n * z^n = Specs.basicTerm a b q z n := by
      simp [Specs.basicTerm]
    simp_rw [he]
    exact hasSum_sum_of_ne_finset_zero fun n hn => ht n (by
      rw [Finset.mem_range] at hn
      omega)
  intro ha
  obtain ⟨L, hL, hl⟩ := frac_limit a b hq ha hb
  obtain ⟨C, hC⟩ := hl.bddAbove_range
  have compare (z : ℂ)
      (hs : Summable (fun n => (‖q‖ ^ ((1 : ℤ) + s - r)) ^ tri n * ‖z‖ ^ n)) :
      Summable (Specs.basicTerm a b q z) := by
    refine Summable.of_norm_bounded (hs.mul_left C) fun n => ?_
    rw [term_norm]
    exact mul_le_mul_of_nonneg_right (hC (Set.mem_range_self n)) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · intro hrs
    have hs (z : ℂ) := compare z (decay (by positivity)
      (zpow_lt_one₀ h0 hq (by omega)) (norm_nonneg z))
    exact ⟨hs, entire_of_summable a b hs⟩
  · intro hrs z
    have he : (1 : ℤ) + s - r = 0 := by omega
    have hd (hz' : 1 ≤ ‖z‖) (ht : Tendsto (Specs.basicTerm a b q z) atTop (𝓝 0)) :
        False := by
      have hn := ht.norm
      rw [norm_zero] at hn
      apply hL.not_ge
      refine le_of_tendsto_of_tendsto hl hn (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [term_norm, he, zpow_zero, one_pow, one_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz')
    refine ⟨⟨fun hs => lt_of_not_ge fun h => hd h hs.tendsto_atTop_zero, fun h => compare z ?_⟩,
      hd⟩
    simpa only [he, zpow_zero, one_pow, one_mul] using
      summable_geometric_of_lt_one (norm_nonneg z) h
  · intro hrs z nz ht
    have hn := ht.norm
    rw [norm_zero] at hn
    have hi := (decay (u := ‖q‖ ^ (-((1 : ℤ) + s - r))) (v := ‖z‖⁻¹)
      (by positivity) (zpow_lt_one₀ h0 hq (by omega)) (by positivity)).tendsto_atTop_zero
    have hp := hn.mul hi
    rw [zero_mul] at hp
    apply hL.ne
    refine tendsto_nhds_unique (hp.congr' ?_) hl
    filter_upwards with n
    rw [term_norm, zpow_neg, inv_pow, inv_pow, ← mul_inv, mul_assoc,
      mul_inv_cancel₀ (by positivity), mul_one]

end JointExpansions.AN14
