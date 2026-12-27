import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.RapidLinks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.RapidSequences
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearCofinal
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_02
import Mathlib.Analysis.PSeries

noncomputable section
namespace JointAnalysis.AN07.RapidLinks
open RapidSequences Links NullQuotient ExpandedFA.P1.SeminormNullQuotient
open scoped NNReal

variable (K : Type*) [RCLike K]

theorem mono : Monotone (p K) := by
  intro k l h x
  change ‖row K k x‖ ≤ ‖row K l x‖
  apply lp.norm_mono (by simp)
  intro n
  rw [row_apply K k, row_apply K l, norm_mul, norm_mul, norm_pow, norm_pow,
    ← Nat.cast_succ, RCLike.norm_natCast]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) h) (norm_nonneg _)

theorem cofinal (q : Seminorm K (S K)) (hq : Continuous q) :
    ∃ k : ℕ, ∃ c : ℝ≥0, 0 < c ∧ q ≤ c • p K k := by
  obtain ⟨s, C, hc, hb⟩ := (C02_02.seminormCriterion (defining K) q).mp hq
  have h : s.sup (p K) ≤ p K (s.sup id) :=
    Finset.sup_le fun i hi => mono K (Finset.le_sup (f := id) hi)
  exact ⟨_, ⟨C, hc.le⟩, NNReal.coe_pos.mp hc, fun x =>
    (hb x).trans (mul_le_mul_of_nonneg_left (h x) hc.le)⟩

/-- In the Hilbert models the link is diagonal, indexed from one. -/
theorem diagonal (T : H K →L[K] H K)
    (ht : ∀ x n, T x n = x n * (((n+1 : ℕ) : K)^2)⁻¹) :
    IsNuclearMap T := by
  let φ := fun n => lp.evalCLM K (fun _ : ℕ => K) 2 n
  let y : ℕ → H K := fun n => lp.single 2 n ((((n+1 : ℕ) : K)^2)⁻¹)
  refine ⟨φ, y, ?_, ?_⟩
  · have hs := (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)).comp_injective
      Nat.succ_injective
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ hs
    intro n
    have he : ‖φ n‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      exact lp.norm_apply_le_norm (by simp) x n
    apply (mul_le_mul_of_nonneg_right he (norm_nonneg (y n))).trans
    dsimp [y, Function.comp]
    rw [one_mul, lp.norm_single (by simp), norm_inv, norm_pow, RCLike.norm_natCast]
  · intro x
    convert lp.hasSum_single (by simp) (T x) using 1
    funext n
    dsimp only [y]
    rw [← lp.single_smul, ht]
    rfl

/-- Scaling the row by the same constant realizes the scaled seminorm. -/
theorem scaledModel (k : ℕ) (c : ℝ≥0) (hc : 0 < c) :
    ∃ U : B (c • p K k) ≃ₗᵢ[K] H K,
      ∀ x, U (j (c • p K k) x) = ((c : ℝ) : K) • row K k x := by
  let q := c • p K k
  let a : K := (c : ℝ)
  have ha : a ≠ 0 := RCLike.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr hc).ne'
  let r := a • row K k
  have hr (x : S K) : ‖r x‖ = q x := by
    change ‖((c : ℝ) : K) • row K k x‖ = (c : ℝ) * ‖row K k x‖
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg c.coe_nonneg]
  have hk : nullSubspace q ≤ LinearMap.ker r := by
    intro x hx
    rw [LinearMap.mem_ker, ← norm_eq_zero, hr]
    exact hx
  let g : V q →ₗᵢ[K] H K := ⟨(nullSubspace q).liftQ r hk, by
    intro z
    obtain ⟨x, rfl⟩ := proj_surjective q z
    rw [norm_proj]
    exact hr x⟩
  have hd : DenseRange g := by
    apply ((completions K).2 k).2.1.mono
    rintro _ ⟨x, rfl⟩
    refine ⟨proj q (a⁻¹ • x), ?_⟩
    change a • row K k (a⁻¹ • x) = row K k x
    rw [map_smul, smul_inv_smul₀ ha]
  obtain ⟨U, hu, _⟩ := C01_02.completion_uniqueness K (V q) (B q) (H K)
    (i q) g (dense_i q) hd
  exact ⟨U, fun x => hu (proj q x)⟩

private theorem transport {X Y : Type*} [NormedAddCommGroup X] [NormedSpace K X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace K Y] [CompleteSpace Y]
    (A : X →L[K] Y) (U : Y ≃ₗᵢ[K] H K) (W : X ≃ₗᵢ[K] H K)
    (hA : ∀ z n, U (A z) n = W z n * (((n+1 : ℕ) : K)^2)⁻¹) : IsNuclearMap A := by
  let T := U.toLinearIsometry.toContinuousLinearMap.comp
    (A.comp W.symm.toLinearIsometry.toContinuousLinearMap)
  have ht : IsNuclearMap T := by
    apply diagonal
    intro x n
    change U (A (W.symm x)) n = _
    rw [hA, W.apply_symm_apply]
  have hn := ht.comp W.toLinearIsometry.toContinuousLinearMap
    U.symm.toLinearIsometry.toContinuousLinearMap
  have he : U.symm.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp W.toLinearIsometry.toContinuousLinearMap) = A := by
    ext z
    change U.symm (U (A (W.symm (W z)))) = A z
    rw [W.symm_apply_apply, U.symm_apply_apply]
  rw [he] at hn
  exact hn

set_option maxHeartbeats 800000 in
theorem scaledLink (k : ℕ) (c : ℝ≥0) (hc : 0 < c)
    (h : c • p K k ≤ c • p K (k+2)) : IsNuclearMap (J h) := by
  obtain ⟨U, hu⟩ := scaledModel K k c hc
  obtain ⟨W, hw⟩ := scaledModel K (k+2) c hc
  apply transport K (J h) U W
  intro z n
  let e := lp.evalCLM K (fun _ : ℕ => K) 2 n
  let d := (((n+1 : ℕ) : K)^2)⁻¹
  have eq : (fun z => e (U (J h z))) = (fun z => e (W z) * d) := by
    apply (dense_j (c • p K (k+2))).equalizer
      (e.continuous.comp (U.continuous.comp (J h).continuous))
      ((e.continuous.comp W.continuous).mul continuous_const)
    funext y
    change U (J h (j _ y)) n = W (j _ y) n * d
    rw [J_j, hu, hw]
    change ((c : ℝ) : K) * row K k y n = ((c : ℝ) : K) * row K (k+2) y n * d
    rw [row_apply K k, row_apply K (k+2), pow_add, ← Nat.cast_succ]
    have hn : ((n+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    dsimp only [d]
    rw [mul_assoc ((c : ℝ) : K), mul_right_comm (_ * _) (row K 0 y n), mul_inv_cancel_right₀
      (pow_ne_zero 2 hn)]
  exact congrFun eq z

theorem nuclear : Spec.Nuclear := by
  intro K _
  let := (defining K).toLocallyConvexSpace
  refine ⟨inferInstance, ?_⟩
  apply (isNuclearSpace_iff K (S K)).mpr
  intro q hq
  obtain ⟨k, c, hc, hqk⟩ := cofinal K q hq
  have h : c • p K k ≤ c • p K (k+2) := fun x =>
    mul_le_mul_of_nonneg_left (mono K (Nat.le_add_right k 2) x) c.coe_nonneg
  exact ⟨_, ((defining K).continuous_seminorm (k+2)).const_smul c, hqk.trans h,
    NuclearCofinal.nuclear_J_mono hqk h (le_refl _) (scaledLink K k c hc h)⟩

end JointAnalysis.AN07.RapidLinks
