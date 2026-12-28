import Mathlib.Analysis.InnerProductSpace.Dual
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D02_01
import Mathlib.Tactic.Abel
open InnerProductSpace VariationalNotes.Existence
universe u
namespace FourVolumeAnalysis.AN17
theorem projectedIteration :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Nontrivial H] (K : Set H) (hne : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K)
    (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (M α : ℝ),
    (∀ x y, |a x y| ≤ M * ‖x‖ * ‖y‖) →
    0 < α → (∀ x, α * ‖x‖ ^ 2 ≤ a x x) →
    ∀ ℓ : H →L[ℝ] ℝ, ∃ (A : H →L[ℝ] H) (b : H),
      (∀ x y, inner ℝ (A x) y = a x y) ∧ (∀ y, inner ℝ b y = ℓ y) ∧ ‖A‖ ≤ M ∧
      ∀ τ : ℝ, 0 < τ → τ < 2 * α / M ^ 2 →
        let q := 1 - 2 * τ * α + τ ^ 2 * M ^ 2
        let r := Real.sqrt q
        let T := fun x => realProjection K hne hc hv (x - τ • A x + τ • b)
        0 ≤ q ∧ r < 1 ∧
        (∀ x y, ‖T x - T y‖ ≤ r * ‖x - y‖) ∧
        (∀ w, w = T w ↔ w ∈ K ∧ ∀ v ∈ K, ℓ (v - w) ≤ a w (v - w)) ∧
        ∀ w ∈ K, (∀ v ∈ K, ℓ (v - w) ≤ a w (v - w)) →
          ∀ x ∈ K, ∀ j : ℕ, ‖T^[j] x - w‖ ≤ r ^ j * ‖x - w‖ := by
  intro H _ _ _ _ K hne hc hv a M α ha hα hco ℓ
  obtain ⟨z, hz⟩ := exists_ne (0 : H)
  have hαM : α ≤ M := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
    calc
      _ ≤ |a z z| := (hco z).trans (le_abs_self _)
      _ ≤ M * ‖z‖ * ‖z‖ := ha z z
      _ = _ := by ring
  have hM := hα.trans_le hαM
  have hab : ∀ x y, ‖a x y‖ ≤ M * ‖x‖ * ‖y‖ := by
    simpa only [Real.norm_eq_abs] using ha
  let B := a.mkContinuous₂ M hab
  let A : H →L[ℝ] H := continuousLinearMapOfBilin (𝕜 := ℝ) B
  let b := (toDual ℝ H).symm ℓ
  have hA : ∀ x y, inner ℝ (A x) y = a x y :=
    fun x y => continuousLinearMapOfBilin_apply (𝕜 := ℝ) B x y
  have hb : ∀ y, inner ℝ b y = ℓ y := fun _ => toDual_symm_apply
  have hbound (x : H) : ‖A x‖ ≤ M * ‖x‖ := by
    calc
      ‖A x‖ = ‖B x‖ := (toDual ℝ H).symm.norm_map (B x)
      _ ≤ ‖B‖ * ‖x‖ := B.le_opNorm x
      _ ≤ _ := mul_le_mul_of_nonneg_right (a.mkContinuous₂_norm_le hM.le hab) (norm_nonneg _)
  refine ⟨A, b, hA, hb, A.opNorm_le_bound hM.le hbound, ?_⟩
  intro τ ht ht' q r T
  have hq : 0 ≤ q := by
    dsimp [q]
    nlinarith only [sq_nonneg (1 - τ * M), mul_le_mul_of_nonneg_left hαM ht.le]
  have hr : r < 1 := by
    have hlt := (lt_div_iff₀ (sq_pos_of_pos hM)).mp ht'
    have hex : r ^ 2 = q := Real.sq_sqrt hq
    have hq1 : q < 1 := by
      dsimp [q]
      nlinarith only [mul_lt_mul_of_pos_left hlt ht]
    nlinarith
  have hstep (d : H) : ‖d - τ • A d‖ ≤ r * ‖d‖ := by
    have hs : ‖d - τ • A d‖ ^ 2 ≤ q * ‖d‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, hA,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
      dsimp [q]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hbound d) 2
      nlinarith only [mul_le_mul_of_nonneg_left (hco d) ht.le,
        mul_le_mul_of_nonneg_left hsq (sq_nonneg τ)]
    simpa only [Real.sqrt_mul hq, Real.sqrt_sq (norm_nonneg d)] using Real.le_sqrt_of_sq_le hs
  obtain ⟨_, _, hproj, _, hLip⟩ := projectionClosedConvex K hne hc hv
  have hT (x y : H) : ‖T x - T y‖ ≤ r * ‖x - y‖ := by
    have h := hLip.dist_le_mul (x - τ • A x + τ • b) (y - τ • A y + τ • b)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub,
      NNReal.coe_one, one_mul] at h
    apply h.trans
    rw [show x - τ • A x - (y - τ • A y) = x - y - τ • A (x - y) by
      rw [map_sub, smul_sub]
      abel]
    exact hstep (x - y)
  have hfix (w : H) : w = T w ↔ w ∈ K ∧ ∀ v ∈ K, ℓ (v - w) ≤ a w (v - w) := by
    dsimp [T]
    rw [hproj, show w - τ • A w + τ • b - w = τ • (b - A w) by
      rw [smul_sub]
      abel]
    refine and_congr_right fun _ => forall_congr' fun v => forall_congr' fun _ => ?_
    rw [real_inner_smul_left, inner_sub_left, hb, hA,
      ← mul_zero τ, mul_le_mul_iff_right₀ ht, sub_nonpos]
  refine ⟨hq, hr, hT, hfix, ?_⟩
  intro w hw hvi x _ j
  have hw' := (hfix w).mpr ⟨hw, hvi⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have h := hT (T^[j] x) w
    rw [← hw'] at h
    exact h.trans (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _))

end FourVolumeAnalysis.AN17
