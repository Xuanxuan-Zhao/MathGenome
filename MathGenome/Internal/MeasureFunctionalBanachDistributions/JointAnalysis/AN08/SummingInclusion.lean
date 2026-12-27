import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_05
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp

universe u v
namespace JointAnalysis.AN08.Summing

private lemma holder_root {m : ℕ} {p q r : ℝ} (hp : 0 < p)
    (h : Real.HolderTriple r q p) (f g : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, (f i * g i) ^ p) ^ (1 / p) ≤
    (∑ i, f i ^ r) ^ (1 / r) * (∑ i, g i ^ q) ^ (1 / q) := by
  have hr := h.left_pos
  have hq := h.right_pos
  have A := Finset.sum_nonneg (s := Finset.univ) fun i _ => Real.rpow_nonneg (hf i) r
  have B := Finset.sum_nonneg (s := Finset.univ) fun i _ => Real.rpow_nonneg (hg i) q
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (mul_nonneg (hf i) (hg i)) p)
    (Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg Finset.univ h (fun i _ => hf i)
      (fun i _ => hg i)) (one_div_pos.mpr hp).le).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg A _) (Real.rpow_nonneg B _),
    ← Real.rpow_mul A, ← Real.rpow_mul B,
    show p / r * (1 / p) = 1 / r by field_simp,
    show p / q * (1 / p) = 1 / q by field_simp]

variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem constants_mono {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (T : X →L[𝕜] Y) :
    constants p T ⊆ constants q T := by
  rcases hpq.eq_or_lt with rfl | hlt
  · exact Set.Subset.rfl
  rintro C ⟨hC, hT⟩
  refine ⟨hC, fun m x => ?_⟩
  have hp0 := zero_lt_one.trans_le hp
  have hq := hp.trans hpq
  have hq0 := hp0.trans hlt
  have hd := sub_pos.mpr hlt
  let r := p * q / (q - p)
  have hr : 0 < r := div_pos (mul_pos hp0 hq0) hd
  have H : Real.HolderTriple r q p := by
    refine ⟨?_, hr, hq0⟩
    dsimp [r]
    rw [inv_div]
    field_simp
    ring
  let a := fun i => ‖T (x i)‖
  have ha : ∀ i, 0 ≤ a i := fun i => norm_nonneg _
  let S := ∑ i, a i ^ q
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _
  change S ^ (1 / q) ≤ C * weakNorm 𝕜 q x
  rcases hS.eq_or_lt with hz | hpos
  · rw [← hz, Real.zero_rpow (one_div_pos.mpr hq0).ne']
    exact mul_nonneg hC (weakNorm_bounds 𝕜 hq x).2.2.2.1
  let f := fun i => a i ^ ((q - p) / p)
  have hf : ∀ i, 0 ≤ f i := fun i => Real.rpow_nonneg (ha i) _
  let y := fun i => (f i : 𝕜) • x i
  have hfr : ∑ i, f i ^ r = S := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    rw [← Real.rpow_mul (ha i), show (q - p) / p * r = q by unfold r; field_simp]
  have hTy : listNorm p (T ∘ y) = S ^ (1 / p) := by
    unfold listNorm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply, y, map_smul, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (hf i)]
    change (f i * a i) ^ p = a i ^ q
    rw [Real.mul_rpow (hf i) (ha i)]
    dsimp only [f]
    rw [← Real.rpow_mul (ha i), div_mul_cancel₀ _ hp0.ne',
      ← Real.rpow_add_of_nonneg (ha i) hd.le hp0.le, sub_add_cancel]
  have hw : weakNorm 𝕜 p y ≤ S ^ (1 / r) * weakNorm 𝕜 q x := by
    apply (weakNorm_bounds 𝕜 hp y).2.2.1.2
    rintro _ ⟨φ, hφ, rfl⟩
    have hb := holder_root hp0 H f (fun i => ‖φ (x i)‖) hf (fun _ => norm_nonneg _)
    rw [hfr] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((weakNorm_bounds 𝕜 hq x).2.2.1.1 (show listNorm q (φ ∘ x) ∈ testValues 𝕜 q x from
        ⟨φ, hφ, rfl⟩)) (Real.rpow_nonneg hS (1 / r)))
    simpa only [listNorm, Function.comp_apply, y, map_smul, norm_smul,
      RCLike.norm_ofReal, abs_of_nonneg (hf _)] using hb
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hpos (1 / r))
  rw [← Real.rpow_add hpos, show 1 / r + 1 / q = 1 / p by
    simpa only [one_div] using H.inv_add_inv_eq_inv,
    ← hTy, mul_left_comm]
  exact (hT m y).trans (mul_le_mul_of_nonneg_left hw hC)

end JointAnalysis.AN08.Summing
