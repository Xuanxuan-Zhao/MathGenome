import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeRaise
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeTransfer
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeK

open scoped BigOperators

namespace OrdinaryV89.AffineCubeRaise


open LocalUniformity.CubeSpec
open LocalUniformity.CubeKSpec (faceProduct)
open LocalUniformity.BoxSpec (cyclicExtend)
open AffineCubeRaiseSpec
open AffineCubeTransferSpec (translatedBlock)

private theorem groupGowers_succ_le {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) {r : ℕ} (hr : 0 < r) :
    groupGowers r f ≤ groupGowers (r + 1) f := by
  let A : (Fin r → G) → ℂ := fun h => 𝔼 x, faceProduct f h x
  have hmean : groupCubeMean (j := r) (fun _ => f) = 𝔼 h, A h := by
    change (𝔼 c : G × (Fin r → G), faceProduct f c.2 c.1) = _
    rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  have hnonneg (s : ℕ) (hs : 0 < s) : 0 ≤ groupGowers s f :=
    Real.rpow_nonneg (AffineCubeCs.groupCube_power f hs).2.1 _
  have hnorm : groupGowers r f ^ (2 ^ r : ℕ) ≤ 𝔼 h, ‖A h‖ := by
    have h := RCLike.norm_expect_le (K := ℂ) (s := Finset.univ) (f := A)
    rw [← hmean, (AffineCubeCs.groupCube_power f hr).2.2, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hnonneg r hr) _)] at h
    exact h
  have hcs : (𝔼 h, ‖A h‖) ^ 2 ≤ 𝔼 h, ‖A h‖ ^ 2 := by
    simpa only [mul_one, one_pow, Fintype.expect_const] using
      Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun h => ‖A h‖) (fun _ => 1)
  have hsq : (𝔼 h, ‖A h‖ ^ 2) = groupGowers (r + 1) f ^ (2 ^ (r + 1) : ℕ) :=
    LocalUniformity.CubeK.parallelFaceSquare r hr f
  have hpow : groupGowers r f ^ (2 ^ (r + 1) : ℕ) ≤
      groupGowers (r + 1) f ^ (2 ^ (r + 1) : ℕ) := by
    calc
      _ = (groupGowers r f ^ (2 ^ r : ℕ)) ^ 2 := by rw [pow_succ (2 : ℕ), pow_mul]
      _ ≤ (𝔼 h, ‖A h‖) ^ 2 := pow_le_pow_left₀ (pow_nonneg (hnonneg r hr) _) hnorm 2
      _ ≤ 𝔼 h, ‖A h‖ ^ 2 := hcs
      _ = _ := hsq
  exact (pow_le_pow_iff_left₀ (hnonneg r hr) (hnonneg (r + 1) (by omega))
    (show (2 ^ (r + 1) : ℕ) ≠ 0 by positivity)).mp hpow

theorem groupGowersMonotone : groupGowersMonotoneStatement := by
  intro G _ _ f r j hr hrj
  induction j, hrj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hrj ih => exact ih.trans (groupGowers_succ_le f (hr.trans_le hrj))

theorem transferFactorBounds : transferFactorBoundsStatement := by
  intro j _hj
  let B : ℝ := 10 * ((j : ℝ) + 1)
  let D : ℝ := B * ((j : ℝ) + 1)
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hD : 1 ≤ D := by
    exact one_le_mul_of_one_le_of_one_le hB (by linarith [Nat.cast_nonneg (α := ℝ) j])
  refine ⟨1 / D ^ (j + 1), by positivity, ?_⟩
  intro a H r hH _hr hrj
  dsimp only
  let n : ℝ := (cubes r H).card
  have hn : 0 ≤ n := by dsimp [n]; positivity
  rw [AffineCubeTransfer.translatedCubes, Finset.card_map]
  have hM : ((10 * (j + 1) * H : ℕ) : ℝ) = B * (H : ℝ) := by
    simp [B]
  rw [hM]
  change _ ≤ (n / (B * (H : ℝ)) ^ (r + 1)) ^ ((2 ^ r : ℝ)⁻¹) ∧
    (n / (B * (H : ℝ)) ^ (r + 1)) ^ ((2 ^ r : ℝ)⁻¹) ≤ 1
  have hden : 0 < (B * (H : ℝ)) ^ (r + 1) := by positivity
  have hcount := AffineCubeCounts.cube_count r H hH
  have hup : n / (B * (H : ℝ)) ^ (r + 1) ≤ 1 := by
    rw [div_le_one hden]
    calc
      n ≤ (H : ℝ) ^ (r + 1) := by dsimp [n]; exact_mod_cast hcount.2
      _ ≤ (B * (H : ℝ)) ^ (r + 1) :=
        pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) hB) _
  have hlo : 1 / D ^ (j + 1) ≤ n / (B * (H : ℝ)) ^ (r + 1) := by
    apply (div_le_div_iff₀ (by positivity) hden).2
    rw [one_mul, mul_pow, mul_comm n]
    calc
      B ^ (r + 1) * (H : ℝ) ^ (r + 1) ≤
          B ^ (r + 1) * (((r : ℝ) + 1) ^ (r + 1) * n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [n]
        exact_mod_cast hcount.1
      _ = (B * ((r : ℝ) + 1)) ^ (r + 1) * n := by rw [mul_pow B, mul_assoc]
      _ ≤ D ^ (r + 1) * n := by
        apply mul_le_mul_of_nonneg_right _ hn
        apply pow_le_pow_left₀ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add_left (show (r : ℝ) ≤ (j : ℝ) by exact_mod_cast hrj) 1
      _ ≤ D ^ (j + 1) * n :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (Nat.succ_le_succ hrj)) hn
  refine ⟨hlo.trans (Real.self_le_rpow_of_le_one (by positivity) hup ?_), ?_⟩
  · apply inv_le_one_of_one_le₀
    exact one_le_pow₀ (by norm_num)
  · exact Real.rpow_le_one (by positivity) hup (by positivity)

theorem intervalGowersRaise : intervalGowersRaiseStatement := by
  intro j hj
  obtain ⟨c, hc, hb⟩ := transferFactorBounds j hj
  refine ⟨c⁻¹, by positivity, ?_⟩
  intro a H r f hH hr hrj
  let I := translatedBlock a H
  let M := 10 * (j + 1) * H
  let : NeZero M := ⟨by dsimp [M]; positivity⟩
  have hM : 2 * I.integers.card < M := by
    change 2 * (translatedBlock a H).integers.card < 10 * (j + 1) * H
    rw [AffineCubeTransfer.translatedBlockCard]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hH
  let t (s : ℕ) : ℝ :=
    ((intervalCubes s I).card / (M : ℝ) ^ (s + 1)) ^ ((2 ^ s : ℝ)⁻¹)
  have hrt : c ≤ t r := (hb a hH hr hrj).1
  have hjt : t j ≤ 1 := (hb a hH hj le_rfl).2
  have hi (s : ℕ) (hs : 0 < s) : 0 ≤ intervalGowers s I f :=
    Real.rpow_nonneg (AffineCubeCs.intervalCube_power I f hs).2.1 _
  have hmono := groupGowersMonotone (cyclicExtend M I.integers f) hr hrj
  rw [AffineCubeTransfer.intervalGowersTransfer I f hr hM,
    AffineCubeTransfer.intervalGowersTransfer I f hj hM] at hmono
  change t r * intervalGowers r I f ≤ t j * intervalGowers j I f at hmono
  change intervalGowers r I f ≤ c⁻¹ * intervalGowers j I f
  apply (le_inv_mul_iff₀ hc).2
  calc
    c * intervalGowers r I f ≤ t r * intervalGowers r I f :=
      mul_le_mul_of_nonneg_right hrt (hi r hr)
    _ ≤ t j * intervalGowers j I f := hmono
    _ ≤ intervalGowers j I f := mul_le_of_le_one_left (hi j hj) hjt

end OrdinaryV89.AffineCubeRaise
