import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SharpHeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RealCube
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeFactors
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Height
import Batteries.Tactic.OpenPrivate

open scoped BigOperators

namespace OrdinaryV89.SharpHeight

open SharpHeightSpec
open LocalUniformity (ModelPair finiteAverage modelCutoff primesUpTo)
open LocalUniformity.CubeDataSpec (CubeTuple)
open LocalUniformity.CubePhaseSpec (realFactor)
open LocalUniformity.RealCubeSpec (amplitude)
open LocalUniformity.PadicSpec (cutoffPrimes localCubeIntegral localFactor)

open private countingConstant exists_large_shift_cube from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Height

private theorem realFactorMeanLower {j N : ℕ} {X δ : ℝ} {a : ModelPair}
    {f : ArithmeticSequence} {z : ℕ → ℂ} (hf : OneBounded f)
    (hz : ∀ p ∈ primesUpTo (modelCutoff X), ‖z p‖ ≤ 1)
    (hprod : δ ≤ CubeFactorsSpec.factorProductMean (j := j) f X a z N) :
    δ ≤ finiteAverage (LocalUniformity.CubeDataSpec.cubes j N) (fun c => ‖realFactor X a.tau c‖) := by
  classical
  let _ : NeZero (a.xi.level : ℕ) := ⟨a.xi.level.ne_zero⟩
  apply hprod.trans
  change LocalUniformity.MainProdSpec.factorProductMean (j := j) f X a z N ≤ _
  unfold LocalUniformity.MainProdSpec.factorProductMean finiteAverage
  apply Finset.expect_le_expect
  intro c _
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro p _
  let _ : Fact p.val.val.Prime := ⟨p.val.property⟩
  have hp : p.val.val ∈ primesUpTo (modelCutoff X) := by
    obtain ⟨r, _, hr⟩ := Finset.mem_map.mp p.property
    exact (congrArg Subtype.val hr) ▸ r.property
  exact (CubeFactors.local_cube_bound a.xi.character f hf a.tau p.val.val
    (z p.val.val) (hz _ hp) c).2

theorem heightOfFactorProduct : heightOfFactorProductStatement := by
  intro j hj δ hδ
  obtain ⟨D, hD, hreal⟩ := LocalUniformity.RealCube.realFactor_bound j hj
  let T := countingConstant j
  have hT : 0 < T := by
    unfold T countingConstant
    positivity
  let b := δ / (8 * T) / 2
  have hb : 0 < b := by positivity
  let K := (D / (δ / 4)) / b ^ j
  refine ⟨K, max 2 (4 * T / δ + 1), by positivity, le_max_left _ _, ?_⟩
  intro f X H a N z hf hH hHX hclose hz hprod
  have hH₂ : 2 ≤ H := (le_max_left _ _).trans hH
  have hHpos : 0 < H := by linarith
  have hXpos : 0 < X := hHpos.trans_le hHX
  by_cases ht : a.tau = 0
  · rw [ht, abs_zero]
    positivity
  have hNpos : (0 : ℝ) < N := by linarith [(abs_le.mp hclose).1]
  have hlen : 4 * T / δ ≤ (N : ℝ) := by
    linarith [(le_max_right 2 (4 * T / δ + 1)).trans hH, (abs_le.mp hclose).1]
  obtain ⟨c, hc, hsteps, hnorm⟩ := exists_large_shift_cube (j := j) (L := N)
    (by omega : 0 < j)
    (by exact_mod_cast hNpos) hδ hlen
    (fun c hc => CubeFactors.real_factor_bound hXpos hc a.tau)
    (realFactorMeanLower hf hz hprod)
  have hsteps' (i : Fin j) : b * H ≤ |(c.2 i : ℝ)| := by
    calc
      b * H = (δ / (8 * T)) * (H / 2) := by dsimp [b]; ring
      _ ≤ (δ / (8 * T)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hclose).1]) (by positivity)
      _ ≤ _ := (hsteps i).le
  have hP : (b * H) ^ j ≤ ∏ i : Fin j, |(c.2 i : ℝ)| := by
    calc
      _ = ∏ _ : Fin j, (b * H) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hsteps' i)
  have hU : 0 < amplitude X a.tau c := by
    apply div_pos _ (pow_pos hXpos _)
    exact mul_pos (abs_pos.mpr ht) ((pow_pos (mul_pos hb hHpos) _).trans_le hP)
  have hXone : 1 ≤ X := by linarith
  have hNX : (N : ℝ) ≤ X + 1 := by linarith [(abs_le.mp hclose).2]
  have hUbound : amplitude X a.tau c ≤ D / (δ / 4) := by
    have h := hnorm.trans ((hreal X a.tau N c hXone hNX hc hU).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le))
    rw [← div_eq_mul_inv, le_div_iff₀ hU] at h
    exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using h)
  have hscale : |a.tau| * (b * H) ^ j / X ^ j ≤ D / (δ / 4) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (abs_nonneg _))
      (pow_nonneg hXpos.le _)).trans hUbound
  rw [div_le_iff₀ (pow_pos hXpos j)] at hscale
  have hid : K * (X / H) ^ j * (b * H) ^ j = (D / (δ / 4)) * X ^ j := by
    dsimp only [K]
    rw [mul_assoc, ← mul_pow]
    have he : X / H * (b * H) = b * X := by
      rw [mul_comm b H, ← mul_assoc, div_mul_cancel₀ _ hHpos.ne', mul_comm]
    rw [he, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]
  exact le_of_mul_le_mul_right (hscale.trans_eq hid.symm) (pow_pos (mul_pos hb hHpos) j)

theorem sharpHeight : sharpHeightStatement.{u, v} := by
  intro G k d M B F hF η hη
  obtain ⟨δ, H₁, hδ, hprod⟩ := RealCube.positiveFactorProduct B F hF η hη
  obtain ⟨K, H₂, hK, _, hheight⟩ :=
    heightOfFactorProduct (k + 1) (Nat.succ_le_succ hF.1) δ hδ
  refine ⟨K, max H₁ H₂, hK, ?_⟩
  intro A C
  obtain ⟨X₀, hpositive⟩ := hprod A C
  refine ⟨X₀, ?_⟩
  intro f X H a hf hmul hX hH hHX hbias hcond hτ
  obtain ⟨N, _, hclose, _, hmean⟩ :=
    hpositive f X H a hf hmul hX ((le_max_left _ _).trans hH) hHX hbias hcond hτ
  exact hheight f X H a N (fun _ => 0) hf ((le_max_right _ _).trans hH) hHX hclose
    (by simp) (hmean (fun _ => 0) (by simp))

end OrdinaryV89.SharpHeight
