import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Cubes
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeNorm

open scoped BigOperators

namespace ShiftLimits.Coding

open OrdinaryV89
open LocalUniformity (CubeVertex finiteAverage)
open LocalUniformity.CubeSpec (groupCubeMean intervalCubeMean)
open LocalUniformity.BoxSpec (cyclicExtend)

theorem blockLetters : CubeSpec.blockLetters := by
  intro m
  simpa [AffineCubeTransferSpec.translatedBlock, blockInterval] using
    AffineCubeTransfer.translatedBlockIntegers 0 m

theorem cubeMembership : CubeSpec.cubeMembership := OrdinaryV89.mem_cubes

private theorem blockCard (m : ℕ) : (blockInterval m).integers.card = m := by
  simpa [AffineCubeTransferSpec.translatedBlock, blockInterval] using
    AffineCubeTransfer.translatedBlockCard 0 m

private theorem mem_blockLetters {m : ℕ} {x : ℤ} :
    x ∈ (blockInterval m).integers ↔ 0 ≤ x ∧ x < (m : ℤ) := by
  rw [blockLetters m, Finset.mem_Ico]

theorem cubeCount : CubeSpec.cubeCount := by
  intro s m _ hm
  exact AffineCubeCounts.cube_count s m hm

theorem cubesAtBaseCount : CubeSpec.cubesAtBaseCount := by
  intro s m _ _ x
  exact AffineCubeCounts.cubes_at_base_count s m x

theorem pairCollisionCount : CubeSpec.pairCollisionCount := by
  intro s m _ _ v w hvw
  exact AffineCubeCounts.pair_collision_count (m := m) hvw

theorem baseCollisionCount : CubeSpec.baseCollisionCount := by
  intro s m _ _
  simpa only [mul_assoc] using AffineCubeCounts.base_collision_count s m

private theorem cubesCard_pos (s m : ℕ) (hm : 0 < m) : 0 < (cubes s m).card := by
  have h := (AffineCubeCounts.cube_count s m hm).1
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero, mul_zero] at h
  exact (not_le_of_gt (pow_pos hm (s + 1))) h

theorem integerCollisionCount : CubeSpec.integerCollisionCount := by
  intro s _
  obtain ⟨C, hC, hcount⟩ := AffineCubeCounts.integer_collision_bound s
  refine ⟨C, hC, fun m hm => ⟨?_, hcount m hm⟩⟩
  have hcard : (0 : ℝ) < ((cubes s m).card : ℝ) := by
    exact_mod_cast cubesCard_pos s m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hupper : ((cubes s m).card : ℝ) ≤ (m : ℝ) ^ (s + 1) := by
    exact_mod_cast (AffineCubeCounts.cube_count s m hm).2
  apply (mul_le_mul_iff_right₀ hm').mp
  calc
    (m : ℝ) * ((AffineCubeCounts.integerCollisions s m).card : ℝ)
        ≤ C * ((cubes s m).card : ℝ) := by
      rw [mul_comm (m : ℝ)]
      exact (div_le_div_iff₀ hcard hm').mp (hcount m hm)
    _ ≤ C * (m : ℝ) ^ (s + 1) := mul_le_mul_of_nonneg_left hupper hC.le
    _ = (m : ℝ) * (C * (m : ℝ) ^ s) := by rw [pow_succ, ← mul_assoc, mul_comm _ (m : ℝ)]

theorem cyclicCubePower : CubeSpec.cyclicCubePower := by
  intro s M _ hs f
  exact AffineCubeCs.groupCube_power f hs

theorem blockCubePower : CubeSpec.blockCubePower := by
  intro s m hs _ f
  exact AffineCubeCs.intervalCube_power (blockInterval m) f hs

theorem cyclicSeminorm : CubeSpec.cyclicSeminorm := by
  intro s M _ hs
  exact AffineCubeNorm.groupSeminorm hs

theorem blockSeminorm : CubeSpec.blockSeminorm := by
  intro s m hs _
  obtain ⟨hlaws, hcongr⟩ := AffineCubeNorm.intervalSeminorm (blockInterval m) hs
  refine ⟨hlaws, fun f g h => hcongr f g fun x hx => ?_⟩
  obtain ⟨hl, hr⟩ := mem_blockLetters.mp hx
  exact h x hl hr

theorem cyclicDefinite : CubeSpec.cyclicDefinite := by
  intro s M _ hs f
  exact AffineCubeNorm.groupDefinite hs f

theorem blockDefinite : CubeSpec.blockDefinite := by
  intro s m hs hm f
  have hnonempty : (blockInterval m).integers.Nonempty :=
    ⟨0, mem_blockLetters.mpr ⟨le_rfl, by exact_mod_cast hm⟩⟩
  rw [blockGowers, AffineCubeNorm.intervalDefinite (blockInterval m) hnonempty hs f]
  simp only [mem_blockLetters, and_imp]

theorem cyclicGowersBounds : CubeSpec.cyclicGowersBounds := by
  intro s M _ hs f hf
  exact AffineCubeCs.groupGowers_bounds f hs hf

theorem blockGowersBounds : CubeSpec.blockGowersBounds := by
  intro s m hs _ f hf
  refine AffineCubeCs.intervalGowers_bounds (blockInterval m) f hs (fun x hx => ?_)
  obtain ⟨hl, hr⟩ := mem_blockLetters.mp hx
  exact hf x hl hr

theorem cyclicMixedBound : CubeSpec.cyclicMixedBound := by
  intro s M _ hs f
  exact AffineCubeCs.norm_groupCubeMean_le f hs

theorem blockMixedBound : CubeSpec.blockMixedBound := by
  intro s m hs _ f
  exact AffineCubeCs.norm_intervalCubeMean_le (blockInterval m) f hs

theorem cyclicCornerBound : CubeSpec.cyclicCornerBound := by
  intro s M _ hs f hf
  exact AffineCubeCs.norm_groupCornerMean_le f hs hf

theorem blockCornerBound : CubeSpec.blockCornerBound := by
  intro s m hs _ f hf
  refine AffineCubeNorm.intervalCornerBound (blockInterval m) f hs (fun ω hω x hx => ?_)
  obtain ⟨hl, hr⟩ := mem_blockLetters.mp hx
  exact hf ω hω x hl hr

private theorem twiceBlockCard_lt {s m M : ℕ} (hM : 4 * (s + 1) * m < M) :
    2 * (blockInterval m).integers.card < M := by
  rw [blockCard]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right m (by omega)) hM

theorem cubeLift : CubeSpec.cubeLift := by
  intro s m M _ _ _ hM x h hx
  refine AffineCubeTransfer.intervalCubeLift (blockInterval m) (twiceBlockCard_lt hM) x h
    (fun ω => ?_)
  obtain ⟨n, hlo, hhi, hn⟩ := hx ω
  exact ⟨n, mem_blockLetters.mpr ⟨hlo, hhi⟩, hn⟩

theorem cubeSumTransfer : CubeSpec.cubeSumTransfer := by
  intro s m M _ _ hm hM f
  classical
  have h := AffineCubeTransfer.intervalCubeTransfer (M := M) (blockInterval m) f
    (twiceBlockCard_lt hM)
  have hcard : Fintype.card (ZMod M × (Fin s → ZMod M)) = M ^ (s + 1) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_succ, mul_comm]
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  have hc : ((cubes s m).card : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (cubesCard_pos s m hm))
  change groupCubeMean (fun ω => cyclicExtend M (blockInterval m).integers (f ω)) =
    ((cubes s m).card : ℂ) / (M : ℂ) ^ (s + 1) * intervalCubeMean (blockInterval m) f at h
  simp only [groupCubeMean, intervalCubeMean, finiteAverage, Finset.expect_eq_sum_div_card,
    Finset.card_univ, hcard, Nat.cast_pow] at h
  have hcubes : cubes s m = LocalUniformity.CubeSpec.intervalCubes s (blockInterval m) := rfl
  rw [← hcubes, blockLetters m] at h
  field_simp [hM0, hc] at h
  exact h

end ShiftLimits.Coding
