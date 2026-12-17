import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeFacts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeNorm

open scoped BigOperators

namespace ComplexShiftLimits.Companion.CubeFacts

open CubeFactsSpec
open LocalUniformity (CubeVertex ShortInterval finiteAverage)
open LocalUniformity.CubeSpec
open OrdinaryV89 (blockInterval cubes)
private theorem positiveOrder {s : ℕ} (hs : 2 ≤ s) : 0 < s :=
  Nat.zero_lt_of_lt (Nat.lt_of_succ_le hs)

theorem groupPower : groupPowerStatement.{u} := by
  intro G _ _ s f hs
  exact OrdinaryV89.AffineCubeCs.groupCube_power f (positiveOrder hs)

theorem intervalPower : intervalPowerStatement := by
  intro s I f hs
  exact OrdinaryV89.AffineCubeCs.intervalCube_power I f (positiveOrder hs)

theorem groupNormLaws : groupNormLawsStatement.{u} := by
  intro G _ _ s hs
  exact ⟨OrdinaryV89.AffineCubeNorm.groupSeminorm (positiveOrder hs),
    OrdinaryV89.AffineCubeNorm.groupDefinite hs⟩

theorem intervalNormLaws : intervalNormLawsStatement := by
  intro s I hs
  have hlo := OrdinaryV89.AffineCubeNorm.intervalSeminorm I (positiveOrder hs)
  refine ⟨hlo.1, hlo.2, fun f => ?_⟩
  by_cases hI : I.integers.Nonempty
  · exact OrdinaryV89.AffineCubeNorm.intervalDefinite I hI hs f
  · have hv (n : ℤ) (hn : n ∈ I.integers) : f n = 0 := (hI ⟨n, hn⟩).elim
    exact ⟨fun _ => hv, fun _ => (hlo.2 f 0 hv).trans hlo.1.2.1⟩

theorem intervalWordContinuous : intervalWordContinuousStatement := by
  intro s I hs
  apply (intervalNormLaws I hs).1.2.2.2.2.comp
  apply continuous_pi
  intro n
  by_cases hn : n ∈ I.integers
  · simpa only [dite_eq_left hn] using (continuous_apply (⟨n, hn⟩ : ↥I.integers))
  · simp only [dite_eq_right hn]
    exact continuous_const

theorem groupUnitPhase : groupUnitPhaseStatement.{u} := by
  intro G _ _ s f c hs hc
  change CubeWindowsSpec.groupGowersValue s (c • f) = CubeWindowsSpec.groupGowersValue s f
  rw [(groupNormLaws hs).1.2.2.1, hc, one_mul]

theorem intervalUnitPhase : intervalUnitPhaseStatement := by
  intro s I f c hs hc
  exact OrdinaryV89.AffineCubeNorm.intervalUnitPhase I f c (positiveOrder hs) hc

theorem groupBounds : groupBoundsStatement.{u} := by
  intro G _ _ s f hs hf
  exact OrdinaryV89.AffineCubeCs.groupGowers_bounds f (positiveOrder hs) hf

theorem intervalBounds : intervalBoundsStatement := by
  intro s I f hs hf
  exact OrdinaryV89.AffineCubeCs.intervalGowers_bounds I f (positiveOrder hs) hf

theorem groupConstUnit : groupConstUnitStatement.{u} := by
  intro G _ _ s c hs hc
  rw [show (fun _ : G => c) = (fun _ : G => c * 1) by simp, groupUnitPhase _ c hs hc]
  simp [CubeWindowsSpec.groupGowersValue, groupGowers, groupCubeMean, finiteAverage,
    cornerProduct, conjugateAt, LocalUniformity.conjugate]

private theorem intervalCubes_nonempty {s : ℕ} {I : ShortInterval} (hI : I.integers.Nonempty) :
    (intervalCubes s I).Nonempty := by
  obtain ⟨n, hn⟩ := hI
  exact ⟨(n, 0), LocalUniformity.Cube.mem_intervalCubes.mpr fun ω => by simpa [position] using hn⟩

theorem intervalConstUnit : intervalConstUnitStatement := by
  intro s I c hI hs hc
  rw [show (fun _ : ℤ => c) = (fun _ : ℤ => c * 1) by simp, intervalUnitPhase I _ c hs hc]
  simp [CubeWindowsSpec.intervalGowersValue, intervalGowers, intervalCubeMean, finiteAverage,
    cornerProduct, conjugateAt, LocalUniformity.conjugate, intervalCubes_nonempty (s := s) hI]

theorem groupMixed : groupMixedStatement.{u} := by
  intro G _ _ s f hs
  exact OrdinaryV89.AffineCubeCs.norm_groupCubeMean_le f (positiveOrder hs)

theorem intervalMixed : intervalMixedStatement := by
  intro s I f hs
  exact OrdinaryV89.AffineCubeCs.norm_intervalCubeMean_le I f (positiveOrder hs)

theorem groupCorner : groupCornerStatement.{u} := by
  intro G _ _ s f hs hf
  exact OrdinaryV89.AffineCubeCs.norm_groupCornerMean_le f (positiveOrder hs) hf

theorem intervalCorner : intervalCornerStatement := by
  intro s I f hs hf
  exact OrdinaryV89.AffineCubeNorm.intervalCornerBound I f (positiveOrder hs) hf

private theorem blockIntegers (m : ℕ) : (blockInterval m).integers = Finset.Ico 0 (m : ℤ) := by
  simpa [OrdinaryV89.AffineCubeTransfer.translatedBlock,
    OrdinaryV89.AffineCubeTransferSpec.translatedBlock, blockInterval] using
    OrdinaryV89.AffineCubeTransfer.translatedBlockIntegers 0 m

theorem blockSumTransfer : blockSumTransferStatement := by
  intro s m M _ f hM
  have hcard : (blockInterval m).integers.card = m := by
    rw [blockIntegers, Int.card_Ico, sub_zero, Int.toNat_natCast]
  have hsize : 2 * (blockInterval m).integers.card < M := by rw [hcard]; exact hM
  have h := OrdinaryV89.AffineCubeTransfer.intervalCubeTransfer (M := M) (blockInterval m) f hsize
  change _ = ∑ c ∈ cubes s m, cornerProduct f c.1 c.2
  have hcubes : intervalCubes s (blockInterval m) = cubes s m := rfl
  simp only [groupCubeMean, intervalCubeMean, finiteAverage, Finset.expect_eq_sum_div_card,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ← pow_succ', blockIntegers, hcubes] at h
  push_cast at h
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  have hD : (M : ℂ) ^ (s + 1) ≠ 0 := pow_ne_zero _ hMne
  by_cases hc : (cubes s m).card = 0
  · simp only [Finset.card_eq_zero.mp hc, Finset.sum_empty, zero_div, mul_zero] at h ⊢
    exact (div_eq_zero_iff.mp h).resolve_right hD
  · have hC : ((cubes s m).card : ℂ) ≠ 0 := by exact_mod_cast hc
    rw [div_mul_div_comm, mul_comm ((cubes s m).card : ℂ), mul_div_mul_right _ _ hC] at h
    exact (div_left_inj' hD).mp h

theorem cubeCount : cubeCountStatement := by
  intro s m hm
  obtain ⟨hl, hu⟩ := OrdinaryV89.AffineCubeCounts.cube_count s m hm
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, hu⟩
  rw [mul_comm]
  exact_mod_cast hl

theorem cubesAtBaseCount : cubesAtBaseCountStatement :=
  OrdinaryV89.AffineCubeCounts.cubes_at_base_count

theorem pairCollisionCount : pairCollisionCountStatement :=
  OrdinaryV89.AffineCubeCounts.pair_collision_count

theorem baseCollisionCount : baseCollisionCountStatement :=
  OrdinaryV89.AffineCubeCounts.base_collision_count

end ComplexShiftLimits.Companion.CubeFacts
