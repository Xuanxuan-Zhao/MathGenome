import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACubeFacts
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeFacts

namespace ArithmeticShiftLaws.ACubeFacts

open ACubeFactsSpec
open OrdinaryV89 (blockInterval)
open OrdinaryV89.AffineCubeCounts (integerCollisions)
open ComplexShiftLimits.Companion

universe u

theorem groupPower : groupPowerStatement.{u} :=
  CubeFacts.groupPower.{u}

theorem intervalPower : intervalPowerStatement :=
  CubeFacts.intervalPower

theorem groupNormLaws : groupNormLawsStatement.{u} :=
  CubeFacts.groupNormLaws.{u}

theorem intervalNormLaws : intervalNormLawsStatement :=
  CubeFacts.intervalNormLaws

theorem intervalWordContinuous : intervalWordContinuousStatement :=
  CubeFacts.intervalWordContinuous

theorem groupUnitPhase : groupUnitPhaseStatement.{u} :=
  CubeFacts.groupUnitPhase.{u}

theorem intervalUnitPhase : intervalUnitPhaseStatement :=
  CubeFacts.intervalUnitPhase

theorem groupBounds : groupBoundsStatement.{u} :=
  CubeFacts.groupBounds.{u}

theorem intervalBounds : intervalBoundsStatement :=
  CubeFacts.intervalBounds

theorem groupConstUnit : groupConstUnitStatement.{u} :=
  CubeFacts.groupConstUnit.{u}

theorem intervalConstUnit : intervalConstUnitStatement :=
  CubeFacts.intervalConstUnit

theorem groupMixed : groupMixedStatement.{u} :=
  CubeFacts.groupMixed.{u}

theorem intervalMixed : intervalMixedStatement :=
  CubeFacts.intervalMixed

theorem groupCorner : groupCornerStatement.{u} :=
  CubeFacts.groupCorner.{u}

theorem intervalCorner : intervalCornerStatement :=
  CubeFacts.intervalCorner

theorem blockSumTransfer : blockSumTransferStatement := by
  intro s m M _ f hM
  have hsize : 2 * m ≤ 4 * (s + 1) * m :=
    Nat.mul_le_mul_right m (by omega)
  exact CubeFacts.blockSumTransfer f (hsize.trans_lt hM)

theorem cubeCount : cubeCountStatement :=
  CubeFacts.cubeCount

theorem cubesAtBaseCount : cubesAtBaseCountStatement :=
  CubeFacts.cubesAtBaseCount

theorem pairCollisionCount : pairCollisionCountStatement :=
  CubeFacts.pairCollisionCount

theorem baseCollisionCount : baseCollisionCountStatement :=
  CubeFacts.baseCollisionCount

theorem integerCollisionCount : integerCollisionCountStatement := by
  intro s
  obtain ⟨C, hC, h⟩ := OrdinaryV89.AffineCubeCounts.integer_collision_bound s
  refine ⟨C, hC, fun m hm => ?_⟩
  have hmReal : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hl, hu⟩ := cubeCount s m hm
  have hpow : 0 < (m : ℝ) ^ (s + 1) / (s + 1 : ℝ) ^ (s + 1) := by positivity
  have hc : 0 < ((ACubeDataSpec.cubesValue s m).card : ℝ) := hpow.trans_le hl
  have huReal : ((ACubeDataSpec.cubesValue s m).card : ℝ) ≤ (m : ℝ) ^ (s + 1) := by
    exact_mod_cast hu
  calc
    ((integerCollisions s m).card : ℝ) ≤ C / (m : ℝ) *
        ((ACubeDataSpec.cubesValue s m).card : ℝ) := (div_le_iff₀ hc).mp (h m hm)
    _ ≤ C / (m : ℝ) * (m : ℝ) ^ (s + 1) :=
      mul_le_mul_of_nonneg_left huReal (by positivity)
    _ = C * (m : ℝ) ^ s := by rw [pow_succ]; field_simp

private theorem blockIntegers (m : ℕ) : (blockInterval m).integers = Finset.Ico 0 (m : ℤ) := by
  simpa [OrdinaryV89.AffineCubeTransferSpec.translatedBlock, blockInterval] using
    OrdinaryV89.AffineCubeTransfer.translatedBlockIntegers 0 m

theorem blockPower : blockPowerStatement := by
  intro s m f hs
  exact intervalPower (blockInterval m) f hs

theorem blockNormLaws : blockNormLawsStatement := by
  intro s m hs
  obtain ⟨hlaws, hcongr, hzero⟩ := intervalNormLaws (blockInterval m) hs
  rw [blockIntegers] at hcongr hzero
  exact ⟨hlaws, hcongr, hzero⟩

theorem blockWordContinuous : blockWordContinuousStatement := by
  intro s m hs
  have h := intervalWordContinuous (blockInterval m) hs
  change Continuous (fun w : (↥(blockInterval m).integers → ℂ) =>
    ACubeDataSpec.blockGowersValue s m
      (fun n => if hn : n ∈ (blockInterval m).integers then w ⟨n, hn⟩ else 0)) at h
  rwa [blockIntegers] at h

theorem blockUnitPhase : blockUnitPhaseStatement := by
  intro s m f c hs hc
  exact intervalUnitPhase (blockInterval m) f c hs hc

theorem blockConstUnit : blockConstUnitStatement := by
  intro s m c hm hs hc
  apply intervalConstUnit (blockInterval m) c _ hs hc
  rw [blockIntegers]
  exact ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast hm⟩⟩

theorem blockMixed : blockMixedStatement := by
  intro s m f hs
  exact intervalMixed (blockInterval m) f hs

theorem blockCorner : blockCornerStatement := by
  intro s m f hs hf
  apply intervalCorner (blockInterval m) f hs
  simpa only [blockIntegers] using hf

end ArithmeticShiftLaws.ACubeFacts
