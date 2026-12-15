import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeTransfer
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubesDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

open LocalUniformity (CubeVertex ShortInterval)
open LocalUniformity.CubeSpec
open LocalUniformity.BoxSpec (cyclicExtend)

namespace OrdinaryV89.AffineCubeTransfer

open AffineCubeTransferSpec

noncomputable section

abbrev translatedBlock := AffineCubeTransferSpec.translatedBlock

theorem translatedBlockIntegers : translatedBlockIntegersStatement := by
  intro a m
  ext n
  rw [LocalUniformity.mem_integers, Finset.mem_Ico]
  change ((a : ℝ) - 1 < (n : ℝ) ∧ (n : ℝ) ≤ (a : ℝ) - 1 + (m : ℝ)) ↔ _
  have hleft : (a : ℝ) - 1 < (n : ℝ) ↔ a - 1 < n := by exact_mod_cast Iff.rfl
  have hright : (n : ℝ) ≤ (a : ℝ) - 1 + (m : ℝ) ↔ n ≤ a - 1 + (m : ℤ) := by
    exact_mod_cast Iff.rfl
  rw [hleft, hright]
  omega

theorem translatedBlockCard : translatedBlockCardStatement := by
  intro a m
  rw [translatedBlockIntegers, Int.card_Ico]
  have h : a + (m : ℤ) - a = (m : ℤ) := by omega
  rw [h, Int.toNat_natCast]

theorem translatedCubes : translatedCubesStatement := by
  intro s a m
  ext ⟨x, h⟩
  rw [LocalUniformity.Cube.mem_intervalCubes, Finset.mem_map]
  constructor
  · intro hx
    refine ⟨(x - a, h), mem_cubes.mpr (fun ω => ?_), ?_⟩
    · have hv := hx ω
      rw [translatedBlockIntegers, Finset.mem_Ico] at hv
      dsimp [position] at hv
      omega
    · change (a + (x - a), h) = (x, h)
      exact Prod.ext (by omega) rfl
  · rintro ⟨⟨y, k⟩, hy, he⟩ ω
    change (a + y, k) = (x, h) at he
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    rw [translatedBlockIntegers, Finset.mem_Ico]
    have hv := mem_cubes.mp hy ω
    dsimp [position]
    omega

theorem translatedCubeMean : translatedCubeMeanStatement := by
  intro s a m f
  unfold intervalCubeMean LocalUniformity.finiteAverage
  rw [translatedCubes]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_map, Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  change cornerProduct f (a + c.1) c.2 =
    cornerProduct (fun ω i => f ω (a + i)) c.1 c.2
  simp [cornerProduct, position, add_assoc]

theorem intervalCubeLift : intervalCubeLiftStatement :=
  LocalUniformity.Box.intervalCube_lift

theorem intervalCubeTransfer : intervalCubeTransferStatement :=
  LocalUniformity.Box.intervalCube_transfer

theorem supportedCubeTransfer : supportedCubeTransferStatement := by
  intro s M _ I S f hS hM
  have he (ω : CubeVertex s) :
      cyclicExtend M (S ω) (f ω) =
        cyclicExtend M I.integers (fun i => if i ∈ S ω then f ω i else 0) := by
    funext y
    unfold cyclicExtend
    rw [← Finset.sum_subset (hS ω) (by
      intro i _ hi
      simp [hi])]
    exact Finset.sum_congr rfl (fun i hi => by simp [hi])
  simp_rw [he]
  exact intervalCubeTransfer I _ hM

theorem intervalGowersTransfer : intervalGowersTransferStatement := by
  intro s M _ I f hs hM
  unfold groupGowers intervalGowers
  rw [intervalCubeTransfer I (fun _ : CubeVertex s => f) hM]
  let c : ℝ := ((intervalCubes s I).card : ℝ) / (M : ℝ) ^ (s + 1)
  have hc : (c : ℂ) = ((intervalCubes s I).card : ℂ) / (M : ℂ) ^ (s + 1) := by
    simp [c]
  rw [← hc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact Real.mul_rpow (by dsimp [c]; positivity) (LocalUniformity.Box.intervalCube_nonneg I f hs).2

end

end OrdinaryV89.AffineCubeTransfer
