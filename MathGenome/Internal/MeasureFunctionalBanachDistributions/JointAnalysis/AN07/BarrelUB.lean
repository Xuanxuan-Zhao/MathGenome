import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BarrelUB
import Mathlib.Analysis.LocallyConvex.AbsConvex

open ExpandedFA.P1 Set
open scoped Topology Pointwise

namespace JointAnalysis.AN07.BarrelUB

theorem uniformBoundedness : BarrelUBSpec.UniformBoundedness := by
  intro 𝕜 E F ι _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF hB T hb V hV
  let := hF.1.1
  let := hF.1.2
  let := hF.2
  let : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  obtain ⟨C, ⟨hC, hc, _, hv⟩, hsub⟩ :=
    (nhds_hasBasis_absConvex_closed ℝ F).mem_iff.mp hV
  -- Impose every scalar rotation and contraction to ensure balance over 𝕜.
  let A := {x : E | ∀ i : ι, ∀ c : 𝕜, ‖c‖ ≤ 1 → c • T i x ∈ C}
  refine ⟨A, hB A ?_, ?_⟩
  · refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [A, ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun c => isClosed_iInter fun _ =>
        hc.preimage ((T i).continuous.const_smul c)
    · apply balanced_iff_smul_mem.mpr
      intro a ha x hx i c h
      rw [map_smul, smul_smul]
      exact hx i _ (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans h)
    · intro x hx y hy a b ha hb' hab i c h
      rw [map_add, (T i).map_smul_of_tower a, (T i).map_smul_of_tower b,
        smul_add, smul_comm c a, smul_comm c b]
      exact hv (hx i c h) (hy i c h) ha hb' hab
    · intro x
      obtain ⟨s, hs, hscale⟩ := hb x (balancedCore 𝕜 C) (balancedCore_mem_nhds_zero hC)
      refine ⟨s, hs, (mem_smul_set_iff_inv_smul_mem₀ hs.ne' A x).mpr ?_⟩
      intro i c h
      rw [(T i).map_smul_of_tower]
      have hi := (mem_smul_set_iff_inv_smul_mem₀ hs.ne' (balancedCore 𝕜 C) (T i x)).mp
        (hscale s le_rfl (mem_range_self i))
      exact balancedCore_subset C ((balancedCore.balanced C).smul_mem h hi)
  · rintro i _ ⟨x, hx, rfl⟩
    apply hsub
    simpa using hx i 1 (norm_one.le)

end JointAnalysis.AN07.BarrelUB
