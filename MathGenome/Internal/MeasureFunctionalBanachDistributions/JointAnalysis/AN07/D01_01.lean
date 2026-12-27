import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_01

open ExpandedFA.P1 Filter
open scoped Pointwise Topology

namespace JointAnalysis.AN07

namespace D01_01
open D01_01Spec

abbrev barrel : setType := @IsBarrel
abbrev bornivorous : setType := @IsBornivorous
abbrev barrelled : spaceType := @IsBarrelled
abbrev bornological : spaceType := @IsBornological
abbrev infrabarrelled : spaceType := @IsInfrabarrelled
abbrev semiMontel : compactnessType := @IsSemiMontel
abbrev montel : spaceType := @IsMontel

end D01_01

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] {A B : Set E}

/-- A positive dilation witnessing absorption can be enlarged. -/
theorem AbsolutelyConvex.enlarge_dilate (hA : AbsolutelyConvex 𝕜 A)
    {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (h : B ⊆ t • A) : B ⊆ s • A := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h hx
  have hs := ht.trans_le hts
  have hz : (0 : E) ∈ A := by
    simpa using hA.1 (0 : 𝕜) (by simp) (Set.smul_mem_smul_set hy)
  refine ⟨(t / s) • y, hA.2.smul_mem_of_zero_mem hz hy
    ⟨div_nonneg ht.le hs.le, (div_le_one hs).2 hts⟩, ?_⟩
  change s • ((t / s) • y) = t • y
  rw [smul_smul, mul_div_cancel₀ _ hs.ne']

variable [TopologicalSpace E]

/-- Apply the bounded-set test to each singleton. -/
theorem IsBornivorous.absorbing (hA : IsBornivorous 𝕜 A) (hE : TVS 𝕜 E) :
    Absorbing A := by
  let := hE.2
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  intro x
  have hb : Bounded ({x} : Set E) := by
    intro U hU
    have lim : Tendsto (fun t : ℝ => t⁻¹ • x) atTop (𝓝 (0 : E)) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const x
    obtain ⟨s, hs⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℝ)).and (lim.eventually hU))
    refine ⟨s, (hs s le_rfl).1, fun t ht => Set.singleton_subset_iff.mpr ?_⟩
    exact ⟨t⁻¹ • x, (hs t ht).2, smul_inv_smul₀ (hs t ht).1.ne' x⟩
  obtain ⟨t, ht, h⟩ := hA.2 _ hb
  exact ⟨t, ht, h (Set.mem_singleton x)⟩

end JointAnalysis.AN07
