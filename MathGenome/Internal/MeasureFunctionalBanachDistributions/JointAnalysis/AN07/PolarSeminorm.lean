import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.PolarSeminorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.DualDisk
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C06_01

namespace JointAnalysis.AN07.PolarSeminorm
open ExpandedFA.P1.Alaoglu.Spec
open scoped Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

theorem openPolar (p : Seminorm 𝕜 E) :
    polar 𝕜 {x | p x < 1} = dualDisk p := by
  ext f
  constructor
  · intro hf x
    by_contra! h
    obtain ⟨r, hr, hfr⟩ := exists_between h
    have hpos : 0 < r := lt_of_le_of_lt (by simp) hr
    have hn : ‖(r : 𝕜)⁻¹‖ = r⁻¹ := by
      rw [norm_inv, RCLike.norm_ofReal, abs_of_pos hpos]
    have hx : p ((r : 𝕜)⁻¹ • x) < 1 := by
      rw [map_smul_eq_mul, hn, inv_mul_lt_iff₀ hpos, mul_one]
      exact hr
    have hb := hf _ hx
    rw [map_smul, smul_eq_mul, norm_mul, hn, inv_mul_le_iff₀ hpos, mul_one] at hb
    exact hfr.not_ge hb
  · exact fun hf x hx => (hf x).trans (le_of_lt hx)

theorem closedPolar (p : Seminorm 𝕜 E) :
    polar 𝕜 {x | p x ≤ 1} = dualDisk p := by
  apply Set.Subset.antisymm
  · rw [← openPolar]
    exact fun _ hf x hx => hf x (show p x ≤ 1 from le_of_lt hx)
  · exact fun _ hf x hx => (hf x).trans hx

theorem diskConvex (p : Seminorm 𝕜 E) : AbsolutelyConvex 𝕜 (dualDisk p) := by
  constructor
  · rw [balanced_iff_smul_mem]
    intro a ha f hf x
    change ‖a * f x‖ ≤ p x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hf x)
  · intro f hf g hg a b ha hb hab x
    change ‖a • f x + b • g x‖ ≤ p x
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc
      _ ≤ a * p x + b * p x := add_le_add (mul_le_mul_of_nonneg_left (hf x) ha)
        (mul_le_mul_of_nonneg_left (hg x) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

theorem diskProperties : PolarSeminormSpec.diskProperties := by
  intro 𝕜 E _ _ _ _ _ _ _ hE p hp
  let := hE.1.1
  let := hE.1.2
  refine ⟨openPolar p, closedPolar p, ?_, ?_, diskConvex p, ?_, ?_⟩
  · intro f hf x hx
    exact norm_le_zero_iff.mp ((hf x).trans hx.le)
  · rw [← openPolar]
    apply C06_01.compactPolar 𝕜 E
    exact (isOpen_lt hp continuous_const).mem_nhds (by simp)
  · intro x
    simp
  · intro x
    obtain ⟨f, hfx, hf⟩ := C04_01.normingTest 𝕜 E p hp x
    refine ⟨?_, f, hf, hfx⟩
    apply IsGreatest.csSup_eq
    constructor
    · exact ⟨f, hf, by change ‖f x‖ = p x; rw [hfx, RCLike.norm_ofReal, abs_of_nonneg (by simp)]⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact hg x

end JointAnalysis.AN07.PolarSeminorm
