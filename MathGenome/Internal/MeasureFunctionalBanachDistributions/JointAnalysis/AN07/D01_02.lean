import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BaireBarrels
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BarrelUB
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.BalancedBounded

open ExpandedFA.P1 Set Filter
open scoped Topology Pointwise

namespace JointAnalysis.AN07.D01_02
universe u v w z

theorem baire : D01_02Spec.baire.{u,v} := baireBarrelled

theorem uniformBoundedness : D01_02Spec.uniformBoundedness.{u,v,w,z} := BarrelUB.uniformBoundedness

theorem scalarConverse : D01_02Spec.scalarConverse.{u,v} := by
  intro 𝕜 E _ _ _ _ _ _ _ hE hequi A hA
  let := hE.1.1
  let := hE.1.2
  let := hE.2
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  obtain ⟨hclosed, ⟨hbal, hconv⟩, habs⟩ := hA
  let S : Set (E →L[𝕜] 𝕜) := {f | ∀ a ∈ A, ‖f a‖ ≤ 1}
  have hb (x : E) : Bounded ((fun f : E →L[𝕜] 𝕜 => f x) '' S) := by
    obtain ⟨t, ht, a, ha, rfl⟩ := habs x
    apply (bounded_iff_isVonNBounded _).mpr
    refine (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨t, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    change ‖f (t • a)‖ ≤ t
    rw [f.map_smul_of_tower, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le (hf a ha)
  obtain ⟨U, hU, hu⟩ := hequi S hb (Metric.closedBall 0 1)
    (Metric.closedBall_mem_nhds _ zero_lt_one)
  apply mem_of_superset hU
  intro x hx
  by_contra hout
  -- Separate directly in the given topology and normalize into the polar.
  obtain ⟨f, c, hf, hfx⟩ := RCLike.geometric_hahn_banach_closed_point
    (𝕜 := 𝕜) hconv hclosed hout
  have hc : 0 < c := by
    obtain ⟨_, _, a, ha, _⟩ := habs 0
    simpa using hf 0 (hbal.zero_mem ⟨a, ha⟩)
  have hn := GeneralBipolar.norm_le_of_re_le_on_balanced hbal f.toLinearMap hc.le
    (fun a ha => (hf a ha).le)
  let g : E →L[𝕜] 𝕜 := (c : 𝕜)⁻¹ • f
  have test (z : E) : ‖g z‖ ≤ 1 ↔ ‖f z‖ ≤ c := by
    change ‖(c : 𝕜)⁻¹ * f z‖ ≤ 1 ↔ _
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc, inv_mul_le_iff₀ hc, mul_one]
  have hg : g ∈ S := fun a ha => (test a).mpr (hn a ha)
  have hxg : ‖g x‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu g hg (mem_image_of_mem g hx)
  exact hfx.not_ge ((RCLike.re_le_norm _).trans ((test x).mp hxg))

end JointAnalysis.AN07.D01_02
