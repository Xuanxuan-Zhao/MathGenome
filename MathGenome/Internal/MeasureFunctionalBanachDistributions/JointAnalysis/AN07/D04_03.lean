import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.DistinctDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.WeakToStrong
import Batteries.Tactic.OpenPrivate

open TopologicalSpace Topology Filter P102.U4 Bornology

namespace JointAnalysis.AN07.D04_03
open private scalarContinuous from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestStages

theorem distinct : Spec.Distinct := by
  intro d 𝕜 _ Ω hd hΩ heq
  obtain ⟨B, _, _, hs, hw⟩ := DistinctDual.separatingBall d 𝕜 Ω hd hΩ
  have hc : Continuous (fun u : WeakDual 𝕜 (TestSpace 𝕜 Ω) => u.toStrongDual) :=
    continuous_iff_le_induced.mpr heq.le
  exact hw (hc.continuousAt.preimage_mem_nhds hs)

theorem sameLimits : Spec.SameLimits := by
  intro d 𝕜 _ Ω u v
  let _ := scalarContinuous 𝕜 Ω
  constructor
  · intro h
    have hp : ∀ φ : TestSpace 𝕜 Ω, Tendsto (fun j => u j φ) atTop (𝓝 (v φ)) :=
      fun φ => ((WeakDual.eval_continuous (𝕜 := 𝕜) φ).tendsto _).comp h
    apply (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn
      (σ := RingHom.id 𝕜) (F := 𝕜) {A : Set (TestSpace 𝕜 Ω) | IsVonNBounded 𝕜 A}
      (a := u) (a₀ := v) (p := atTop)).mpr
    intro A hA
    exact WeakToStrong.uniformOnBounded d 𝕜 Ω u v hp A
      ((BoundedSets.bounded_iff_isVonNBounded 𝕜 A).mpr hA)
  · intro h
    obtain ⟨_, _, _, _, hc⟩ := D04_01.topologies 𝕜 (TestSpace 𝕜 Ω)
    exact (hc.tendsto v).comp h

end JointAnalysis.AN07.D04_03
