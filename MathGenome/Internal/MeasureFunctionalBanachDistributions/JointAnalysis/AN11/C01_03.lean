import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C01_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.WeakToStrong

open TopologicalSpace Topology Filter P102.U4

namespace JointAnalysis.AN11.C01_03

theorem weak : Spec.Weak := by
  intro d U ι l u v
  exact tendsto_iff_forall_eval_tendsto_topDualPairing
    (f := fun i => StrongDual.toWeakDual (u i)) (x := StrongDual.toWeakDual v) (l := l)

theorem strong : Spec.Strong := by
  intro d U ι l u v
  simp_rw [AN07.BoundedSets.bounded_iff_isVonNBounded ℂ]
  exact UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn (RingHom.id ℂ) ℂ
    {A : Set (TestSpace ℂ U) | Bornology.IsVonNBounded ℂ A} (a := u) (a₀ := v) (p := l)

theorem transpose : Spec.Transpose := by
  intro d e U V T
  exact AN07.D04_01.transpose ℂ _ _ T

theorem sequence : Spec.Sequence := by
  intro d U u v h
  exact (strong d U atTop u v).mpr
    (AN07.WeakToStrong.uniformOnBounded d ℂ U u v ((weak d U atTop u v).mp h))

end JointAnalysis.AN11.C01_03
