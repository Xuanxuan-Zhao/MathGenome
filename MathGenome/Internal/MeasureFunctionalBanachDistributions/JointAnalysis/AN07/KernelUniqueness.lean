import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.KernelUniqueness
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_07

open TopologicalSpace P102.U4 Filter
open scoped Topology
namespace JointAnalysis.AN07

theorem kernelUniqueness : Expected.kernelUniqueness := by
  intro a b U V K L hprod
  have hspan : productSpan U V ≤ LinearMap.ker (K - L).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro h ⟨f, g, he⟩
    exact sub_eq_zero.mpr (hprod f g h he)
  apply ContinuousLinearMap.ext
  intro h
  obtain ⟨M, hM, x, s, hx, hs, ht⟩ := productApproximation a b U V h
  rw [← hx]
  have ht' := ((stageInclusion ℂ hM).continuous.tendsto x).comp ht
  have he : ∀ n, K (stageInclusion ℂ hM (s n)) = L (stageInclusion ℂ hM (s n)) :=
    fun n => sub_eq_zero.mp (hspan (hs n))
  exact tendsto_nhds_unique
    (((K.continuous.tendsto _).comp ht').congr he)
    ((L.continuous.tendsto _).comp ht')

private theorem extend_apply {d : ℕ} {U W : Opens (Space d)} (hw : W ≤ U)
    (f : TestSpace ℂ W) (x : Space d) : zeroExtension ℂ hw f x = f x := by
  simp [JointAnalysis.AN07.zeroExtension, P102.U4.zeroExtension, hw]

theorem kernelRestriction : Expected.kernelRestriction := by
  intro a b U U' V V' hu hv K L hprod
  have hi : productOpen U' V' ≤ productOpen U V := fun _ hz => ⟨hu hz.1, hv hz.2⟩
  apply kernelUniqueness a b U' V'
  intro f g h he
  apply hprod f g (zeroExtension ℂ hi h) h _ he
  intro z
  simp only [extend_apply, he]

end JointAnalysis.AN07
