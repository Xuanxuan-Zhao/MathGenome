import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CutoffComplement
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_04

open TopologicalSpace MeasureTheory
namespace JointExpansions.AN19.CutoffComplement

theorem complement (n : ℕ) (U : Opens (E n)) (K : Kernel U) (a : Sym n)
    (hp : ProperlySupported K) (ha : HasLeftSymbol 0 K a) :
    ∃ P : Kernel U, ProperlySupported P ∧ HasLeftSymbol 0 P (1 - a) ∧
      ∀ u φ : TestSpace U, kernelAction P u φ + kernelAction K u φ = testPairing u φ := by
  have oneSym : IsSymbol U 0 (1 : Sym n) := Commutator.constSym U.isOpen 1
  have amp := KernelLimit.leftAmplitude oneSym
  obtain ⟨J,hJ⟩ := (KernelLimit.distributionLimit amp).exists
  have act (u v : TestSpace U) : kernelAction J u v = testPairing u v := by
    rw [KernelLimit.agreement oneSym hJ u v]
    have inv : Op 1 u = ⇑u := by
      funext x
      simp only [Op, Pi.one_apply, one_mul]
      exact congrFun (FourierScale.schwartz (n := n)
        (u.hasCompactSupport.toSchwartzMap u.contDiff)).2.2.1 x
    rw [inv]
  have ctrl : Composition.Controlled (ContinuousLinearMap.id ℂ (TestSpace U)) :=
    fun C hu hc => ⟨C,hu,hc,fun _ h => h⟩
  have propJ : ProperlySupported J := by
    refine Composition.proper_of_actions ctrl ctrl act ?_
    intro u v
    rw [act]
    change testPairing u v = testPairing v u
    unfold testPairing
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm (u x) (v x))
  refine ⟨J - K, Commutator.properSub propJ hp, ?_, ?_⟩
  · obtain ⟨hs,A,hA,k,hk,ek⟩ := ha
    refine ⟨Commutator.subSym oneSym hs, J - A,
      AmplitudeReduction.kernel_sub amp (KernelLimit.leftAmplitude hs) hJ hA,
      -k,hk.neg,?_⟩
    intro φ
    rw [show J - K - (J - A) = -(K - A) by abel,
      ContinuousLinearMap.neg_apply, ek]
    simp only [kernelPairing, Pi.neg_apply, neg_mul, integral_neg]
  · intro u v
    unfold kernelAction
    rw [ContinuousLinearMap.sub_apply, sub_add_cancel]
    exact act u v

end JointExpansions.AN19.CutoffComplement
