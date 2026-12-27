import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D04_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.OpenVectorKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TemperedVectorKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VectorOperators
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VectorTorus
import Batteries.Tactic.OpenPrivate

open TopologicalSpace P102.U4 JointAnalysis.AN07 ExpandedFA.PartIV.Periodic
open Specs.JointAnalysis.AN11.Schwartz
namespace JointAnalysis.AN11.D04_04
open D04_04Spec VectorOperatorsSpec
universe u

section
variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]
    {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

private theorem uniqueOperator (b : A →ₗ[ℂ] B →ₗ[ℂ] E) :
    (∃ L : A →L[ℂ] B →L[ℂ] E, ∀ f g, L f g = b f g) ↔
      ∃! L : A →L[ℂ] B →L[ℂ] E, ∀ f g, L f g = b f g := by
  refine ⟨?_, ExistsUnique.exists⟩
  rintro ⟨L,hL⟩
  exact ⟨L,hL,fun M hM => ContinuousLinearMap.ext fun f =>
    ContinuousLinearMap.ext fun g => (hM f g).trans (hL f g).symm⟩

private theorem assemble (T : A → B → C)
    (ev : ∀ K : C →L[ℂ] E, ∃ b : A →ₗ[ℂ] B →ₗ[ℂ] E,
      Separate b ∧ ∀ f g, b f g = K (T f g))
    (extend : ∀ b : A →ₗ[ℂ] B →ₗ[ℂ] E, Separate b →
      ∃! K : C →L[ℂ] E, ∀ f g, K (T f g) = b f g)
    (op : ∀ b : A →ₗ[ℂ] B →ₗ[ℂ] E, Separate b ↔
      ∃! L : A →L[ℂ] B →L[ℂ] E, ∀ f g, L f g = b f g) :
    Correspondence T E := by
  refine ⟨fun b => ⟨⟨extend b, ?_⟩, op b⟩, ?_, ?_⟩
  · rintro ⟨K,hK,_⟩
    obtain ⟨c,hc,he⟩ := ev K
    have : c = b := LinearMap.ext fun f => LinearMap.ext fun g =>
      (he f g).trans (hK f g)
    exact this ▸ hc
  · intro K
    obtain ⟨b,hb,he⟩ := ev K
    simp_rw [← he]
    exact (op b).mp hb
  · intro L
    let b : A →ₗ[ℂ] B →ₗ[ℂ] E :=
      { toFun := fun f => (L f).toLinearMap
        map_add' := fun f g => by rw [map_add]; rfl
        map_smul' := fun c f => by rw [map_smul]; rfl }
    exact extend b ((op b).mpr ((uniqueOperator b).mp ⟨L, fun _ _ => rfl⟩))

end

open private leftTensor
  rightTensor from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VectorTorus

theorem kernels : D04_04Spec.kernels.{u} := by
  intro E _ _ _ _ _ _ _ _ _ _ a b
  have : PolynormableSpace ℂ E :=
    (C02_01.converse ℂ E ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩).1.toPolynormableSpace
  refine ⟨?_, ?_, ?_⟩
  · intro X Y
    obtain ⟨T,ht,_,ev⟩ := VectorOperators.compactTensor.{u} X Y
    refine ⟨fun f g => T f g, ht, assemble _ (fun K => ev K) ?_
      (fun B => (VectorOperators.compactOperators X Y B).trans (uniqueOperator B))⟩
    intro B hB
    obtain ⟨K,hK,hu⟩ := OpenKernel.existence B hB.1 hB.2
    refine ⟨K, fun f g => hK f g _ (ht f g), fun L hL => hu L ?_⟩
    intro f g φ hφ
    have he : φ = T f g := TestFunction.ext fun z => (hφ z).trans (ht f g z).symm
    rw [he]
    exact hL f g
  · obtain ⟨T,ht,_,ev⟩ := VectorOperators.schwartzTensor.{u} a b
    refine ⟨fun f g => T f g, ht, assemble _ (fun K => ev K) ?_
      (fun B => (VectorOperators.schwartzOperators a b B).trans (uniqueOperator B))⟩
    intro B hB
    obtain ⟨K,hK,hu⟩ := temperedVectorKernel B hB.1 hB.2
    refine ⟨K, fun f g => hK f g _ (ht f g), fun L hL => hu L ?_⟩
    intro f g φ hφ
    have he : φ = T f g := SchwartzMap.ext fun z => (hφ z).trans (ht f g z).symm
    rw [he]
    exact hL f g
  · refine assemble _ ?_ (fun B => (VectorTorus.correspondence a b B).1.mp)
      (fun B => (VectorTorus.correspondence a b B).2)
    intro K
    let B : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] E :=
      { toFun := fun f => (K.comp (rightTensor f)).toLinearMap
        map_add' := fun f f' => LinearMap.ext fun g =>
          map_add (K.comp (leftTensor g)) f f'
        map_smul' := fun c f => LinearMap.ext fun g =>
          map_smul (K.comp (leftTensor g)) c f }
    exact ⟨B, ⟨fun g => (K.comp (leftTensor g)).continuous,
      fun f => (K.comp (rightTensor f)).continuous⟩, fun _ _ => rfl⟩

end JointAnalysis.AN11.D04_04
