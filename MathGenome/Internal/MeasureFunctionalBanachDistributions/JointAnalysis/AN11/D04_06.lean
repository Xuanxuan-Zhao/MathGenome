import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D04_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.LCSCompletion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TestTensor
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D04_04

open scoped TensorProduct
open UniformSpace TopologicalSpace P102.U4 JointAnalysis.AN07 ExpandedFA.P1
open Specs.JointAnalysis.AN11.Schwartz
namespace JointAnalysis.AN11.D04_06
open TestTensorSpec VectorOperatorsSpec D04_06Spec

private theorem separate_of_joint {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [AddCommGroup C] [Module ℂ C] [TopologicalSpace C]
    {T : A →ₗ[ℂ] B →ₗ[ℂ] C}
    (h : Continuous (fun z : A × B => T z.1 z.2)) : Separate T :=
  ⟨fun _ => h.comp (continuous_id.prodMk continuous_const),
   fun _ => h.comp (continuous_const.prodMk continuous_id)⟩

-- Extend the product map and represent the completed elementary tensor by a kernel.
private theorem identify {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [Module ℝ A] [IsScalarTower ℝ ℂ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [AddCommGroup C] [Module ℂ C] [Module ℝ C] [IsScalarTower ℝ ℂ C]
    [UniformSpace C] [IsUniformAddGroup C] [ContinuousSMul ℂ C]
    [T2Space C] [LocallyConvexSpace ℝ C] [CompleteSpace C]
    [TopologicalSpace (A ⊗[ℂ] B)] [T2Space (A ⊗[ℂ] B)]
    (hl : LCS ℂ (A ⊗[ℂ] B)) (hm : Separate (TensorProduct.mk ℂ A B))
    (T : A →ₗ[ℂ] B →ₗ[ℂ] C) (hs : Separate T) (hc : Continuous (TensorProduct.lift T))
    (hk : ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
      [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
      [T2Space E] [LocallyConvexSpace ℝ E] [CompleteSpace E],
      D04_04Spec.Correspondence (fun f g => T f g) E) :
    Canonical (fun f g => T f g) := by
  obtain ⟨⟨ha,hmul⟩,hlc⟩ := hl
  refine ⟨ha, hmul, ?_⟩
  let := IsTopologicalAddGroup.rightUniformSpace (A ⊗[ℂ] B)
  let : IsUniformAddGroup (A ⊗[ℂ] B) := isUniformAddGroup_of_addCommGroup
  let := uniformContinuousConstSMul_of_continuousConstSMul ℂ (A ⊗[ℂ] B)
  have := (LCSCompletion.construction ℂ (A ⊗[ℂ] B)).2.2.2.1
  obtain ⟨ur, tower, convex⟩ := LCSCompletion.convexity ℂ (A ⊗[ℂ] B)
  let i : (A ⊗[ℂ] B) →L[ℂ] Completion (A ⊗[ℂ] B) := Completion.toComplL
  let β := (TensorProduct.mk ℂ A B).compr₂ i.toLinearMap
  have hb : Separate β :=
    ⟨fun g => i.continuous.comp (hm.1 g), fun f => i.continuous.comp (hm.2 f)⟩
  obtain ⟨G,hG,_⟩ := ((hk (Completion (A ⊗[ℂ] B))).1 β).1.mp hb
  let L : (A ⊗[ℂ] B) →L[ℂ] C := ⟨TensorProduct.lift T,hc⟩
  obtain ⟨F,hF,_⟩ := LCSCompletion.extension ℂ _ _ L
  have hf (f : A) (g : B) : F ↑(f ⊗ₜ[ℂ] g) = T f g :=
    (hF _).trans (TensorProduct.lift.tmul f g)
  have left : Function.LeftInverse G F := by
    intro x
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (G.continuous.comp F.continuous) continuous_id
    | ih x =>
      change G (F (i x)) = i x
      induction x using TensorProduct.inductionOn with
      | tmul f g =>
        change G (F ↑(f ⊗ₜ[ℂ] g)) = β f g
        rw [hf, hG]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have right : Function.RightInverse G F := by
    have he : F.comp G = ContinuousLinearMap.id ℂ C :=
      (((hk C).1 T).1.mp hs).unique (fun f g => by
        change F (G (T f g)) = T f g
        rw [hG]
        exact hf f g) (fun _ _ => rfl)
    exact fun x => DFunLike.congr_fun he x
  exact ⟨ContinuousLinearEquiv.equivOfInverse F G left right, hf⟩

theorem compact : D04_06Spec.compact := by
  intro a b X Y
  let t := iotaTopology (P102.U4.TestSpace ℂ X) (P102.U4.TestSpace ℂ Y)
  obtain ⟨law, h₂, T, hT, hs, hc, _⟩ := TestTensor.compact.{0} X Y
  have := D02_08.completeness _ ℂ (productOpen X Y)
  refine ⟨fun f g => T f g, hT, identify law.1 law.2.1 T hs hc ?_⟩
  intro E _ _ _ _ _ _ _ _ _ _
  obtain ⟨U, hU, hk⟩ := (D04_04.kernels (E := E) a b).1 X Y
  have hu : U = fun f g => T f g := by
    funext f g
    exact TestFunction.ext fun z => (hU f g z).trans (hT f g z).symm
  exact hu ▸ hk

theorem schwartz : D04_06Spec.schwartz := by
  intro a b
  let t := piTopology (SpaceValue a) (SpaceValue b)
  obtain ⟨law, h₂, T, hT, hs, hc, _⟩ := TestTensor.schwartz.{0} a b
  have := (Schwartz.frechet (a+b)).2.2.2.2
  refine ⟨fun f g => T f g, hT, identify law.1
    (separate_of_joint law.2.1) T (separate_of_joint hs) hc ?_⟩
  intro E _ _ _ _ _ _ _ _ _ _
  obtain ⟨U, hU, hk⟩ := (D04_04.kernels (E := E) a b).2.1
  have hu : U = fun f g => T f g := by
    funext f g
    exact SchwartzMap.ext fun z => (hU f g z).trans (hT f g z).symm
  exact hu ▸ hk

end JointAnalysis.AN11.D04_06
