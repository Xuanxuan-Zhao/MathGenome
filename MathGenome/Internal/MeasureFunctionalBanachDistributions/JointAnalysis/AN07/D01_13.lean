import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_13
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D01_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.HSLink
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.HSCompose
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearCofinal

open scoped lp
namespace JointAnalysis.AN07.D01_13
open TensorTopologySpec Links
universe w u v

private theorem compose {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [nx : NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [ny : NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [nz : NormedSpace 𝕜 Z] [CompleteSpace Z]
    (B : X →L[𝕜] Y) (A : Y →L[𝕜] Z)
    (t : InnerProductSpace 𝕜 Z) (ht : t.toNormedSpace = nz)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : HSLink.Spec.Bound.{_,_,_,0} A a)
    (hB : HSLink.Spec.Bound.{_,_,_,0} B b) : IsNuclearMap (A.comp B) := by
  obtain ⟨ty,hy,hA⟩ := hA
  obtain ⟨tx,hx,hB⟩ := hB
  subst nx
  subst ny
  subst nz
  let := tx
  let := ty
  let := t
  obtain ⟨φ,y,h,_⟩ := HSCompose.nuclearComposition B A a b ha.le hb.le
    (fun _ e he => hB e he Finset.univ) (fun _ e he => hA e he Finset.univ)
  exact ⟨φ,y,h⟩

section
variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E]

private theorem of_l1
    (he : topology true 𝕜 E ℓ¹(ℕ, 𝕜) = topology false 𝕜 E ℓ¹(ℕ, 𝕜)) :
    D01_10.Spec.NuclearSpaceValue 𝕜 E := by
  apply NuclearCofinal.cofinal {p : Seminorm 𝕜 E | HilbertGauges.Spec.HilbertianValue p}
    (fun _ hp => hp.1) (HilbertCofinal.cofinal he)
  intro p hp
  obtain ⟨H,T,hT,hs⟩ := HSLink.existence.{0,u,v} he
  obtain ⟨q,hq,h,a,ha,hA⟩ := hs p hp
  obtain ⟨r,hr,k,b,hb,hB⟩ := hs q hq
  refine ⟨r,hr.1,h.trans k,(NuclearCofinal.link_iff _).mpr ?_⟩
  obtain ⟨form,hform⟩ := hp.2
  obtain ⟨_,_,_,t,ht,_⟩ := HilbertGauges.descent p form hform (H p)
  have hn := compose (T k) (T h) t ht ha hb hA hB
  have e : (T h).comp (T k) = J (h.trans k) := by
    apply J_unique
    intro x
    exact (congrArg (T h) (hT k x)).trans (hT h x)
  rw [← e]
  exact hn

private theorem all_lcs (hn : D01_10.Spec.NuclearSpaceValue 𝕜 E) :
    Spec.AllLCS.{w,u,v} 𝕜 E := by
  intro F _ _ _ _ _ _ _ _ _
  obtain ⟨e,h,_⟩ := D01_11.identification 𝕜 E F hn
  apply le_antisymm
  · apply continuous_id_iff_le.mp
    exact e.continuous.congr h
  · apply continuous_id_iff_le.mp
    apply e.symm.continuous.congr
    intro x
    exact e.symm_apply_eq.mpr (h x).symm

end

private theorem banach {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (h : Spec.AllLCS.{w,u,v} 𝕜 E) :
    Spec.AllBanach.{w,u,v} 𝕜 E := by
  intro F _ _ _
  let := NormedSpace.restrictScalars ℝ 𝕜 F
  let := IsScalarTower.restrictScalars ℝ 𝕜 F
  exact h F

theorem test : Spec.Test := by
  intro 𝕜 E _ _ _ _ _ _ _ _ _ _
  exact ⟨⟨fun h => ⟨all_lcs h, all_lcs h⟩, fun h => of_l1 (banach h.1 ℓ¹(ℕ, 𝕜))⟩,
    ⟨fun h => ⟨banach (all_lcs h), banach (all_lcs h)⟩, fun h => of_l1 (h.1 ℓ¹(ℕ, 𝕜))⟩,
    ⟨fun h => banach (all_lcs h) ℓ¹(ℕ, 𝕜), of_l1⟩⟩

end JointAnalysis.AN07.D01_13
