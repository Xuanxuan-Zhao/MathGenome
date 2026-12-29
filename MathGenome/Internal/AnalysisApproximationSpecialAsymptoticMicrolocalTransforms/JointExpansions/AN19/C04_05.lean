import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelPairing
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SingularProjection
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionSupport

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelProduct
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperProjection
open TopologicalSpace JointAnalysis.AN07
open P102.U4 (SmoothCoefficient regularDistribution distributionMultiplier)
open scoped ContDiff
namespace JointExpansions.AN19.KernelAction
open KernelProduct ProperProjection KernelPairing
variable {n m : ℕ} {X : Opens (E n)} {Y : Opens (E m)}
set_option maxHeartbeats 800000

private lemma proper_subset {K w : DistributionSpace (productOpen X Y)}
    (hp : ProperOverFirst K) (hs : relativeSupport w ⊆ relativeSupport K) :
    ProperOverFirst w := by
  intro A hA hc
  have h := (hp A hA hc).inter_right
    (P102.U4.largestVanishing _ ℂ _ w).1.isClosed_compl
  convert h using 1
  symm
  ext z
  exact ⟨fun ⟨⟨hk,ha⟩,hz⟩ => ⟨⟨hk.1,hz⟩,ha⟩,
    fun ⟨hw,ha⟩ => ⟨⟨hs hw,ha⟩,hw.2⟩⟩

private lemma smooth_empty
    (f : SmoothCoefficient ℂ Y) : ∀ z η, (z,η) ∉ smoothWavefrontSet (regularDistribution Y f.val) := by
  intro z η h
  have hs := (JointAnalysis.AN11.singularProjection (regularDistribution Y f.val)) ▸
    (show z ∈ Prod.fst '' JointAnalysis.AN11.wavefrontSet
      (regularDistribution Y f.val) from ⟨(_,η),h,rfl⟩)
  exact False.elim (hs.2 ⟨Y,le_rfl,h.1,f,JointAnalysis.AN11.Submersion.regular_restrict
    le_rfl f.property.continuousOn f.property.continuousOn (fun _ _ => rfl)⟩)

private lemma smooth_product {K v w : DistributionSpace (productOpen X Y)}
    (f : SmoothCoefficient ℂ Y) (h : Graph K (regularDistribution Y f.val) v w) :
    ∃ g : SmoothCoefficient ℂ (productOpen X Y), g.val = f.val ∘ projY n m ∧
      w = distributionMultiplier g K := by
  have hm : Set.MapsTo (projY n m) (productOpen X Y) Y := fun _ hz => hz.2
  have hd : ContDiffOn ℝ ∞ (projY n m) (productOpen X Y) :=
    ((splitCoords n m).contDiff.snd).contDiffOn
  let g : SmoothCoefficient ℂ (productOpen X Y) := ⟨_, f.property.comp hd hm⟩
  obtain ⟨b,_,hu,hb,_⟩ := JointAnalysis.AN11.noncharacteristicPullback
    (projY n m) (regularDistribution Y f.val) hm hd
    (fun z _ η he => False.elim (smooth_empty f _ η he))
  have hv : v = regularDistribution (productOpen X Y) g.val :=
    (hu v h.1).trans (hb _ f.property rfl)
  refine ⟨g,rfl,ContinuousLinearMap.ext fun φ => ?_⟩
  exact JointAnalysis.AN11.hormanderProduct.2.2.2.2.1 v K w
    (JointAnalysis.AN11.hormanderProduct.2.2.2.1 K v w h.2) g hv φ

private lemma join_eq (x : E n) (y : E m) :
    (splitCoords n m).symm (x,y) = concat x y :=
  (splitCoords n m).injective (by rw [ContinuousLinearEquiv.apply_symm_apply, split_concat])

theorem kernelAction_conditional (construct : KernelProduct.Expected.construct)
    (push : ProperProjection.Expected.pushforward) : Expected.kernelAction := by
  intro n m X Y K hp
  suffices main : ∀ u : DistributionSpace Y, Exclusion K u →
      ∃ t, Acts K u t ∧ (∀ s, Acts K u s → s = t) ∧
        ∀ x ξ, (x, ξ) ∈ smoothWavefrontSet t →
          Transmitted K u x ξ ∨
          ∃ y ∈ relativeSupport u, (concat x y, concat ξ (0 : E m)) ∈ smoothWavefrontSet K by
    refine ⟨main, ?_, ?_⟩
    · intro hn u
      have he : Exclusion K u := by
        intro z η _ hk
        have hz : concat (splitCoords n m z).1 (splitCoords n m z).2 = z :=
          (splitCoords n m).injective (split_concat _ _)
        rw [← hz] at hk
        exact (hn _ _ _ _ hk).1 rfl
      obtain ⟨t,ha,hu,hw⟩ := main u he
      refine ⟨t,ha,hu,fun x ξ h => (hw x ξ h).resolve_right ?_⟩
      rintro ⟨y,_,hk⟩
      exact (hn _ _ _ _ hk).2 rfl
    · intro f
      obtain ⟨t,⟨v,w,hg,ht⟩,_⟩ := main (regularDistribution Y f.val)
        (fun _ η h => False.elim (smooth_empty f _ η h))
      obtain ⟨g,he,hw⟩ := smooth_product f hg
      exact ⟨g,he,t,⟨v,w,hg,ht⟩,hw ▸ ht⟩
  intro u he
  obtain ⟨v,w,hg,unique,_,_,_,_,hs,hw⟩ := construct K u he
  obtain ⟨t,ht,ut,wt⟩ := push w (proper_subset hp (fun _ h => (hs h).1))
  refine ⟨t,⟨v,w,hg,ht⟩,?_,?_⟩
  · rintro s ⟨v',w',hg',hs'⟩
    exact ut s ((unique v' w' hg').2 ▸ hs')
  intro x ξ h
  have hξ : ξ ≠ 0 := h.2.1
  obtain ⟨y,_,hy⟩ := wt x ξ h
  rw [join_eq, join_eq] at hy
  obtain ⟨_,a,η,ha,hu,hsum⟩ := hw _ _ hy
  have ea : a = concat ξ (-η) := by
    apply (splitCoords n m).injective
    have e := congrArg (splitCoords n m) hsum
    rw [map_add, split_concat, split_concat] at e
    rw [split_concat, eq_sub_of_add_eq e]
    simp
  rw [ea] at ha
  unfold projY at hu
  rw [split_concat] at hu
  rcases ha with hk | hz
  · rcases hu with hu | hu
    · exact Or.inl ⟨y,η,⟨hξ,hu.2.1,hk⟩,hu⟩
    · have e : η = 0 := hu.2
      rw [e, neg_zero] at hk
      exact Or.inr ⟨y,hu.1,hk⟩
  · have e : concat ξ (-η) = 0 := hz.2
    have ez := congrArg (splitCoords n m) e
    rw [split_concat, map_zero] at ez
    exact False.elim (hξ (congrArg Prod.fst ez))

end JointExpansions.AN19.KernelAction

theorem _root_.«JointExpansions».«AN19».«KernelAction».«kernelAction» : _root_.«JointExpansions».«AN19».«KernelAction».«Expected».«kernelAction» :=
  @_root_.«JointExpansions».«AN19».«KernelAction».«kernelAction_conditional» (@_root_.«JointExpansions».«AN19».«KernelProduct».«construct») (@_root_.«JointExpansions».«AN19».«ProperProjection».«pushforward»)
