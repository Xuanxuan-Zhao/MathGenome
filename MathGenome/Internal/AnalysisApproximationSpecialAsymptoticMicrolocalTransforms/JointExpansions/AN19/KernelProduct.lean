import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelPairing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.KernelProduct
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_03

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProductTransport
noncomputable section
open TopologicalSpace MeasureTheory Set
open JointAnalysis.AN07 (productOpen splitCoords)
open JointAnalysis.AN11
open JointExpansions.AN19.KernelPairing (split_concat)
open JointAnalysis.AN11.Expected (IsPullbackLimit ProductLimit wavefrontSetZeroValue)
open P102.U4 (SmoothChart SmoothCoefficient distributionMultiplier restrictDistribution regularDistribution)
open scoped ContDiff RealInnerProductSpace
namespace JointExpansions.AN19.KernelProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {n m : ℕ} {U : Opens (E n)} {V : Opens (E m)}

private def swapSplit (n m : ℕ) : E (n+m) ≃L[ℝ] E m × E n :=
  (splitCoords n m).trans (ContinuousLinearEquiv.prodComm ℝ _ _)

private lemma inner_split (x y : E (n+m)) :
    ⟪x,y⟫ = ⟪(splitCoords n m x).1,(splitCoords n m y).1⟫ +
      ⟪(splitCoords n m x).2,(splitCoords n m y).2⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Fin.sum_univ_add]
  rfl

private lemma volume_swap (n m : ℕ) : MeasurePreserving (swapSplit n m) := by
  let A := WithLp.prodContinuousLinearEquiv 2 ℝ (E m) (E n)
  let B := ((swapSplit n m).trans A.symm).toLinearEquiv.isometryOfInner
    (fun x y => by rw [inner_split (n := n) (m := m), add_comm (_ : ℝ)]; rfl)
  exact (WithLp.volume_preserving_ofLp _ _).comp B.measurePreserving

private def P (n m : ℕ) : E (n+m) →L[ℝ] E m :=
  (ContinuousLinearMap.snd ℝ (E n) (E m)).comp (splitCoords n m).toContinuousLinearMap


private lemma deriv (z : E (n+m)) : fderiv ℝ (projY n m) z = P n m :=
  (P n m).fderiv

private lemma adj (y : E m) :
    (P n m).adjoint y = concat (0 : E n) y := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, inner_split (n := n) (m := m), split_concat,
    inner_zero_left, zero_add]
  rfl

private lemma surj (z : E (n+m)) : Function.Surjective (fderiv ℝ (projY n m) z) := by
  rw [deriv]
  intro y
  exact ⟨concat (0 : E n) y, congrArg Prod.snd (split_concat 0 y)⟩

private lemma maps : MapsTo (projY n m) (productOpen U V) V := fun _ h => h.2

private lemma pull (u : DistributionSpace V) (U : Opens (E n)) :
    ∃ v : DistributionSpace (productOpen U V), IsPullbackLimit (projY n m) u v ∧
      (∀ v', IsPullbackLimit (projY n m) u v' → v' = v) ∧
      (∀ T : Submersion.Operator (productOpen U V) V,
        Submersion.Extends _ _ (projY n m) T → v = T u) ∧
      ∀ z ζ, (z,ζ) ∈ smoothWavefrontSet v →
        ∃ η, (projY n m z,η) ∈ smoothWavefrontSet u ∧ concat (0 : E n) η = ζ := by
  have hn : ∀ z ∈ productOpen U V, ∀ η, (projY n m z,η) ∈ smoothWavefrontSet u →
      (fderiv ℝ (projY n m) z).adjoint η ≠ 0 := by
    intro z _ η h
    rw [deriv, adj]
    intro he
    have hh := split_concat (0 : E n) η
    rw [he, map_zero] at hh
    exact h.2.1 (congrArg Prod.snd hh.symm)
  obtain ⟨v,h,huniq,_,hs,hw⟩ := noncharacteristicPullback (projY n m) u
    (maps (U := U)) (P n m).contDiff.contDiffOn hn
  refine ⟨v,h,huniq,hs (fun z _ => surj z),?_⟩
  intro z ζ hz
  obtain ⟨η,hη,e⟩ := hw z ζ hz
  rw [deriv, adj] at e
  exact ⟨η,hη,e⟩

theorem construct_conditional : Expected.construct := by
  intro n m U V K u hex
  obtain ⟨v,hv,hu,hs,hw⟩ := pull u U
  obtain ⟨T,A,ht,_,ha,he⟩ := Submersion.projections _ _ _ (swapSplit n m)
    (volume_swap n m) (productOpen U V) V maps
  have ev : v = u.comp A := (hs T ht).trans (he u)
  have supp : relativeSupport v = (productOpen U V : Set _) ∩
      projY n m ⁻¹' relativeSupport u := by
    rw [ev]
    exact PullbackCharts.projectionSupport _ _ _ (swapSplit n m) _ _ maps A ha u
  have hc : ProductTransport.Compatible K v := by
    intro z ξ hk hn
    obtain ⟨η,hη,e⟩ := hw z (-ξ) hn
    apply hex z η hη
    have eq : concat (0 : E n) (-η) = ξ := by
      apply (splitCoords n m).injective
      rw [split_concat, ← neg_neg ξ, ← e, map_neg, split_concat]
      simp
    rwa [eq]
  obtain ⟨w,hp,hq,hr,hd⟩ := hormanderProduct.1 K v hc
  refine ⟨v,w,⟨hv,hp⟩,?_,?_,supp,hw,hc,?_,?_⟩
  · rintro v' w' ⟨h1,h2⟩
    obtain rfl := hu v' h1
    exact ⟨rfl,hq _ h2⟩
  · intro φ
    refine ⟨A φ,fun y => ?_,by rw [ev]; rfl⟩
    rw [ha φ y]
    apply integral_congr_ae
    filter_upwards with x
    apply congrArg φ
    exact (swapSplit n m).symm_apply_eq.mpr (congrArg Prod.swap (split_concat x y).symm)
  · intro z hz
    have h : z ∈ relativeSupport v := (hr hz).2
    rw [supp] at h
    exact ⟨(hr hz).1,h.2⟩
  · intro z ζ hz
    obtain ⟨hn,ξ,θ,hξ,hθ,e⟩ := hd z ζ hz
    refine ⟨hn,?_⟩
    rcases hθ with h|⟨h,h0⟩
    · obtain ⟨η,hη,rfl⟩ := hw _ _ h
      exact ⟨ξ,η,hξ,Or.inl hη,e⟩
    · change z ∈ relativeSupport v at h
      rw [supp] at h
      have eq : concat (0 : E n) (0 : E m) = θ := by
        change θ = 0 at h0
        apply (splitCoords n m).injective
        rw [split_concat,h0,map_zero]
        rfl
      exact ⟨ξ,0,hξ,Or.inr ⟨h.2,rfl⟩,by rwa [eq]⟩

private lemma wf_sub {d : ℕ} {D H : Opens (E d)} (i : H ≤ D)
    (u : DistributionSpace D) :
    smoothWavefrontSet (restrictDistribution i u) ⊆ smoothWavefrontSet u := by
  have hn : ∀ x ∈ H, ∀ η, (id x,η) ∈ smoothWavefrontSet u →
      (fderiv ℝ (id : E d → E d) x).adjoint η ≠ 0 := by
    intro x _ η h
    simpa using h.2.1
  obtain ⟨v,_,_,_,hs,hw⟩ := noncharacteristicPullback (U := H) id u (fun _ h => i h)
    contDiffOn_id hn
  have hT : Submersion.Extends H D id (Submersion.transpose (P102.U4.zeroExtension ℂ i)) := by
    apply Submersion.transpose_extends
    intro f hf
    exact Submersion.regular_restrict i hf.continuousOn (hf.continuousOn.mono i) (fun _ _ => rfl)
  have e : v = restrictDistribution i u :=
    hs (by intro x _; simp [Function.Surjective]) _ hT
  rw [← e]
  rintro ⟨x,ξ⟩ h
  obtain ⟨η,hη,he⟩ := hw x ξ h
  have eq : η = ξ := by simpa using he
  exact eq ▸ hη

private lemma localPull {W : Opens (E (n+m))} {B : Opens (E m)}
    (i : W ≤ productOpen U V) (j : B ≤ V) (h : MapsTo (projY n m) W B)
    (u : DistributionSpace V) (v : DistributionSpace (productOpen U V))
    (hv : IsPullbackLimit (projY n m) u v) :
    ∃ A : TestSpace W →L[ℂ] TestSpace B,
      Submersion.Extends W B (projY n m) (Submersion.transpose A) ∧
      restrictDistribution i v = (restrictDistribution j u).comp A := by
  obtain ⟨v₀,_,hu,hs,_⟩ := pull u U
  obtain ⟨T,C,ht,_,hc,he⟩ := Submersion.projections _ _ _ (swapSplit n m)
    (volume_swap n m) (productOpen U V) V maps
  obtain ⟨A,ha,_⟩ := PullbackCharts.projection _ _ _ (swapSplit n m) W B h
  refine ⟨A,Submersion.transpose_extends A
    (PullbackCharts.projectionRegular _ _ _ _ (volume_swap n m) W B h A ha),?_⟩
  rw [hu v hv, hs T ht, he u]
  apply ContinuousLinearMap.ext
  intro φ
  change u (C (P102.U4.zeroExtension ℂ i φ)) = u (P102.U4.zeroExtension ℂ j (A φ))
  apply congrArg u
  ext y
  rw [hc, (P102.U4.zeroExtensionProperties _ ℂ _ _ j (A φ)).1, ha]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    (P102.U4.zeroExtensionProperties _ ℂ _ _ i φ).1 _)

private lemma commute {W W' : Opens (E (n+m))} {B B' : Opens (E m)}
    (F : SmoothChart W W') (G : SmoothChart B B')
    (h : MapsTo (projY n m) W B) (h' : MapsTo (projY n m) W' B')
    (e : ∀ z ∈ W', projY n m (F.toFun z) = G.toFun (projY n m z))
    (A : TestSpace W →L[ℂ] TestSpace B) (A' : TestSpace W' →L[ℂ] TestSpace B')
    (ha : Submersion.Extends W B (projY n m) (Submersion.transpose A))
    (ha' : Submersion.Extends W' B' (projY n m) (Submersion.transpose A'))
    (u : DistributionSpace B) :
    (u.comp G.testTransport).comp A' = (u.comp A).comp F.testTransport := by
  have l : Submersion.Extends W' B (G.toFun ∘ projY n m)
      (Submersion.transpose (G.testTransport.comp A')) := by
    apply Submersion.transpose_extends
    intro f hf
    change Submersion.transpose A' ((regularDistribution B f).comp G.testTransport) = _
    rw [G.regular_comp _ G.testTransport_graph f
      (hf.continuousOn.locallyIntegrableOn B.isOpen.measurableSet)]
    exact ha'.1 _ (hf.comp G.smooth G.mapsTo)
  have r : Submersion.Extends W' B (G.toFun ∘ projY n m)
      (Submersion.transpose (A.comp F.testTransport)) := by
    apply Submersion.transpose_extends
    intro f hf
    change (Submersion.transpose A (regularDistribution B f)).comp F.testTransport = _
    have hc : ContinuousOn (f ∘ projY n m) W := hf.continuousOn.comp (P n m).continuous.continuousOn h
    rw [ha.1 f hf,F.regular_comp _ F.testTransport_graph _
      (hc.locallyIntegrableOn W.isOpen.measurableSet)]
    have h1 := hc.comp F.smooth.continuousOn F.mapsTo
    have h2 := hf.continuousOn.comp (G.smooth.continuousOn.comp (P n m).continuous.continuousOn h') (G.mapsTo.comp h')
    refine Eq.trans ?_ (Submersion.regular_restrict (le_refl W') h1 h2 (fun z hz => congrArg f (e z hz)))
    apply ContinuousLinearMap.ext
    intro φ
    exact congrArg (regularDistribution W' ((f ∘ projY n m) ∘ F.toFun))
      (TestFunction.ext fun x => ((P102.U4.zeroExtensionProperties _ ℂ _ _ (le_refl W') φ).1 x).symm)
  exact LinearMap.congr_fun (Submersion.unique l r) u

theorem glue_conditional
    (coeff : ProductTransport.Expected.coefficient)
    (coord : ProductTransport.Expected.coordinates)
    (res : ProductTransport.Expected.restriction) : Expected.glue := by
  intro n m U U' V V' W W' B B' i i' j j' F G a h h' e K v w u K' v' w' u' hex hg hg' ek eu
  obtain ⟨A,ha,ev⟩ := localPull i j h u v hg.1
  obtain ⟨A',ha',ev'⟩ := localPull i' j' h' u' v' hg'.1
  have et : restrictDistribution i' v' = (restrictDistribution i v).comp F.testTransport := by
    rw [ev',eu,ev]
    exact commute F G h h' e A A' ha ha' _
  refine ⟨et,?_⟩
  obtain ⟨v₀,w₀,_,uniq,_,_,_,hc,_⟩ := construct_conditional K u hex
  rw [← (uniq v w hg).1] at hc
  have hr : ProductTransport.Compatible (restrictDistribution i K) (restrictDistribution i v) :=
    fun z ξ hk hv => hc z ξ (wf_sub i K hk) (wf_sub i v hv)
  have hm := (coeff _ _ _ hr (res i _ _ _ hg.2) a).1
  have hp : ProductTransport.Compatible (distributionMultiplier a (restrictDistribution i K))
      (restrictDistribution i v) :=
    fun z ξ hk => hr z ξ ((singularSupportAndPseudolocality.2.2.2 _).1 a hk)
  have hs := coord F _ _ _ hp hm
  have ht := res i' _ _ _ hg'.2
  rw [ek,et] at ht
  exact hormanderProduct.2.1 _ _ _ _ hs ht

end JointExpansions.AN19.KernelProduct

theorem _root_.«JointExpansions».«AN19».«KernelProduct».«construct» : _root_.«JointExpansions».«AN19».«KernelProduct».«Expected».«construct» :=
  @_root_.«JointExpansions».«AN19».«KernelProduct».«construct_conditional»
theorem _root_.«JointExpansions».«AN19».«KernelProduct».«glue» : _root_.«JointExpansions».«AN19».«KernelProduct».«Expected».«glue» :=
  @_root_.«JointExpansions».«AN19».«KernelProduct».«glue_conditional» (@_root_.«JointExpansions».«AN19».«ProductTransport».«coefficient») (@_root_.«JointExpansions».«AN19».«ProductTransport».«coordinates») (@_root_.«JointExpansions».«AN19».«ProductTransport».«restriction»)
