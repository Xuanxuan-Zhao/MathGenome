import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ConvolutionRules
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.ProperConvolution
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionConvolution
import MathGenome.Internal.FourierSobolev.P102.U4.PointSupport

noncomputable section
open TopologicalSpace P102.U4 ExpandedFA.Distributions
open ExpandedFA.Distributions.ProperSupportConvolution
open JointAnalysis.AN07 (splitCoords productOpen coordinates pullTest testEquiv distributionEquiv supportComparison)
open JointAnalysis.AN11
open JointAnalysis.AN11.Conv (whole flat pairDomain block chart sumMap)
open FourVolumes.EQ01.Fundamental.Spec (ProperAddition WholeDist deltaZero)
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FourVolumes.EQ01.ConvolutionRules
namespace Transport
variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]
abbrev Dist (d : ℕ) (𝕜 : Type) [RCLike 𝕜] := WholeDist d 𝕜
abbrev PC (u v w : Dist d 𝕜) := FourVolumes.EQ01.Fundamental.Spec.IsProperConvolution u v w
abbrev A : TestSpace 𝕜 (whole d) ≃L[𝕜] Tests 𝕜 (flat d) :=
  testEquiv 𝕜 (whole d)
abbrev D : Dist d 𝕜 ≃L[𝕜] (ScalarDistribution 𝕜 (flat d)) := distributionEquiv 𝕜 (whole d)



def B : TestSpace 𝕜 (pairDomain d) ≃L[𝕜] ProductTests 𝕜 d :=
  ContinuousLinearEquiv.equivOfInverse
    (pullTest 𝕜 (chart d).symm (U := pairDomain d) (V := ⊤) (fun _ _ => trivial))
    (pullTest 𝕜 (chart d) (fun _ _ => ⟨trivial,trivial⟩))
    (by intro φ; ext x; change φ ((chart d).symm (chart d x)) = φ x; rw [ContinuousLinearEquiv.symm_apply_apply])
    (by intro φ; ext x; change φ (chart d ((chart d).symm x)) = φ x; rw [ContinuousLinearEquiv.apply_symm_apply])

lemma supp (u : Dist d 𝕜) :
    distributionSupport (D u) = (coordinates d).symm ⁻¹' relativeSupport u :=
  supportComparison 𝕜 _ u

lemma proper_iff (u v : Dist d 𝕜) : ProperAddition u v ↔ Convolvable (D u) (D v) := by
  unfold Convolvable AdditionProper additionSlice
  rw [supp, supp]
  constructor
  · intro h K hK
    exact (block d).symm.toHomeomorph.isCompact_preimage.mpr
      (h ((coordinates d) ⁻¹' K) ((coordinates d).toHomeomorph.isCompact_preimage.mpr hK))
  · intro h K hK
    exact (block d).toHomeomorph.isCompact_preimage.mpr
      (h ((coordinates d).symm ⁻¹' K) ((coordinates d).symm.toHomeomorph.isCompact_preimage.mpr hK))


abbrev Pair (d : ℕ) (𝕜 : Type) [RCLike 𝕜] := DistributionSpace 𝕜 (pairDomain d)
def tensor (u v : Dist d 𝕜) : Pair d 𝕜 :=
  (iteratedTensor (D u) (D v)).comp B.toContinuousLinearMap

def outer (v : Dist d 𝕜) (F : TestSpace 𝕜 (pairDomain d)) :=
  A.symm (kernelActionTest (D v) (B F))

def slice (F : TestSpace 𝕜 (pairDomain d)) (x : Space d) :=
  A.symm (kernelSection (B F) (coordinates d x))

lemma slice_eq (F : TestSpace 𝕜 (pairDomain d)) (x y : Space d) :
    slice F x y = F ((splitCoords d d).symm (x,y)) := rfl

lemma closed (u : Dist d 𝕜) : IsClosed (relativeSupport u) := by
  have h := support_closed 𝕜 d (D u)
  rw [supp] at h
  exact (coordinates d).symm.toHomeomorph.isClosed_preimage.mp h

def region (u v : Dist d 𝕜) :=
  splitCoords d d ⁻¹' (relativeSupport u ×ˢ relativeSupport v)

lemma tensorSupport (u v : Dist d 𝕜) :
    relativeSupport (tensor u v) ⊆ region u v := by
  intro z hz
  by_contra h
  apply hz.2
  refine Set.mem_sUnion.mpr ⟨(region u v)ᶜ, ⟨
    (((closed u).prod (closed v)).preimage (splitCoords d d).continuous).isOpen_compl,
    fun _ _ => ⟨trivial,trivial⟩, ?_⟩, h⟩
  intro F hF
  let V := (chart d).symm ⁻¹' (tsupport F)ᶜ
  have hv : IsOpen V := (isClosed_tsupport F).isOpen_compl.preimage (chart d).symm.continuous
  have hs : distributionSupport (D u) ×ˢ distributionSupport (D v) ⊆ V := by
    rw [supp,supp]
    intro p hp ht
    apply hF ht
    change splitCoords d d ((splitCoords d d).symm ((block d).symm p)) ∈ relativeSupport u ×ˢ relativeSupport v
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hp
  exact (iteratedTensor_local (D u) (D v) (B F) 0 V hv hs
    (fun p hp => image_eq_zero_of_notMem_tsupport (f := ⇑F) hp)).trans (map_zero _)

lemma existsPC (u v : Dist d 𝕜) (hp : ProperAddition u v) : ∃ w, PC u v w := by
  have hs : IsClosed (relativeSupport (tensor u v)) := by
    have ho : IsOpen (vanishingRegion (tensor u v)) :=
      isOpen_sUnion fun _ ha => ha.1
    exact (show relativeSupport (tensor u v) = (vanishingRegion (tensor u v))ᶜ from
      Set.ext fun _ => ⟨fun h => h.2,fun h => ⟨⟨trivial,trivial⟩,h⟩⟩) ▸ ho.isClosed_compl
  have h : Push.ProperOn (relativeSupport (tensor u v)) sumMap (whole d) := by
    intro K hK _
    have hc := (splitCoords d d).toHomeomorph.isCompact_preimage.mpr (hp K hK)
    exact hc.of_isClosed_subset (hs.inter (hK.isClosed.preimage
      ((splitCoords d d).continuous.fst.add (splitCoords d d).continuous.snd)))
      (fun _ hx => ⟨tensorSupport u v hx.1,hx.2⟩)
  obtain ⟨w,hw⟩ := Push.existsGraph
    (((splitCoords d d).contDiff.fst.add (splitCoords d d).contDiff.snd).contDiffOn) h
  exact ⟨w,hp,tensor u v,fun F => ⟨outer v F,rfl,fun x => ⟨slice F x,slice_eq F x,rfl⟩⟩,hw⟩

lemma canonical {u v w : Dist d 𝕜} (h : PC u v w) :
    Push.Graph sumMap (tensor u v) w := by
  obtain ⟨_,S,hS,hw⟩ := h
  suffices S = tensor u v by subst S; exact hw
  apply ContinuousLinearMap.ext
  intro F
  obtain ⟨ψ,he,hψ⟩ := hS F
  rw [he]
  change u ψ = u (outer v F)
  congr 1
  ext x
  obtain ⟨φ,hφ,e⟩ := hψ x
  rw [e]
  change v φ = v (slice F x)
  congr 1
  ext y
  exact hφ y
lemma cutoffGerm (u v : Dist d 𝕜)
    (ψ : Tests 𝕜 (flat d)) (χ : ProductTests ℝ d)
    (hc : AdmissibleConvolutionCutoff (D u) (D v) ψ χ) :
    ∀ z ∈ relativeSupport (tensor u v), B.symm (cutoffAdditionTest χ ψ) =ᶠ[𝓝 z]
      ((A.symm ψ) ∘ sumMap) := by
  obtain ⟨V,ho,hV,hχ⟩ := hc
  rw [supp,supp] at hV
  intro z hz
  have hz := tensorSupport u v hz
  let s := fun x : Space (d+d) => coordinates d (sumMap x)
  have cont : Continuous s := (coordinates d).continuous.comp
    ((splitCoords d d).continuous.fst.add (splitCoords d d).continuous.snd)
  have eq (x : Space (d+d)) :
      B.symm (cutoffAdditionTest χ ψ) x = χ (chart d x) • ψ (s x) := rfl
  by_cases h : s z ∈ tsupport ψ
  · have hv : chart d z ∈ V := hV ⟨hz,h⟩
    filter_upwards [(chart d).continuous.continuousAt (ho.mem_nhds hv)] with y hy
    rw [eq, show χ (chart d y) = 1 from hχ hy, one_smul]
    rfl
  · filter_upwards [cont.continuousAt ((isClosed_tsupport ψ).isOpen_compl.mem_nhds h)] with y hy
    rw [eq]
    change _ = ψ (s y)
    rw [image_eq_zero_of_notMem_tsupport (show s y ∉ tsupport ψ from hy), smul_zero]

lemma forward {u v w : Dist d 𝕜} (h : PC u v w) :
    IsProperConvolution (D u) (D v) (D w) := by
  have ht := iteratedTensor_isTensorProduct (D u) (D v)
  refine ⟨(proper_iff u v).mp h.1,⟨_,ht⟩,?_⟩
  intro T hT ψ χ hc
  rw [(tensor_existence 𝕜 d _ _).unique hT ht]
  have e := canonical h _ _ (cutoffGerm u v ψ χ hc)
  unfold tensor at e
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at e
  exact e

lemma unique {u v w z : Dist d 𝕜} (h : PC u v w) (g : PC u v z) : w = z :=
  D.injective (convolution_uniqueness 𝕜 d _ _ _ _ (forward h) (forward g))

lemma recover {u v w : Dist d 𝕜} (h : IsProperConvolution (D u) (D v) (D w)) :
    PC u v w := by
  obtain ⟨z,hz⟩ := existsPC u v ((proper_iff u v).mpr h.1)
  have e : w = z := D.injective (convolution_uniqueness 𝕜 d _ _ _ _ h (forward hz))
  exact e.symm ▸ hz

lemma swap {u v w : Dist d 𝕜} (h : PC u v w) : PC v u w :=
  recover (convolution_commutativity 𝕜 d _ _ _ (forward h))
lemma word (l : List (Fin d)) (φ : TestSpace 𝕜 (whole d)) :
    testPartialCLM l (A φ) = A (testPartialWord (whole d) l φ) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [testPartialCLM, testPartialWord, ContinuousLinearMap.comp_apply, ih,
      ContinuousLinearMap.comp_apply]
    generalize testPartialWord (whole d) l φ = f
    ext x
    let e := (coordinates d).symm.toContinuousLinearMap
    change _ = TestFunction.lineDerivCLM 𝕜 (P102.U4.coordinateVector d i) f (e x)
    rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by simp),
      TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by simp)]
    change fderiv ℝ (f ∘ e) x _ = _
    rw [fderiv_comp x (f.contDiff.differentiable (by simp) _) (e.differentiableAt),
      e.fderiv, ContinuousLinearMap.comp_apply, P102.U4.coordinateVector,
      EuclideanSpace.basisFun_apply]
    rfl

theorem sortedWord (l : List (Fin d)) (φ : TestSpace 𝕜 (whole d)) :
    testPartialCLM l (A φ) =
      A (testPartialWord (whole d) ((l : MultiIndex d).sort (· ≤ ·)) φ) := by
  rw [word]
  exact congrArg A (testPartialWord_perm _ (Multiset.coe_eq_coe.mp
    (Multiset.sort_eq _ _).symm) φ)

theorem transpose (l : List (Fin d)) (u : Dist d 𝕜) :
    Specs.ExpandedFA.Distributions.DistributionCalculus.derivativeValue 𝕜 d ⊤ l (D u) =
      D (distributionPartial (l : MultiIndex d) u) := by
  apply ContinuousLinearMap.ext
  intro ψ
  obtain ⟨φ,rfl⟩ := A.surjective ψ
  change (-1 : 𝕜) ^ l.length • D u (testPartialCLM l (A φ)) = _
  rw [sortedWord]
  rfl

end Transport
open Transport

theorem compact : Spec.compact := by
  intro d 𝕜 _ u v h
  apply (proper_iff u v).mpr
  apply compact_distribution_suffices
  rw [supp,supp]
  exact h.imp (coordinates d).symm.toHomeomorph.isCompact_preimage.mpr
    (coordinates d).symm.toHomeomorph.isCompact_preimage.mpr

theorem pair : Spec.pair := by
  intro d 𝕜 _ u v hp
  obtain ⟨z,hz⟩ := existsPC u v hp
  refine ⟨⟨z,hz,fun _ h => unique h hz⟩,?_⟩
  intro w hw
  refine ⟨Transport.swap hw,?_⟩
  intro α
  obtain ⟨l,rfl⟩ := Quotient.exists_rep α
  have hd := convolution_derivatives 𝕜 d _ _ _ l (forward hw)
  rw [transpose, transpose, transpose] at hd
  exact ⟨recover hd.1,recover hd.2⟩

theorem divergence : Spec.divergence := by
  intro n hn x
  let : NeZero n := ⟨hn.ne'⟩
  simp [measure_univ_of_isAddLeftInvariant]

namespace Transport
variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-- One representative for all the pairings over the prescribed set. -/
lemma representative (S : Set (Space (d+d))) (φ : WholeTests d 𝕜)
    (hc : IsCompact (S ∩ sumMap ⁻¹' tsupport φ)) :
    ∃ F : TestSpace 𝕜 (pairDomain d), ∀ z ∈ S, F =ᶠ[𝓝 z] (φ ∘ sumMap) := by
  obtain ⟨χ,hχ⟩ := Push.bump (𝕜 := 𝕜) (U := pairDomain d) hc
    (fun _ _ => ⟨trivial,trivial⟩)
  have hd : ContDiff ℝ ∞ (@sumMap d) :=
    (splitCoords d d).contDiff.fst.add (splitCoords d d).contDiff.snd
  refine ⟨Push.pull hd.contDiffOn χ φ,fun z hz => ?_⟩
  by_cases h : sumMap z ∈ tsupport φ
  · filter_upwards [hχ z ⟨hz,h⟩] with y hy
    exact (congrArg (· * φ (sumMap y)) hy).trans (one_mul _)
  · filter_upwards [hd.continuous.continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp h)] with y hy
    change χ y * φ (sumMap y) = φ (sumMap y)
    rw [show φ (sumMap y) = 0 from hy, mul_zero]

lemma rightCompact (u v : Dist d 𝕜) (hv : IsCompact (relativeSupport v)) :
    PC u v (rightCompactConvolution u v hv) := by
  obtain ⟨w,hw⟩ := existsPC u v (compact u v (.inr hv))
  suffices w = rightCompactConvolution u v hv by rw [← this]; exact hw
  apply ContinuousLinearMap.ext
  intro φ
  let S := (Set.univ : Set (Space d)) ×ˢ relativeSupport v
  have hc : IsCompact (S ∩ (fun p : Space d × Space d => p.1 + p.2) ⁻¹' tsupport φ) := by
    have hd := compact_sub_set φ.hasCompactSupport hv
    apply (hd.prod hv).of_isClosed_subset
      ((isClosed_univ.prod hv.isClosed).inter
        ((isClosed_tsupport φ).preimage (continuous_fst.add continuous_snd)))
    intro p hp
    exact ⟨⟨p.1 + p.2,hp.2,p.2,hp.1.2,add_sub_cancel_right _ _⟩,hp.1.2⟩
  obtain ⟨F,hF⟩ := representative (splitCoords d d ⁻¹' S) φ
    ((splitCoords d d).toHomeomorph.isCompact_preimage.mpr hc)
  rw [canonical hw φ F (fun z hz => hF z ⟨trivial,(tensorSupport u v hz).2⟩)]
  change u (outer v F) = u (convolutionInnerTest v hv φ)
  congr 1
  ext x
  change v (slice F x) = v (additionTest φ x)
  apply Push.localEq
  intro y hy
  let j := fun t => (splitCoords d d).symm (x,t)
  have hj : Continuous j := (splitCoords d d).symm.continuous.comp (continuous_const.prodMk continuous_id)
  have he : ∀ t, splitCoords d d (j t) = (x,t) := fun _ => ContinuousLinearEquiv.apply_symm_apply _ _
  have hm : j y ∈ splitCoords d d ⁻¹' S := by
    rw [mem_preimage,he]
    exact ⟨trivial,hy⟩
  filter_upwards [hj.continuousAt.eventually (hF _ hm)] with t ht
  change F (j t) = φ (x+t)
  exact ht.trans (by simp only [Function.comp_apply,sumMap,he])

end Transport

theorem unit : Spec.unit := by
  intro d 𝕜 _ u
  have hc : IsCompact (relativeSupport (deltaZero d 𝕜)) :=
    isCompact_singleton.of_isClosed_subset (closed _) (pointMass_support_subset _ _)
  have he : rightCompactConvolution u (deltaZero d 𝕜) hc = u := by
    apply ContinuousLinearMap.ext
    intro φ
    rw [rightCompactConvolution_apply]
    congr 1
    ext x
    change φ (x + 0) = φ x
    rw [add_zero]
  have h := rightCompact u (deltaZero d 𝕜) hc
  rw [he] at h
  exact ⟨Transport.swap h,h⟩

theorem smooth : Spec.smooth := by
  intro d 𝕜 _ u f
  have he : (fun x => u (translatedKernel f x)) = localConvolution u f := by
    funext x
    rw [localConvolution, dite_eq_left (show x ∈ convolutionDomain ⊤ f from fun _ _ => trivial)]
    rfl
  have hc := regularDistribution_test_compactSupport f
  dsimp only
  rw [he]
  refine ⟨?_,hc,?_⟩
  · have hs := localConvolution_smooth d 𝕜 ⊤ u f
    rw [show convolutionDomain ⊤ f = univ from
      Set.eq_univ_of_forall fun _ _ _ => trivial,contDiffOn_univ] at hs
    exact hs
  · rw [P201.regularDistribution, P201Specs.regularDistribution,
      ← rightCompactConvolution_smoothKernel]
    exact rightCompact _ _ _

theorem bilinear : Spec.bilinear := by
  intro d 𝕜 _ E F G u v a b hu hv
  let L := a • E + b • F
  have hs : relativeSupport L ⊆ relativeSupport E ∪ relativeSupport F := by
    intro x hx
    by_contra hn
    have hE : x ∈ vanishingRegion E := by
      by_contra h
      exact hn (.inl ⟨trivial,h⟩)
    have hF : x ∈ vanishingRegion F := by
      by_contra h
      exact hn (.inr ⟨trivial,h⟩)
    obtain ⟨U,⟨ho,hU,h₁⟩,hxU⟩ := mem_sUnion.mp hE
    obtain ⟨V,⟨ho',_,h₂⟩,hxV⟩ := mem_sUnion.mp hF
    apply hx.2
    refine mem_sUnion.mpr ⟨U ∩ V,⟨ho.inter ho',inter_subset_left.trans hU,?_⟩,hxU,hxV⟩
    intro φ hφ
    change a • E φ + b • F φ = 0
    rw [h₁ φ (hφ.trans inter_subset_left),h₂ φ (hφ.trans inter_subset_right),
      smul_zero,smul_zero,add_zero]
  have hp : ProperAddition L G := by
    intro K hK
    apply ((hu.1 K hK).union (hv.1 K hK)).of_isClosed_subset
      (((closed L).prod (closed G)).inter
        (hK.isClosed.preimage (continuous_fst.add continuous_snd)))
    intro p h
    rcases hs h.1.1 with he|hf
    · exact .inl ⟨⟨he,h.1.2⟩,h.2⟩
    · exact .inr ⟨⟨hf,h.1.2⟩,h.2⟩
  obtain ⟨w,hw⟩ := existsPC L G hp
  suffices w = a • u + b • v by
    rw [this] at hw
    exact ⟨hw,Transport.swap hw⟩
  apply ContinuousLinearMap.ext
  intro φ
  have hc (X : Dist d 𝕜) (h : ProperAddition X G) :
      IsCompact (region X G ∩ sumMap ⁻¹' tsupport φ) :=
    (splitCoords d d).toHomeomorph.isCompact_preimage.mpr (h _ φ.hasCompactSupport)
  obtain ⟨H,hH⟩ := representative (region E G ∪ region F G) φ
    (by rw [union_inter_distrib_right]; exact (hc E hu.1).union (hc F hv.1))
  have hl : region L G ⊆ region E G ∪ region F G := by
    intro z hz
    rcases hs hz.1 with he|hf
    · exact .inl ⟨he,hz.2⟩
    · exact .inr ⟨hf,hz.2⟩
  change w φ = a • u φ + b • v φ
  rw [canonical hw φ H (fun z hz => hH z (hl (tensorSupport L G hz))),
      canonical hu φ H (fun z hz => hH z (.inl (tensorSupport E G hz))),
      canonical hv φ H (fun z hz => hH z (.inr (tensorSupport F G hz)))]
  rfl

end FourVolumes.EQ01.ConvolutionRules
