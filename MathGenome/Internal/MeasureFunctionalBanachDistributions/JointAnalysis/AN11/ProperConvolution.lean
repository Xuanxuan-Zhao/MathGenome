import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ProperConvolution
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.FourierSobolev.P102.U4.RegularDerivatives
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Distributions.ProperSupportConvolution

noncomputable section
open TopologicalSpace P102.U4 ExpandedFA.Distributions
open JointAnalysis.AN07 (splitCoords productOpen coordinates pullTest testEquiv distributionEquiv supportComparison)
open Set Filter Topology
open scoped ContDiff
namespace JointAnalysis.AN11.Conv
variable {d : ℕ}

abbrev A : TestSpace ℂ (whole d) ≃L[ℂ] Tests ℂ (flat d) :=
  testEquiv ℂ (whole d)
abbrev D : Dist d ≃L[ℂ] Dual d := distributionEquiv ℂ (whole d)


abbrev pairDomain (d : ℕ) := productOpen (whole d) (whole d)
abbrev PairDist (d : ℕ) := DistributionSpace ℂ (pairDomain d)
abbrev block (d : ℕ) := (coordinates d).prodCongr (coordinates d)
abbrev chart (d : ℕ) := (splitCoords d d).trans (block d)

def B : TestSpace ℂ (pairDomain d) ≃L[ℂ] ProductTests ℂ d :=
  ContinuousLinearEquiv.equivOfInverse
    (pullTest ℂ (chart d).symm (U := pairDomain d) (V := ⊤) (fun _ _ => trivial))
    (pullTest ℂ (chart d) (fun _ _ => ⟨trivial,trivial⟩))
    (by intro φ; ext x; change φ ((chart d).symm (chart d x)) = φ x; rw [ContinuousLinearEquiv.symm_apply_apply])
    (by intro φ; ext x; change φ (chart d ((chart d).symm x)) = φ x; rw [ContinuousLinearEquiv.apply_symm_apply])

lemma supp (u : Dist d) :
    distributionSupport (D u) = (coordinates d).symm ⁻¹' relativeSupport u :=
  supportComparison ℂ _ u

lemma proper_iff (u v : Dist d) : Proper u v ↔ Convolvable (D u) (D v) := by
  unfold Convolvable AdditionProper additionSlice
  rw [supp, supp]
  constructor
  · intro h K hK
    exact (block d).symm.toHomeomorph.isCompact_preimage.mpr
      (h ((coordinates d) ⁻¹' K) ((coordinates d).toHomeomorph.isCompact_preimage.mpr hK))
  · intro h K hK
    exact (block d).toHomeomorph.isCompact_preimage.mpr
      (h ((coordinates d).symm ⁻¹' K) ((coordinates d).symm.toHomeomorph.isCompact_preimage.mpr hK))

lemma elementary {u v : Dist d} {S : PairDist d}
    (hs : IteratedPairing (splitCoords d d).symm u v S)
    (F : TestSpace ℂ (pairDomain d)) (f g : TestSpace ℂ (whole d))
    (h : ∀ z, F z = f (splitCoords d d z).1 * g (splitCoords d d z).2) :
    S F = u f * v g := by
  apply Tensor.separated (E := splitCoords d d) hs F f g
  intro x y
  rw [h, ContinuousLinearEquiv.apply_symm_apply]

lemma tensorTransport {u v : Dist d} {S : PairDist d}
    (hs : IteratedPairing (splitCoords d d).symm u v S) :
    IsTensorProduct (D u) (D v) (S.comp B.symm.toContinuousLinearMap) := by
  intro a b
  exact elementary hs (B.symm (tensorTest a b)) (A.symm a) (A.symm b) (fun _ => rfl)

lemma tensorAll {u v : Dist d} {S : PairDist d}
    (hs : IteratedPairing (splitCoords d d).symm u v S)
    {T : ProductTests ℂ d →L[ℂ] ℂ} (ht : IsTensorProduct (D u) (D v) T) :
    T.comp B.toContinuousLinearMap = S := by
  apply Tensor.determine
  intro F f g h
  have eq : B F = tensorTest (A f) (A g) := by
    ext p
    change F ((splitCoords d d).symm ((block d).symm p)) = _
    rw [h, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  change T (B F) = _
  rw [eq, ht, elementary hs F f g h]
  rfl

lemma tensorSupport {u v : Dist d} {S : PairDist d}
    (hs : IteratedPairing (splitCoords d d).symm u v S) :
    relativeSupport S = splitCoords d d ⁻¹' (relativeSupport u ×ˢ relativeSupport v) := by
  obtain ⟨R,hr,_,he⟩ := tensorProduct d d _ _ u v
  have eq : S = R := by
    apply Tensor.determine
    intro F f g h
    exact (elementary hs F f g h).trans (elementary hr F f g h).symm
  exact eq ▸ he

lemma cutoffGerm {u v : Dist d} {S : PairDist d}
    (hs : IteratedPairing (splitCoords d d).symm u v S)
    (ψ : Tests ℂ (flat d)) (χ : ProductTests ℝ d)
    (hc : AdmissibleConvolutionCutoff (D u) (D v) ψ χ) :
    ∀ z ∈ relativeSupport S, B.symm (cutoffAdditionTest χ ψ) =ᶠ[𝓝 z]
      ((A.symm ψ) ∘ sumMap) := by
  rw [tensorSupport hs]
  obtain ⟨V,ho,hV,hχ⟩ := hc
  rw [supp,supp] at hV
  intro z hz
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

theorem convolution_iff (u v w : Dist d) (hp : Proper u v) :
    Convolution u v w ↔ IsProperConvolution (D u) (D v) (D w) := by
  have h := (proper_iff u v).mp hp
  constructor
  · rintro ⟨S,hs,hw⟩
    refine ⟨h,⟨_,tensorTransport hs⟩,?_⟩
    intro T ht ψ χ hc
    have e := congrArg (fun L : PairDist d => L (B.symm (cutoffAdditionTest χ ψ)))
      (tensorAll hs ht)
    change T (B (B.symm _)) = S _ at e
    rw [ContinuousLinearEquiv.apply_symm_apply] at e
    exact (hw _ _ (cutoffGerm hs ψ χ hc)).trans e.symm
  · intro hw
    obtain ⟨S,hs,_,_⟩ := tensorProduct d d _ _ u v
    refine ⟨S,hs,?_⟩
    intro φ F hF
    obtain ⟨χ,hc⟩ := ProperSupportConvolution.cutoff_existence ℂ d _ _ h (A φ)
    have he := hw.2.2 _ (tensorTransport hs) (A φ) χ hc
    refine he.trans (Push.localEq (u := S) ?_)
    intro x hx
    exact (cutoffGerm hs (A φ) χ hc x hx).trans (hF x hx).symm

lemma word (l : List (Fin d)) (φ : TestSpace ℂ (whole d)) :
    testPartialCLM l (A φ) = A (testPartialWord (whole d) l φ) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [testPartialCLM, testPartialWord, ContinuousLinearMap.comp_apply, ih,
      ContinuousLinearMap.comp_apply]
    generalize testPartialWord (whole d) l φ = f
    ext x
    let e := (coordinates d).symm.toContinuousLinearMap
    change _ = TestFunction.lineDerivCLM ℂ (P102.U4.coordinateVector d i) f (e x)
    rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by simp),
      TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le _ (by simp)]
    change fderiv ℝ (f ∘ e) x _ = _
    rw [fderiv_comp x (f.contDiff.differentiable (by simp) _) (e.differentiableAt),
      e.fderiv, ContinuousLinearMap.comp_apply, P102.U4.coordinateVector,
      EuclideanSpace.basisFun_apply]
    rfl

theorem sortedWord (l : List (Fin d)) (φ : TestSpace ℂ (whole d)) :
    testPartialCLM l (A φ) =
      A (testPartialWord (whole d) ((l : MultiIndex d).sort (· ≤ ·)) φ) := by
  rw [word]
  exact congrArg A (testPartialWord_perm _ (Multiset.coe_eq_coe.mp
    (Multiset.sort_eq _ _).symm) φ)

theorem transpose (l : List (Fin d)) (u : Dist d) :
    Specs.ExpandedFA.Distributions.DistributionCalculus.derivativeValue ℂ d ⊤ l (D u) =
      D (distributionPartial (l : MultiIndex d) u) := by
  apply ContinuousLinearMap.ext
  intro ψ
  obtain ⟨φ,rfl⟩ := A.surjective ψ
  change (-1 : ℂ) ^ l.length • D u (testPartialCLM l (A φ)) = _
  rw [sortedWord]
  rfl

theorem bridge : Expected.bridge := by
  intro d
  exact ⟨A,D.toLinearEquiv,fun _ => rfl,fun _ _ => rfl,supp,proper_iff,convolution_iff,
    fun l => ⟨sortedWord l,transpose l⟩⟩

end JointAnalysis.AN11.Conv
