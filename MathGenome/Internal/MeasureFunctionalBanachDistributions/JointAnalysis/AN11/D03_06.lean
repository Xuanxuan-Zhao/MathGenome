import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_02
import Mathlib.Analysis.Calculus.BumpFunction.Normed

import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_05
noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory Set
open JointAnalysis.AN07 (productOpen productTest splitCoords)
open scoped Topology ContDiff RealInnerProductSpace
namespace JointAnalysis.AN11
open Expected (ProductLimit wavefrontSetValue wavefrontSetZeroValue)
namespace Diagonal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ} {U : Opens (Space d)} {u v w : DistributionSpace ℂ U}

def diag (d : ℕ) : Space d →L[ℝ] Space (d+d) :=
  (splitCoords d d).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (Space d)).prod (ContinuousLinearMap.id ℝ (Space d)))

lemma split_inner (x y : Space (d+d)) :
    ⟪x,y⟫ = ⟪(splitCoords d d x).1,(splitCoords d d y).1⟫ +
      ⟪(splitCoords d d x).2,(splitCoords d d y).2⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Fin.sum_univ_add]
  rfl

lemma split_diag (x : Space d) : splitCoords d d (diag d x) = (x,x) :=
  (splitCoords d d).apply_symm_apply _

lemma adj (y : Space (d+d)) :
    (diag d).adjoint y = (splitCoords d d y).1 + (splitCoords d d y).2 := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, split_inner, split_diag, inner_add_left]

lemma split_volume (d : ℕ) : MeasurePreserving (splitCoords d d) := by
  let E := WithLp 2 (Space d × Space d)
  let A := WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)
  let B := ((splitCoords d d).trans A.symm).toLinearEquiv.isometryOfInner
    (fun x y => (split_inner x y).symm)
  exact (WithLp.volume_preserving_ofLp _ _).comp B.measurePreserving

def kernel (ρ : WholeTests d ℂ) : WholeTests (d+d) ℂ :=
  ⟨productTest ρ ρ, (productTest ρ ρ).contDiff, (productTest ρ ρ).hasCompactSupport, subset_univ _⟩

lemma mass (ρ : WholeTests d ℂ) (hρ : (∫ x, ρ x) = 1) : (∫ z, kernel ρ z) = 1 := by
  have he := (split_volume d).integral_comp (splitCoords d d).toHomeomorph.measurableEmbedding
    (fun p => ρ p.1 * ρ p.2)
  exact he.trans ((integral_prod_mul ρ ρ).trans (by rw [hρ, one_mul]))

lemma scaled (ρ : WholeTests d ℂ) {ε : ℝ} (he : 0 < ε) (x y z : Space d) :
    Mollification.scaledKernel (kernel ρ) ε (diag d x - (splitCoords d d).symm (y,z)) =
      Mollification.scaledKernel ρ ε (x-y) * Mollification.scaledKernel ρ ε (x-z) := by
  have hk (p) : kernel ρ p = ρ (splitCoords d d p).1 * ρ (splitCoords d d p).2 := rfl
  simp only [Mollification.scaledKernel_apply _ he.ne', hk, map_smul, map_sub, split_diag,
    ContinuousLinearEquiv.apply_symm_apply, Complex.real_smul, pow_add, mul_inv, Complex.ofReal_mul]
  exact mul_mul_mul_comm _ _ _ _

lemma cut (φ : TestSpace ℂ U) :
    ∃ (a : TestSpace ℂ U) (W : Opens (Space d)), tsupport φ ⊆ W ∧ W ≤ U ∧
      ∀ y ∈ W, a y = 1 := by
  obtain ⟨χ, _, W, hw, _, hχ⟩ := P102.U4.cutoff d U ⟨tsupport φ, φ.hasCompactSupport⟩
    φ.tsupport_subset
  refine ⟨TestFunction.postcompCLM Complex.ofRealCLM χ, W, hw, ?_, ?_⟩
  · intro x hx
    exact χ.tsupport_subset (subset_tsupport _ (show χ x ≠ 0 by rw [hχ x hx]; exact one_ne_zero))
  · intro x hx
    change (χ x : ℂ) = 1
    rw [hχ x hx, Complex.ofReal_one]

lemma diagonalLimit {T : DistributionSpace ℂ (productOpen U U)}
    (ht : IteratedPairing (splitCoords d d).symm u v T)
    (hw : Expected.IsPullbackLimit (diag d) T w) : ProductLimit u v w := by
  intro ρ hi φ
  obtain ⟨a,W,hφ,hW,ha⟩ := cut φ
  let b := productTest a a
  have hb (z) (hz : z ∈ productOpen W W) : b z = 1 := by
    change a (splitCoords d d z).1 * a (splitCoords d d z).2 = _
    rw [ha _ hz.1, ha _ hz.2, one_mul]
  have hag : Expected.agreesNear T (Expected.localizeValue T b) (diag d '' tsupport φ) := by
    refine ⟨productOpen W W, ?_, fun _ hz => ⟨hW hz.1,hW hz.2⟩, ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      change splitCoords d d (diag d x) ∈ (W : Set _) ×ˢ (W : Set _)
      rw [split_diag]
      exact ⟨hφ hx,hφ hx⟩
    · intro ψ hs θ he
      rw [(localize_spec T b).2]
      apply congrArg T
      ext z
      change ψ z * b z = θ z
      rw [he]
      by_cases hz : z ∈ tsupport ψ
      · rw [hb z (hs hz), mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  apply (hw φ _ (localize_spec T b).1 hag (kernel ρ) (mass ρ hi)).congr'
  filter_upwards [self_mem_nhdsWithin, Mollification.eventuallyAdmissible d ℂ W ρ
    ⟨tsupport φ,φ.hasCompactSupport⟩ hφ] with ε (he : 0 < ε) hdom
  obtain ⟨_,hs,hd⟩ := hdom
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  case neg => simp [image_eq_zero_of_notMem_tsupport hx]
  have hxW := hd (hs hx)
  let r := Mollification.scaledKernel ρ ε
  have hxU : x ∈ convolutionDomain U r := fun z hz => hW (hxW z hz)
  have hp (y) : r (x-y) * a y = r (x-y) := by
    by_cases hy : r (x-y) = 0
    · rw [hy, zero_mul]
    have hm := hxW (x-y) (subset_tsupport r hy)
    rw [sub_sub_cancel] at hm
    rw [ha _ hm, mul_one]
  have htop : diag d x ∈ convolutionDomain ⊤ (Mollification.scaledKernel (kernel ρ) ε) :=
    fun _ _ => trivial
  rw [localConvolution_pairing _ _ _ _ _ _ htop, (localize_spec T b).2,
    localConvolution_pairing _ _ _ u _ _ hxU, localConvolution_pairing _ _ _ v _ _ hxU]
  apply congrArg (· * φ x)
  apply Tensor.separated ht
  intro y z
  change Mollification.scaledKernel (kernel ρ) ε (diag d x - (splitCoords d d).symm (y,z)) *
    (a (splitCoords d d ((splitCoords d d).symm (y,z))).1 *
     a (splitCoords d d ((splitCoords d d).symm (y,z))).2) = r (x-y) * r (x-z)
  rw [scaled ρ he, ContinuousLinearEquiv.apply_symm_apply, mul_mul_mul_comm, hp, hp]

lemma evenKernel (d : ℕ) : ∃ ρ : RealKernel d, (∀ x, 0 ≤ ρ x) ∧
    (∫ x, ρ x) = 1 ∧ tsupport ρ ⊆ Metric.closedBall 0 1 ∧
    (∫ x, complexKernel ρ x) = 1 ∧ ∀ x, complexKernel ρ (-x) = complexKernel ρ x := by
  let b : ContDiffBump (0 : Space d) := ⟨1/2,1,by norm_num,by norm_num⟩
  let ρ : RealKernel d := ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,subset_univ _⟩
  refine ⟨ρ,b.nonneg_normed,b.integral_normed,(b.tsupport_normed_eq (μ := volume)).subset,?_,?_⟩
  · change (∫ x, Complex.ofReal (b.normed volume x)) = 1
    rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]
  · exact fun x => congrArg Complex.ofReal (b.normed_neg x)

lemma swap (h : ProductLimit u v w) : ProductLimit v u w := by
  intro ρ hi φ
  simpa only [mul_comm (localConvolution u _ _) (localConvolution v _ _)] using h ρ hi φ

lemma integrableProduct (r : WholeTests d ℂ) (φ : TestSpace ℂ U)
    (hs : tsupport φ ⊆ convolutionDomain U r) (p q : DistributionSpace ℂ U) :
    Integrable (fun x => localConvolution p r x * localConvolution q r x * φ x) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.mul_left
    (f := fun x => localConvolution p r x * localConvolution q r x) φ.hasCompactSupport)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport φ
  · have hc (s : DistributionSpace ℂ U) := (localConvolution_smooth d ℂ U s r).continuousOn
      |>.continuousAt ((localConvolution_openDomain d ℂ U r).mem_nhds (hs hx))
    exact ((hc p).mul (hc q)).mul φ.continuous.continuousAt
  apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
  simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport φ from hy)]

lemma linear (u v w p q r s t z : DistributionSpace ℂ U) (h : ProductLimit u v w)
    (h' : ProductLimit p q r) (h'' : ProductLimit s t z)
    (A : Set (Space d)) (ho : IsOpen A) (ha : A ⊆ U) (a b : ℂ)
    (hl : ∀ φ : TestSpace ℂ U, tsupport φ ⊆ A →
      s φ = a * u φ + b * p φ ∧ t φ = v φ ∧ q φ = v φ)
    (φ : TestSpace ℂ U) (hφ : tsupport φ ⊆ A) : z φ = a * w φ + b * r φ := by
  obtain ⟨ρ,_,_,_,hi,_⟩ := evenKernel d
  apply tendsto_nhds_unique (h'' _ hi φ)
  apply (((h _ hi φ).const_mul a).add ((h' _ hi φ).const_mul b)).congr'
  filter_upwards [Mollification.eventuallyAdmissible d ℂ ⟨A,ho⟩ (complexKernel ρ)
    ⟨tsupport φ,φ.hasCompactSupport⟩ hφ] with ε hd
  obtain ⟨_,hk,hd⟩ := hd
  let k := Mollification.scaledKernel (complexKernel ρ) ε
  have hs : tsupport φ ⊆ convolutionDomain U k := fun x hx y hy => ha (hd (hk hx) y hy)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrableProduct k φ hs u v).const_mul a) ((integrableProduct k φ hs p q).const_mul b)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport φ
  case neg => simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨h1,h2,h3⟩ := hl (convolutionTest k x (hs hx))
    (convolutionTest k x (hd (hk hx))).tsupport_subset
  rw [localConvolution_pairing d ℂ U s k x (hs hx), localConvolution_pairing d ℂ U t k x (hs hx)]
  simp only [localConvolution_pairing d ℂ U _ k x (hs hx), h1,h2,h3]
  ring

lemma supp (h : ProductLimit u v w) : relativeSupport w ⊆ relativeSupport u := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro hn
  obtain ⟨A,⟨ho,ha,hv⟩,hxA⟩ := mem_sUnion.mp hn
  apply hx.2
  refine mem_sUnion.mpr ⟨A,⟨ho,ha,?_⟩,hxA⟩
  intro φ hφ
  simpa using linear u v w u v w u v w h h h A ho ha 0 0
    (fun ψ hψ => by simp [hv ψ hψ]) φ hφ

lemma varying (v : DistributionSpace ℂ U) (ρ : RealKernel d) (hn : ∀ x, 0 ≤ ρ x)
    (hi : (∫ x, ρ x) = 1) (hs : tsupport ρ ⊆ Metric.closedBall 0 1)
    (ψ : ℝ → TestSpace ℂ U) (θ : TestSpace ℂ U)
    (ht : Tendsto ψ (𝓝[>] 0) (𝓝 θ)) :
    Tendsto (fun ε => ∫ x, regularize v ρ ε x * ψ ε x) (𝓝[>] 0) (𝓝 (v θ)) := by
  apply tendsto_of_seq_tendsto
  intro e he
  have hb := AN07.BoundedSets.convergent_sequence_bounded ℝ _ _ _ (ht.comp he)
  have h0 : Tendsto (fun n => (∫ x, regularize v ρ (e n) x * ψ (e n) x) - v (ψ (e n)))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [he.eventually ((regularization U v ρ hn hi hs).2.2.1 _ hb η hη)] with n h
    rw [dist_zero_right]
    exact (h _ (mem_range_self n)).2.2
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using
    h0.add (v.continuous.continuousAt.tendsto.comp (ht.comp he))

set_option maxHeartbeats 800000 in
lemma smooth (h : ProductLimit u v w) (f : SmoothCoefficient ℂ U)
    (hu : u = regularDistribution U f.val) (φ : TestSpace ℂ U) :
    w φ = v (coefficientTestProduct f φ) := by
  subst u
  obtain ⟨ρ,hn,hi,hs,hm,heven⟩ := evenKernel d
  obtain ⟨a,W,hφ,hW,ha⟩ := cut φ
  let g := coefficientTestProduct f a
  obtain ⟨K,hK,G,F,hG,hF,hval⟩ :=
    Mollification.fixedSupportApproximation d ℂ U (complexKernel ρ) hm g
  let L := testMultiplier (Ω := U) (𝕜 := ℂ) ⟨φ,φ.contDiff.contDiffOn⟩
  let ψ := fun ε => L (stageInclusion ℂ hK (F ε))
  have hψ : Tendsto ψ (𝓝[>] 0) (𝓝 (coefficientTestProduct f φ)) := by
    have eq : L (stageInclusion ℂ hK G) = coefficientTestProduct f φ := by
      rw [hG]
      ext x
      change φ x * (f.val x * a x) = f.val x * φ x
      by_cases hx : x ∈ tsupport φ
      · rw [ha _ (hφ hx), mul_one, mul_comm]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [← eq]
    exact L.continuous.continuousAt.tendsto.comp
      ((stageInclusion ℂ hK).continuous.continuousAt.tendsto.comp hF)
  apply tendsto_nhds_unique (h _ hm φ)
  apply (varying v ρ hn hi hs ψ _ hψ).congr'
  filter_upwards [self_mem_nhdsWithin,hval,Mollification.eventuallyAdmissible d ℂ W
    (complexKernel ρ) ⟨tsupport φ,φ.hasCompactSupport⟩ hφ] with ε (he : 0 < ε) hf hd
  obtain ⟨_,hk,hd⟩ := hd
  let k := Mollification.scaledKernel (complexKernel ρ) ε
  apply integral_congr_ae
  filter_upwards with x
  change localConvolution v k x * (φ x * F ε x) =
    localConvolution (regularDistribution U f.val) k x * localConvolution v k x * φ x
  by_cases hx : x ∈ tsupport φ
  case neg => simp [image_eq_zero_of_notMem_tsupport hx]
  have hxW := hd (hk hx)
  have hxU : x ∈ convolutionDomain U k := fun y hy => hW (hxW y hy)
  have eq : F ε x = localConvolution (regularDistribution U f.val) k x := by
    rw [hf, localConvolution_regularIntegral d ℂ U f.val
      (f.property.continuousOn.locallyIntegrableOn U.isOpen.measurableSet) k x hxU,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      filter_upwards with y
      change k (y-x) * (f.val y * a y) = f.val y * k (x-y)
      have heq : k (y-x) = k (x-y) := by
        unfold k
        rw [← neg_sub x y, Mollification.scaledKernel_apply _ he.ne',
          Mollification.scaledKernel_apply _ he.ne', smul_neg, heven]
      rw [heq]
      by_cases hy : k (x-y) = 0
      · simp [hy]
      have hw := hxW (x-y) (subset_tsupport k hy)
      rw [sub_sub_cancel] at hw
      rw [ha _ hw,mul_one,mul_comm]
    · intro y hy
      have hz : x-y ∉ tsupport k := fun hz => hy (by simpa using hxU (x-y) hz)
      rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  rw [eq]
  ring

lemma unique {z : DistributionSpace ℂ U} (h : ProductLimit u v w) (hz : ProductLimit u v z) :
    z = w := by
  obtain ⟨ρ,_,_,_,hi,_⟩ := evenKernel d
  apply ContinuousLinearMap.ext
  exact fun φ => tendsto_nhds_unique (hz _ hi φ) (h _ hi φ)

lemma restrict (h : ProductLimit u v w) (V : Opens (Space d)) (i : V ≤ U) :
    ProductLimit (restrictDistribution i u) (restrictDistribution i v) (restrictDistribution i w) := by
  intro ρ hi φ
  apply (h ρ hi (zeroExtension ℂ i φ)).congr'
  filter_upwards [Mollification.eventuallyAdmissible d ℂ V ρ
    ⟨tsupport φ,φ.hasCompactSupport⟩ φ.tsupport_subset] with ε hd
  obtain ⟨_,hk,hd⟩ := hd
  let k := Mollification.scaledKernel ρ ε
  apply integral_congr_ae
  filter_upwards with x
  rw [(zeroExtensionProperties d ℂ V U i φ).1 x]
  by_cases hx : x ∈ tsupport φ
  case neg => simp [image_eq_zero_of_notMem_tsupport hx]
  have hxV := hd (hk hx)
  have hxU : x ∈ convolutionDomain U k := fun y hy => i (hxV y hy)
  have he (p : DistributionSpace ℂ U) :
      localConvolution p k x = localConvolution (restrictDistribution i p) k x := by
    rw [localConvolution_pairing d ℂ U _ _ x hxU,localConvolution_pairing d ℂ V _ _ x hxV]
    change p _ = p (zeroExtension ℂ i (convolutionTest k x hxV))
    apply congrArg p
    ext y
    exact ((zeroExtensionProperties d ℂ V U i (convolutionTest k x hxV)).1 y).symm
  rw [he u,he v]

lemma nonzero (hex : ∀ x ξ, (x,ξ) ∈ wavefrontSetValue u → (x,-ξ) ∉ wavefrontSetValue v)
    {x ξ η : Space d} (hne : ξ ≠ 0 ∨ η ≠ 0)
    (hu : (x,ξ) ∈ wavefrontSetZeroValue u) (hv : (x,η) ∈ wavefrontSetZeroValue v) :
    ξ + η ≠ 0 := by
  intro hz
  have he : η = -ξ := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
  subst η
  have hx : ξ ≠ 0 := by simpa using hne
  exact hex x ξ (hu.resolve_right (fun h => hx h.2))
    (hv.resolve_right (fun h => (neg_ne_zero.mpr hx) h.2))

end Diagonal
open Diagonal

theorem hormanderProduct_conditional (pull : Expected.noncharacteristicPullback) :
    Expected.hormanderProduct := by
  intro d U
  refine ⟨?_,fun _ _ _ _ => Diagonal.unique,fun _ _ _ => Diagonal.restrict,
    fun _ _ _ => Diagonal.swap,fun _ _ _ => Diagonal.smooth,Diagonal.linear⟩
  intro u v hex
  obtain ⟨T,ht,_,_⟩ := tensorProduct d d U U u v
  have hm : MapsTo (diag d) U (productOpen U U) := by
    intro x hx
    change splitCoords d d (diag d x) ∈ (U : Set _) ×ˢ (U : Set _)
    rw [split_diag]
    exact ⟨hx,hx⟩
  have hwf (x y) (hy : (diag d x,y) ∈ wavefrontSetValue T) :
      ((splitCoords d d y).1 ≠ 0 ∨ (splitCoords d d y).2 ≠ 0) ∧
      (x,(splitCoords d d y).1) ∈ wavefrontSetZeroValue u ∧
      (x,(splitCoords d d y).2) ∈ wavefrontSetZeroValue v := by
    have h := tensorWavefront ht _ _ hy
    rw [split_diag] at h
    exact h
  have hc : ∀ x ∈ U, ∀ y, (diag d x,y) ∈ wavefrontSetValue T →
      (fderiv ℝ (diag d) x).adjoint y ≠ 0 := by
    intro x _ y hy
    rw [(diag d).fderiv, adj]
    obtain ⟨hne,hu,hv⟩ := hwf x y hy
    exact nonzero hex hne hu hv
  obtain ⟨w,hw,_,_,_,hbound⟩ := pull (diag d) T hm (diag d).contDiff.contDiffOn hc
  have h := diagonalLimit ht hw
  refine ⟨w,h,?_,subset_inter (supp h) (supp (Diagonal.swap h)),?_⟩
  · exact fun _ => Diagonal.unique h
  · intro x ζ hz
    obtain ⟨y,hy,he⟩ := hbound x ζ hz
    rw [(diag d).fderiv, adj] at he
    obtain ⟨_,hu,hv⟩ := hwf x y hy
    exact ⟨hz.2.1,_,_,hu,hv,he⟩

end JointAnalysis.AN11

theorem _root_.«JointAnalysis».«AN11».«hormanderProduct» : _root_.«JointAnalysis».«AN11».«Expected».«hormanderProduct» :=
  @_root_.«JointAnalysis».«AN11».«hormanderProduct_conditional» (@_root_.«JointAnalysis».«AN11».«noncharacteristicPullback»)
