import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CoordinateAmplitude
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ProductTransport
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_03
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_03
noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory Set
open scoped Topology ContDiff FourierTransform RealInnerProductSpace
open JointAnalysis.AN07 (splitCoords productOpen productTest)
open JointAnalysis.AN11
open JointAnalysis.AN11.Expected (ProductLimit Ambient pullbackIntegrand wavefrontSetValue)
open private ft ft_scaled inversion swap phase from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PullbackLimit
namespace JointExpansions.AN19.ProductTransport
theorem restriction_conditional : Expected.restriction := by
  intro n U V i u v w h
  exact Diagonal.restrict h V i
end JointExpansions.AN19.ProductTransport

namespace JointExpansions.ProductProof
open JointExpansions.AN19.ProductTransport (Compatible)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {d m : ℕ} {X U V : Opens (Space d)}

def tensorKernel (r s : WholeTests d ℂ) : WholeTests (d+d) ℂ :=
  ⟨productTest r s, (productTest r s).contDiff, (productTest r s).hasCompactSupport, subset_univ _⟩

lemma tensorFT (r s : WholeTests d ℂ) (η : Space (d+d)) :
    ft (tensorKernel r s) η = ft r (splitCoords d d η).1 * ft s (splitCoords d d η).2 := by
  change 𝓕 (⇑(tensorKernel r s)) η = 𝓕 (⇑r) _ * 𝓕 (⇑s) _
  rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq', ← integral_prod_mul, ← Measure.volume_eq_prod,
    ← (Diagonal.split_volume d).integral_comp (splitCoords d d).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  rw [Diagonal.split_inner]
  have ht : tensorKernel r s z = r (splitCoords d d z).1 * s (splitCoords d d z).2 := rfl
  simp only [ht, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, smul_eq_mul]
  ring

abbrev rightZero := 𝓝[>] (0 : ℝ)
abbrev scales := rightZero ×ˢ rightZero

def kernels (ρ : WholeTests d ℂ) (p : ℝ × ℝ) :=
  tensorKernel (Mollification.scaledKernel ρ p.1) (Mollification.scaledKernel ρ p.2)

lemma multiplier (ρ : WholeTests d ℂ) (hi : (∫ x, ρ x) = 1)
    (g : Space (d+d) → ℂ) (hg : Integrable g) :
    Tendsto (fun p => ∫ η, g η * ft (kernels ρ p) η) scales (𝓝 (∫ η, g η)) := by
  have hz : ft ρ 0 = 1 := by
    change 𝓕 (⇑ρ) 0 = _
    simpa [Real.fourier_eq'] using hi
  have hp : ∀ᶠ p : ℝ × ℝ in scales, 0 < p.1 ∧ 0 < p.2 :=
    (tendsto_fst.eventually self_mem_nhdsWithin).and
      (tendsto_snd.eventually self_mem_nhdsWithin)
  let B := ∫ z, ‖ρ z‖
  refine tendsto_integral_filter_of_dominated_convergence
    (fun η => ‖g η‖ * (B * B)) ?_ ?_ (hg.norm.mul_const _) ?_
  · exact Eventually.of_forall fun p => hg.aestronglyMeasurable.mul
      (ft (kernels ρ p)).continuous.aestronglyMeasurable
  · filter_upwards [hp] with p h
    refine Eventually.of_forall fun η => ?_
    rw [kernels, tensorFT, ft_scaled ρ h.1, ft_scaled ρ h.2, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.norm_fourier_le_integral_norm (⇑ρ) _)
      (Real.norm_fourier_le_integral_norm (⇑ρ) _) (norm_nonneg _) (by unfold B; positivity))
      (norm_nonneg _)
  · refine Eventually.of_forall fun η => ?_
    have ht (ξ : Space d) : Tendsto (fun ε : ℝ => ft ρ (ε • ξ)) rightZero (𝓝 1) := by
      have h : Continuous (fun ε : ℝ => ft ρ (ε • ξ)) :=
        (ft ρ).continuous.comp (continuous_id.smul continuous_const)
      simpa only [zero_smul, hz] using h.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0) |>.tendsto
    have h := (tendsto_const_nhds (x := g η)).mul
      (((ht (splitCoords d d η).1).comp tendsto_fst).mul
       ((ht (splitCoords d d η).2).comp tendsto_snd))
    rw [one_mul, mul_one] at h
    apply h.congr'
    filter_upwards [hp] with p hpos
    rw [kernels, tensorFT, ft_scaled ρ hpos.1, ft_scaled ρ hpos.2]
    rfl

lemma tensorLimit {Y : Opens (Space (d+d))} (H : Space d → Space (d+d))
    (hH : ContDiffOn ℝ ∞ H X) (T : DistributionSpace ℂ Y) (a : TestSpace ℂ Y)
    (φ : TestSpace ℂ X) (hg : Integrable (pullbackIntegrand H T a φ))
    (ρ : WholeTests d ℂ) (hi : (∫ x, ρ x) = 1) :
    Tendsto (fun p => ∫ x, localConvolution (localize T a) (kernels ρ p) (H x) * φ x)
      scales (𝓝 (∫ η, pullbackIntegrand H T a φ η)) := by
  obtain ⟨hc,he⟩ := localizedFourier_spec T a
  obtain ⟨_,_,_,_,hp,_⟩ := compactFourierRepresentation (localize T a) hc
  apply (multiplier ρ hi _ hg).congr
  intro p
  let q := fun η => JointAnalysis.AN11.Expected.compactFourierValue (localize T a) hc η *
    ft (kernels ρ p) η
  have hq : Integrable q := (fourierInterchange (localize T a) hc (ft (kernels ρ p))).1
  have hqc : Continuous q := hp.continuous.mul (ft (kernels ρ p)).continuous
  refine Eq.trans ?_ ((swap H hH φ q hqc hq).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with η
    unfold pullbackIntegrand
    unfold localizedFourier compactFourier at he
    rw [he]
    exact mul_right_comm _ _ _
  · apply integral_congr_ae
    filter_upwards with x
    rw [inversion _ hc]

def graph (F : Space d → Space d) (x : Space d) := (splitCoords d d).symm (F x,x)

lemma graph_split (F : Space d → Space d) (x : Space d) :
    splitCoords d d (graph F x) = (F x,x) := ContinuousLinearEquiv.apply_symm_apply _ _

lemma factor {u : DistributionSpace ℂ U} {v : DistributionSpace ℂ V}
    {T : DistributionSpace ℂ (productOpen U V)}
    (ht : IteratedPairing (splitCoords d d).symm u v T)
    (a : TestSpace ℂ (productOpen U V)) (r s : WholeTests d ℂ)
    (x y : Space d) (hx : x ∈ convolutionDomain U r) (hy : y ∈ convolutionDomain V s)
    (ha : ∀ t z, x-t ∈ tsupport r → y-z ∈ tsupport s → a ((splitCoords d d).symm (t,z)) = 1) :
    localConvolution (localize T a) (tensorKernel r s) ((splitCoords d d).symm (x,y)) =
      localConvolution u r x * localConvolution v s y := by
  rw [(Conv.kernelConvolution _ _).2.1, localize, (localize_spec T a).2,
    localConvolution_pairing _ _ _ u _ _ hx, localConvolution_pairing _ _ _ v _ _ hy]
  apply Tensor.separated ht
  intro t z
  let e := splitCoords d d
  change (r (e (e.symm (x,y) - e.symm (t,z))).1 * s (e (e.symm (x,y) - e.symm (t,z))).2) *
    a (e.symm (t,z)) = r (x-t) * s (y-z)
  simp only [map_sub, ContinuousLinearEquiv.apply_symm_apply, Prod.fst_sub, Prod.snd_sub]
  by_cases h : r (x-t) * s (y-z) = 0
  · rw [h, zero_mul]
  rw [ha t z (subset_tsupport _ (left_ne_zero_of_mul h))
    (subset_tsupport _ (right_ne_zero_of_mul h)), mul_one]

variable (F : Space d → Space d) (u : DistributionSpace ℂ U) (v : DistributionSpace ℂ V)
    (ρ : WholeTests d ℂ)
abbrev sm {Y : Opens (Space d)} (z : DistributionSpace ℂ Y) (r : WholeTests d ℂ) (e : ℝ) :=
  localConvolution z (Mollification.scaledKernel r e)

def pair (p : ℝ × ℝ) (x : Space d) := sm u ρ p.1 (F x) * sm v ρ p.2 x

def Joint (W : Opens (Space d)) : Prop := ∀ φ : TestSpace ℂ W, ∃ L : ℂ,
  Tendsto (fun p => ∫ x, pair F u v ρ p x * φ x) scales (𝓝 L)

lemma admissible {W : Opens (Space d)} {K : Set (Space d)} (hc : IsCompact K) (hs : K ⊆ W) :
    ∀ᶠ e in rightZero, K ⊆ convolutionDomain W (Mollification.scaledKernel ρ e) := by
  filter_upwards [Mollification.eventuallyAdmissible d ℂ W ρ ⟨K,hc⟩ hs] with e h
  obtain ⟨_,ha,hb⟩ := h
  exact ha.trans hb

def Nonchar : Prop :=
  ∀ (T : DistributionSpace ℂ (productOpen U V)), IteratedPairing (splitCoords d d).symm u v T →
    ∀ x ∈ V, ∀ η, (graph F x,η) ∈ wavefrontSetValue T →
      (fderiv ℝ (graph F) x).adjoint η ≠ 0

lemma localJoint (hi : (∫ x, ρ x) = 1) (hm : MapsTo F V U) (hf : ContDiffOn ℝ ∞ F V)
    (hn : Nonchar F u v) (x : Space d) (hx : x ∈ V) :
    ∃ W : Opens (Space d), x ∈ W ∧ W ≤ V ∧ Joint F u v ρ W := by
  obtain ⟨T,ht,_,_⟩ := tensorProduct d d U V u v
  have hg : MapsTo (graph F) V (productOpen U V) := by
    intro y hy
    change splitCoords d d (graph F y) ∈ (U : Set _) ×ˢ (V : Set _)
    rw [graph_split]
    exact ⟨hm hy,hy⟩
  have hd : ContDiffOn ℝ ∞ (graph F) V :=
    (splitCoords d d).symm.contDiff.comp_contDiffOn (hf.prodMk contDiffOn_id)
  obtain ⟨Y,hxY,hy,a,w,ha,hw,_⟩ := Pull.patch hg hd x 0 hx (hn T ht x hx) (hn T ht x hx)
  have h : ∀ᶠ p in 𝓝 (F x,x), a ((splitCoords d d).symm p) = 1 :=
    (splitCoords d d).symm.continuous.continuousAt.eventually (ha x hxY)
  obtain ⟨A,B,hA,hxA,hB,hxB,hAB⟩ := mem_nhds_prod_iff'.mp h
  let P : Opens (Space d) := ⟨A ∩ U,hA.inter U.isOpen⟩
  let Q : Opens (Space d) := ⟨B ∩ V,hB.inter V.isOpen⟩
  let W : Opens (Space d) := ⟨(Y : Set _) ∩ (Q : Set _) ∩ F ⁻¹' (P : Set _),
    (hf.continuousOn.mono (t := (Y : Set (Space d)) ∩ (Q : Set (Space d))) (fun _ hz => hy hz.1)).isOpen_inter_preimage (Y.isOpen.inter Q.isOpen) P.isOpen⟩
  have hW : W ≤ Y := fun _ hz => hz.1.1
  refine ⟨W,⟨⟨hxY,hxB,hx⟩,hxA,hm hx⟩,hW.trans hy,?_⟩
  intro φ
  let ψ := zeroExtension ℂ hW φ
  have he : ⇑ψ = ⇑φ := funext (zeroExtensionProperties d ℂ W Y hW φ).1
  refine ⟨_, (tensorLimit (graph F) (hd.mono hy) T a ψ (hw ψ).1 ρ hi).congr' ?_⟩
  filter_upwards [tendsto_fst.eventually (admissible ρ
    (Pull.compactImage (hf.mono (hW.trans hy)) φ)
    (show F '' tsupport φ ⊆ P by rintro _ ⟨y,h,rfl⟩; exact (φ.tsupport_subset h).2)),
    tendsto_snd.eventually (admissible ρ (show IsCompact (tsupport φ) from φ.hasCompactSupport)
      (show tsupport φ ⊆ Q from fun _ h => (φ.tsupport_subset h).1.2))] with p hp hq
  rw [he]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hφ : y ∈ tsupport φ
  case neg => simp [image_eq_zero_of_notMem_tsupport hφ]
  have h1 := hp (mem_image_of_mem F hφ)
  have h2 := hq hφ
  apply congrArg (· * φ y)
  apply factor ht a _ _ (F y) y (fun t h => (h1 t h).2) (fun t h => (h2 t h).2)
  intro t z hr hs
  have ht' := h1 _ hr
  have hz := h2 _ hs
  rw [sub_sub_cancel] at ht' hz
  exact hAB (show (t,z) ∈ A ×ˢ B from ⟨ht'.1,hz.1⟩)

lemma smoothOnCompact {K : Set (Space d)} (hc : IsCompact K) (hs : K ⊆ U) :
    ∀ᶠ e in rightZero, ∃ f : Space d → ℂ, ContDiff ℝ ∞ f ∧ EqOn (sm u ρ e) f K := by
  obtain ⟨a,ha⟩ := Push.bump (𝕜 := ℂ) hc hs
  let W : Opens (Space d) := ⟨interior {z | a z = 1}, isOpen_interior⟩
  have hW : K ⊆ W := fun y hy => mem_interior_iff_mem_nhds.mpr (ha y hy)
  have hw (z) (hz : z ∈ W) : a z = 1 := show z ∈ {t | a t = 1} from interior_subset hz
  have hU : W ≤ U := fun y hy => a.tsupport_subset
    (subset_tsupport _ (show a y ≠ 0 by rw [hw y hy]; exact one_ne_zero))
  filter_upwards [admissible ρ hc hW] with e he
  let r := Mollification.scaledKernel ρ e
  refine ⟨_,(Conv.kernelConvolution (localize u a) r).1,?_⟩
  intro x hx
  have h : x ∈ convolutionDomain U r := fun z hz => hU (he hx z hz)
  unfold sm
  rw [localConvolution_pairing _ _ _ _ _ _ h, (Conv.kernelConvolution _ _).2.1, localize,
    (localize_spec u a).2]
  apply congrArg u
  ext y
  change r (x-y) = r (x-y) * a y
  by_cases hy : r (x-y) = 0
  · rw [hy, zero_mul]
  have h' := he hx _ (subset_tsupport _ hy)
  rw [sub_sub_cancel] at h'
  rw [hw y h',mul_one]

lemma globalJoint (hi : (∫ x, ρ x) = 1) (hm : MapsTo F V U) (hf : ContDiffOn ℝ ∞ F V)
    (hn : Nonchar F u v) : Joint F u v ρ V := by
  classical
  choose W hx hw hj using fun x : V => localJoint F u v ρ hi hm hf hn x x.property
  have hc : (⨆ i, W i) = V := by
    apply le_antisymm (iSup_le hw)
    intro x h
    exact (le_iSup W (⟨x,h⟩ : V)) (hx ⟨x,h⟩)
  intro φ
  obtain ⟨s,p,hp⟩ := Submersion.decompose W hw hc φ
  choose L hl using fun i => hj i (p i)
  let K := tsupport φ ∪ ⋃ i ∈ s, tsupport (p i)
  have hk : IsCompact K := (show IsCompact (tsupport φ) from φ.hasCompactSupport).union
    (s.isCompact_biUnion fun i _ => (p i).hasCompactSupport)
  have hs : K ⊆ V := union_subset φ.tsupport_subset
    (iUnion₂_subset fun i _ => (p i).tsupport_subset.trans (hw i))
  refine ⟨_, (tendsto_finsetSum s (fun i _ => hl i)).congr' ?_⟩
  filter_upwards [tendsto_fst.eventually (smoothOnCompact u ρ
    (hk.image_of_continuousOn (hf.continuousOn.mono hs)) (hm.mono_left hs).image_subset),
    tendsto_snd.eventually (smoothOnCompact v ρ hk hs)] with q h1 h2
  obtain ⟨f,hf',ef⟩ := h1
  obtain ⟨g,hg,eg⟩ := h2
  let T := regularDistribution V (fun x => f (F x) * g x)
  have eq (ψ : TestSpace ℂ V) (hψ : tsupport ψ ⊆ K) :
      T ψ = ∫ x, pair F u v ρ q x * ψ x := by
    unfold T
    rw [Pull.pairing (g := fun x => f (F x) * g x)
      ((hf'.continuous.comp_continuousOn hf.continuousOn).mul hg.continuous.continuousOn)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ tsupport ψ
    · rw [pair, ef (mem_image_of_mem F (hψ h)), eg (hψ h)]
    · simp [image_eq_zero_of_notMem_tsupport h]
  rw [← eq φ subset_union_left, hp, map_sum]
  apply Finset.sum_congr rfl
  intro i hi'
  have he := funext (zeroExtensionProperties d ℂ _ _ (hw i) (p i)).1
  rw [eq _ (by rw [he]; exact fun _ h => Or.inr (mem_iUnion₂.mpr ⟨i,hi',h⟩)), he]

lemma noncharId {z : DistributionSpace ℂ V} (hc : Compatible z v) :
    Nonchar id z v := by
  intro T ht x _ η h
  change (Diagonal.diag d x,η) ∈ wavefrontSetValue T at h
  have hh := tensorWavefront ht _ _ h
  rw [Diagonal.split_diag] at hh
  change (fderiv ℝ (Diagonal.diag d) x).adjoint η ≠ 0
  rw [(Diagonal.diag d).fderiv, Diagonal.adj]
  exact Diagonal.nonzero hc hh.1 hh.2.1 hh.2.2

def value (φ : TestSpace ℂ V) (p : ℝ × ℝ) := ∫ x, pair F u v ρ p x * φ x

lemma jointId {z w : DistributionSpace ℂ V} (hc : Compatible z v) (h : ProductLimit z v w)
    (hi : (∫ x, ρ x) = 1) (φ : TestSpace ℂ V) :
    Tendsto (value id z v ρ φ) scales (𝓝 (w φ)) := by
  obtain ⟨L,hl⟩ := globalJoint id z v ρ hi (mapsTo_id _) contDiffOn_id (noncharId v hc) φ
  have hd : Tendsto (fun t : ℝ => (t,t)) rightZero scales := tendsto_id.prodMk tendsto_id
  have hh : Tendsto (fun t => value id z v ρ φ (t,t)) rightZero (𝓝 L) := hl.comp hd
  have he : w φ = L := tendsto_nhds_unique (h ρ hi φ) (by simpa only [value,pair,sm,id_eq] using hh)
  rw [he]
  exact hl

lemma compare {f g : ℝ × ℝ → ℂ} {a b : ℂ}
    (hf : Tendsto f scales (𝓝 a)) (hg : Tendsto g scales (𝓝 b))
    (hs : ∀ᶠ e in rightZero, ∃ c, Tendsto (fun t => f (e,t)) rightZero (𝓝 c) ∧
      Tendsto (fun t => g (e,t)) rightZero (𝓝 c)) : a = b := by
  by_contra hn
  obtain ⟨A,B,hA,hB,ha,hb,hd⟩ := t2_separation (sub_ne_zero.mpr hn)
  obtain ⟨D,hD,E,hE,hDE⟩ := mem_prod_iff.mp ((hf.sub hg) (hA.mem_nhds ha))
  obtain ⟨e,he,c,hf',hg'⟩ := ((eventually_mem_set.mpr hD).and hs).exists
  have h := hf'.sub hg'
  rw [sub_self] at h
  obtain ⟨t,ht,ht'⟩ := ((eventually_mem_set.mpr hE).and (h.eventually (hB.mem_nhds hb))).exists
  exact disjoint_left.mp hd (hDE (show (e,t) ∈ D ×ˢ E from ⟨he,ht⟩)) ht'

lemma flip {f : ℝ × ℝ → ℂ} {a : ℂ} (h : Tendsto f scales (𝓝 a)) :
    Tendsto (fun p : ℝ × ℝ => f (p.2,p.1)) scales (𝓝 a) :=
  h.comp (tendsto_snd.prodMk tendsto_fst)

variable {u v}
lemma coefficientLeft {z w : DistributionSpace ℂ V} (hc : Compatible z v)
    (h : ProductLimit z v w) (a : SmoothCoefficient ℂ V) :
    ProductLimit (distributionMultiplier a z) v (distributionMultiplier a w) := by
  have hc' : Compatible (distributionMultiplier a z) v :=
    fun x ξ ht => hc x ξ ((singularSupportAndPseudolocality.2.2.2 z).1 a ht)
  obtain ⟨b,hb,_⟩ := (hormanderProduct (U := V)).1 (distributionMultiplier a z) v hc'
  suffices b = distributionMultiplier a w by rwa [← this]
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨r,hn,hi,hs,hm,_⟩ := Diagonal.evenKernel d
  apply compare (flip (jointId v _ hc' hb hm φ))
    (flip (jointId v _ hc h hm (coefficientTestProduct a φ)))
  filter_upwards [smoothOnCompact v (complexKernel r)
    (show IsCompact (tsupport φ) from φ.hasCompactSupport) φ.tsupport_subset] with e he
  obtain ⟨f,hf,ef⟩ := he
  let c : SmoothCoefficient ℂ V := ⟨f,hf.contDiffOn⟩
  let ψ := coefficientTestProduct c φ
  refine ⟨distributionMultiplier a z ψ,?_,?_⟩
  · apply ((regularization V (distributionMultiplier a z) r hn hi hs).2.1 ψ).congr
    intro t
    apply integral_congr_ae
    filter_upwards with x
    change sm (distributionMultiplier a z) (complexKernel r) t x * (f x * φ x) =
      sm (distributionMultiplier a z) (complexKernel r) t x * sm v (complexKernel r) e x * φ x
    by_cases hx : x ∈ tsupport φ
    · rw [ef hx,mul_assoc]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · apply ((regularization V z r hn hi hs).2.1 (coefficientTestProduct a ψ)).congr
    intro t
    apply integral_congr_ae
    filter_upwards with x
    change sm z (complexKernel r) t x * (a.val x * (f x * φ x)) =
      sm z (complexKernel r) t x * sm v (complexKernel r) e x * (a.val x * φ x)
    by_cases hx : x ∈ tsupport φ
    · rw [ef hx]; ring
    · simp [image_eq_zero_of_notMem_tsupport hx]

lemma symmetric {z : DistributionSpace ℂ V} (hc : Compatible z v) : Compatible v z := by
  intro x ξ hv hz
  exact hc x (-ξ) hz (by rwa [neg_neg])

end JointExpansions.ProductProof

namespace JointExpansions.AN19.ProductTransport
open JointExpansions.ProductProof

theorem coefficient_conditional : Expected.coefficient := by
  intro n U u v w hc h a
  exact ⟨coefficientLeft hc h a, Diagonal.swap (coefficientLeft (symmetric hc) (Diagonal.swap h) a)⟩

end JointExpansions.AN19.ProductTransport

namespace JointExpansions.ProductProof
open JointExpansions.AN19.ProductTransport (Compatible)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {d : ℕ} {U V : Opens (Space d)} (F : SmoothChart U V)
    {u v w : DistributionSpace ℂ U}

abbrev pull (z : DistributionSpace ℂ U) : DistributionSpace ℂ V := z.comp F.testTransport

lemma graphAdj (x : Space d) (hx : x ∈ V) (η : Space (d+d)) :
    (fderiv ℝ (graph F.toFun) x).adjoint η =
      (fderiv ℝ F.toFun x).adjoint (splitCoords d d η).1 + (splitCoords d d η).2 := by
  have hd := (splitCoords d d).symm.toContinuousLinearMap.hasFDerivAt.comp x
    ((F.hasFDerivAt hx).prodMk (hasFDerivAt_id x))
  rw [show fderiv ℝ (graph F.toFun) x = _ from hd.fderiv]
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, Diagonal.split_inner, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]

lemma changeIntegral (φ : TestSpace ℂ V) (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f) :
    (∫ x, f (F.toFun x) * φ x) = ∫ x, f x * F.testTransport φ x := by
  have h := F.regular_comp _ F.testTransport_graph f
    (hf.continuous.continuousOn.locallyIntegrableOn U.isOpen.measurableSet)
  exact (Pull.pairing (hf.continuous.comp_continuousOn F.smooth.continuousOn) φ).symm.trans
    ((congrArg (fun z : DistributionSpace ℂ V => z φ) h.symm).trans
      (Pull.pairing hf.continuous.continuousOn (F.testTransport φ)))

lemma mixedLimit (hc : Compatible u v) (h : ProductLimit u v w)
    (hc' : Compatible (pull F u) (pull F v))
    (hn : Nonchar F.toFun u (pull F v)) {b : DistributionSpace ℂ V}
    (hb : ProductLimit (pull F u) (pull F v) b) : b = pull F w := by
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨r,hnn,hi,hs,hm,_⟩ := Diagonal.evenKernel d
  let ρ := complexKernel r
  obtain ⟨L,hl⟩ := globalJoint F.toFun u (pull F v) ρ hm F.mapsTo F.smooth hn φ
  change Tendsto (value F.toFun u (pull F v) ρ φ) scales (𝓝 L) at hl
  refine Eq.trans (b := L) ?_ ?_
  · apply compare (flip (jointId _ _ hc' hb hm φ)) (flip hl)
    filter_upwards [smoothOnCompact (pull F v) ρ
      (show IsCompact (tsupport φ) from φ.hasCompactSupport) φ.tsupport_subset] with e he
    obtain ⟨g,hg,eg⟩ := he
    let ψ := coefficientTestProduct (Ω := V) (𝕜 := ℂ) ⟨g,hg.contDiffOn⟩ φ
    refine ⟨pull F u ψ,?_,?_⟩
    · apply ((regularization V (pull F u) r hnn hi hs).2.1 ψ).congr
      intro t
      apply integral_congr_ae
      filter_upwards with x
      change sm (pull F u) ρ t x * (g x * φ x) =
        sm (pull F u) ρ t x * sm (pull F v) ρ e x * φ x
      by_cases hx : x ∈ tsupport φ
      · rw [eg hx,mul_assoc]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · apply ((regularization U u r hnn hi hs).2.1 (F.testTransport ψ)).congr'
      filter_upwards [smoothOnCompact u ρ (Pull.compactImage F.smooth ψ)
        (F.mapsTo.mono_left ψ.tsupport_subset).image_subset] with t ht
      obtain ⟨f,hf,ef⟩ := ht
      refine Eq.trans ?_ ((changeIntegral F ψ f hf).symm.trans ?_)
      · apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ tsupport ⇑(F.testTransport ψ)
        · exact congrArg (· * F.testTransport ψ x) (ef (F.tsupport_transport_subset ψ hx))
        · simp [image_eq_zero_of_notMem_tsupport hx]
      · apply integral_congr_ae
        filter_upwards with x
        change f (F.toFun x) * (g x * φ x) =
          sm u ρ t (F.toFun x) * sm (pull F v) ρ e x * φ x
        by_cases hx : x ∈ tsupport φ
        case neg => simp [image_eq_zero_of_notMem_tsupport hx]
        rw [eg hx,mul_assoc]
        by_cases hψ : x ∈ tsupport ψ
        · rw [ef (mem_image_of_mem F.toFun hψ)]
        · have hz : g x * φ x = 0 := show ψ x = 0 from image_eq_zero_of_notMem_tsupport hψ
          rw [hz,mul_zero,mul_zero]
  · apply compare hl (jointId _ _ hc h hm (F.testTransport φ))
    filter_upwards [smoothOnCompact u ρ (Pull.compactImage F.smooth φ)
      (F.mapsTo.mono_left φ.tsupport_subset).image_subset] with e he
    obtain ⟨f,hf,ef⟩ := he
    let ψ := coefficientTestProduct (Ω := V) (𝕜 := ℂ)
      ⟨f ∘ F.toFun,hf.comp_contDiffOn F.smooth⟩ φ
    refine ⟨pull F v ψ,?_,?_⟩
    · apply ((regularization V (pull F v) r hnn hi hs).2.1 ψ).congr
      intro t
      apply integral_congr_ae
      filter_upwards with x
      change sm (pull F v) ρ t x * (f (F.toFun x) * φ x) =
        sm u ρ e (F.toFun x) * sm (pull F v) ρ t x * φ x
      by_cases hx : x ∈ tsupport φ
      · rw [ef (mem_image_of_mem F.toFun hx)]; ring
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · apply ((regularization U v r hnn hi hs).2.1 (F.testTransport ψ)).congr
      intro t
      apply integral_congr_ae
      filter_upwards with x
      have heq : F.testTransport ψ x = f x * F.testTransport φ x := by
        rw [F.testTransport_graph ψ, F.testTransport_graph φ]
        by_cases hx : x ∈ U
        · simp only [SmoothChart.transportFunction, indicator_of_mem hx]
          change F.inverseJacobian x • (f (F.toFun (F.invFun x)) * φ (F.invFun x)) = _
          rw [F.right_inv x hx, mul_smul_comm]
        · simp [SmoothChart.transportFunction,hx]
      change sm v ρ t x * F.testTransport ψ x = sm u ρ e x * sm v ρ t x * F.testTransport φ x
      rw [heq]
      by_cases hx : x ∈ tsupport ⇑(F.testTransport φ)
      · rw [ef (F.tsupport_transport_subset φ hx)]; ring
      · simp [image_eq_zero_of_notMem_tsupport hx]

variable (coord : JointExpansions.AN19.Detection.Expected.coordinates)
open JointExpansions.AN19.Coordinate
include coord

lemma chartWF (z : DistributionSpace ℂ U) (x : Space d) (hx : x ∈ V) (ξ : Space d)
    (hξ : ξ ≠ 0) :
    ((x,ξ) ∈ wavefrontSetValue (pull F z) ↔
      (F.toFun x, dualInv (fderiv ℝ F.toFun x) ξ) ∈ wavefrontSetValue z) :=
  (coord F z (pull F z) (fun φ => ⟨F.testTransport φ,F.testTransport_graph φ,rfl⟩) x hx ξ hξ).1

lemma chartCompatible (hc : Compatible u v) : Compatible (pull F u) (pull F v) := by
  intro x ξ hu hv
  have h1 := (chartWF F coord u x hu.1 ξ hu.2.1).mp hu
  have h2 := (chartWF F coord v x hv.1 (-ξ) hv.2.1).mp hv
  rw [map_neg] at h2
  exact hc _ _ h1 h2

lemma graphNonchar (hc : Compatible u v) : Nonchar F.toFun u (pull F v) := by
  intro T ht x hx η h
  have hh := tensorWavefront ht _ _ h
  rw [graph_split] at hh
  obtain ⟨hne,hu,hv⟩ := hh
  rw [graphAdj F x hx]
  let A := fderiv ℝ F.toFun x
  let ξ := (splitCoords d d η).1
  let ζ := (splitCoords d d η).2
  obtain ⟨e,he⟩ := adjoint_equiv A (F.symm.inv_det_ne_zero hx)
  intro hz
  have eq : ζ = -A.adjoint ξ := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
  have hξ : ξ ≠ 0 := by
    intro h0
    have hζ : ζ = 0 := by rw [eq,h0,map_zero,neg_zero]
    exact (hne.resolve_left (not_not.mpr h0)) hζ
  have hζ : ζ ≠ 0 := by
    rw [eq,← he]
    exact neg_ne_zero.mpr (e.map_ne_zero_iff.mpr hξ)
  have hv' := (chartWF F coord v x hx ζ hζ).mp
    (hv.resolve_right (fun h => hζ h.2))
  have hi : dualInv A ζ = -ξ := by
    rw [eq,map_neg]
    unfold dualInv
    rw [← he,ContinuousLinearMap.inverse_equiv]
    exact congrArg Neg.neg (e.symm_apply_apply ξ)
  change (F.toFun x,dualInv A ζ) ∈ wavefrontSetValue v at hv'
  rw [hi] at hv'
  exact hc _ ξ (hu.resolve_right (fun h => hξ h.2)) hv'

end JointExpansions.ProductProof

namespace JointExpansions.AN19.ProductTransport
open JointExpansions.ProductProof

theorem coordinates_conditional (coord : Detection.Expected.coordinates) :
    Expected.coordinates := by
  intro n U V F u v w hc h
  have hc' := chartCompatible F coord hc
  obtain ⟨b,hb,_⟩ := (hormanderProduct (U := V)).1 (pull F u) (pull F v) hc'
  rw [mixedLimit F hc h hc' (graphNonchar F coord hc) hb] at hb
  exact hb

end JointExpansions.AN19.ProductTransport

theorem _root_.«JointExpansions».«AN19».«ProductTransport».«coefficient» : _root_.«JointExpansions».«AN19».«ProductTransport».«Expected».«coefficient» :=
  @_root_.«JointExpansions».«AN19».«ProductTransport».«coefficient_conditional»
theorem _root_.«JointExpansions».«AN19».«ProductTransport».«coordinates» : _root_.«JointExpansions».«AN19».«ProductTransport».«Expected».«coordinates» :=
  @_root_.«JointExpansions».«AN19».«ProductTransport».«coordinates_conditional» (@_root_.«JointExpansions».«AN19».«Detection».«coordinates»)
theorem _root_.«JointExpansions».«AN19».«ProductTransport».«restriction» : _root_.«JointExpansions».«AN19».«ProductTransport».«Expected».«restriction» :=
  @_root_.«JointExpansions».«AN19».«ProductTransport».«restriction_conditional»
