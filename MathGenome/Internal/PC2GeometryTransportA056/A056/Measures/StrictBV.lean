import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.StrictBV
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothConvolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace ContDiff
namespace A056
namespace Strict
variable {n : ℕ} {Ω : Set (E n)} {u : E n → ℝ}

/-- The integral of the derivative vanishes in each direction. Taking the trace
then gives the same conclusion for divergence. -/
lemma divIntegral {Y : E n → E n} (h : ContDiff ℝ 1 Y) (hc : HasCompactSupport Y) :
    (∫ x, divergence Y x) = 0 := by
  let T : (E n →L[ℝ] E n) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.trace ℝ (E n) A.toLinearMap
      map_add' := fun A B => map_add (LinearMap.trace ℝ (E n)) A.toLinearMap B.toLinearMap
      map_smul' := fun c A => map_smul (LinearMap.trace ℝ (E n)) c A.toLinearMap }
  have hd : Integrable (fderiv ℝ Y) :=
    (h.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  have hz : (∫ x, fderiv ℝ Y x) = 0 := by
    ext v : 1
    rw [ContinuousLinearMap.integral_apply hd]
    have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (f := fun _ : E n => (1 : ℝ)) (g := Y) (v := v) (μ := volume)
      (by simp) (by simpa using (hd.apply_continuousLinearMap v))
      (by simpa using h.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
      (fun _ _ => differentiableAt_const _) (fun x _ => h.differentiable one_ne_zero x)
    simpa using he
  change (∫ x, T.toContinuousLinearMap (fderiv ℝ Y x)) = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hd, hz, map_zero]

set_option maxHeartbeats 600000 in
lemma weakGradient (ho : IsOpen Ω) (h : ContDiffOn ℝ ∞ u Ω)
    (hu : IntegrableOn u Ω) (hg : IntegrableOn (gradient u) Ω) :
    HasWeakGradient Ω u (gradient u) := by
  have hl : L1Loc Ω u := fun _ _ hs => hu.mono_set hs
  refine ⟨hl, fun _ _ hs => hg.mono_set hs, fun X ht => ?_⟩
  have hy : ContDiff ℝ 1 (u • X) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport X
    · exact ((h.contDiffAt (ho.mem_nhds (ht.2.2 hx))).of_le (by simp)).smul ht.1.contDiffAt
    · apply (contDiffAt_const (c := (0 : E n))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy'
      simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport X from hy')]
  have hc : HasCompactSupport (u • X) := ht.2.1.smul_left
  have hyi : Integrable (divergence (u • X)) :=
    (BV.divCont hy).integrable_of_hasCompactSupport (hc.mono' fun x hx =>
      not_not.mp fun hn => hx (BV.divZero hn))
  have he : (∫ x in Ω, divergence (u • X) x) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, divIntegral hy hc]
    intro x hx
    apply BV.divZero
    exact fun hm => hx (ht.2.2 (tsupport_smul_subset_right u X hm))
  unfold distributionalGradient
  rw [← zero_sub, ← he, ← integral_sub hyi.integrableOn (BV.intTest hl ht).integrableOn]
  apply setIntegral_congr_fun ho.measurableSet
  intro x hx
  dsimp only
  rw [real_inner_comm, inner_gradient_left, divergence, fderiv_smul
    ((h.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)) (ht.1.differentiable one_ne_zero x)]
  change _ = LinearMap.trace ℝ (E n) (u x • (fderiv ℝ X x).toLinearMap +
    (fderiv ℝ u x).toLinearMap.smulRight (X x)) - _
  rw [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul, divergence, add_sub_cancel_left]
  rfl

lemma variation_le {g : E n → E n} (hg : IntegrableOn g Ω)
    (hw : HasWeakGradient Ω u g) :
    bvVariation u Ω ≤ ENNReal.ofReal (∫ x in Ω, ‖g x‖) := by
  refine iSup_le fun X => iSup_le fun ht => iSup_le fun hb => ENNReal.ofReal_le_ofReal ?_
  have he := hw.2.2 X ht
  unfold distributionalGradient at he
  rw [← neg_eq_iff_eq_neg.mpr he]
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hg.norm
  exact Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hb x))

def Good (Ω : Set (E n)) (u v : E n → ℝ) (ε : ℝ) : Prop :=
  ContDiffOn ℝ ∞ v Ω ∧ IntegrableOn v Ω ∧ IntegrableOn (gradient v) Ω ∧
  (∫ x in Ω, ‖v x - u x‖) ≤ ε ∧
  (∫ x in Ω, ‖gradient v x‖) ≤ (bvVariation u Ω).toReal + 2 * ε

lemma localLimit (hu : IntegrableOn u Ω) {v : ℕ → E n → ℝ}
    (hv : ∀ j, IntegrableOn (v j) Ω)
    (ht : Tendsto (fun j => ∫ x in Ω, ‖v j x - u x‖) atTop (𝓝 0)) :
    TendstoL1Loc Ω v u := by
  refine ⟨fun j _ _ hs => (hv j).mono_set hs, fun _ _ hs => hu.mono_set hs,
    fun K _ hs => squeeze_zero (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_) ht⟩
  exact integral_mono_measure (Measure.restrict_mono hs le_rfl)
    (Eventually.of_forall fun _ => norm_nonneg _) ((hv j).sub hu).norm

lemma limitGradient (hu : IntegrableOn u Ω) (hf : bvVariation u Ω < ⊤)
    {v : ℕ → E n → ℝ} {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hv : ∀ j, Good Ω u (v j) (ε j))
    (hw : ∀ j, HasWeakGradient Ω (v j) (gradient (v j))) :
    Tendsto (fun j => ∫ x in Ω, ‖gradient (v j) x‖) atTop (𝓝 (bvVariation u Ω).toReal) := by
  have hl := localLimit hu (fun j => (hv j).2.1)
    (squeeze_zero (fun j => integral_nonneg fun _ => norm_nonneg _)
      (fun j => (hv j).2.2.2.1) he)
  have hb := (BV.lsc hl (Subset.refl Ω)).trans
    (liminf_le_liminf (Eventually.of_forall fun j => variation_le (hv j).2.2.1 (hw j)))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hn : a < 0
    · exact Eventually.of_forall fun j => hn.trans_le (integral_nonneg fun _ => norm_nonneg _)
    have hlt : ENNReal.ofReal a < bvVariation u Ω := by
      exact lt_of_not_ge fun h => ha.not_ge (by simpa [ENNReal.toReal_ofReal (le_of_not_gt hn)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h)
    filter_upwards [((le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mp hb) _ hlt] with j hj
    exact lt_of_not_ge fun h => hj.not_ge (ENNReal.ofReal_le_ofReal h)
  · intro a ha
    have ht : Tendsto (fun j => (bvVariation u Ω).toReal + 2 * ε j) atTop
        (𝓝 (bvVariation u Ω).toReal) := by
      simpa using (he.const_mul 2).const_add (bvVariation u Ω).toReal
    exact (ht.eventually (gt_mem_nhds ha)).mono fun j hj => lt_of_le_of_lt (hv j).2.2.2.2 hj


lemma of_good (ho : IsOpen Ω) (hu : IntegrableOn u Ω) (hf : bvVariation u Ω < ⊤)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v, Good Ω u v ε) :
    ∃ v : ℕ → E n → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (v j) Ω ∧ MemW11 Ω (v j) ∧
        IntegrableOn (gradient (v j)) Ω ∧ HasWeakGradient Ω (v j) (gradient (v j))) ∧
      Tendsto (fun j => ∫ x in Ω, ‖v j x - u x‖) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in Ω, ‖gradient (v j) x‖) atTop (𝓝 (bvVariation u Ω).toReal) := by
  let ε := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hv using fun j => h (ε j) (by unfold ε; positivity)
  have hw := fun j => weakGradient ho (hv j).1 (hv j).2.1 (hv j).2.2.1
  exact ⟨v, fun j => ⟨(hv j).1, ⟨(hv j).2.1, _, (hv j).2.2.1, hw j⟩,
    (hv j).2.2.1, hw j⟩, squeeze_zero (fun j => integral_nonneg fun _ => norm_nonneg _)
      (fun j => (hv j).2.2.2.1) he, limitGradient hu hf he hv hw⟩

open Smoothing

structure Polar (Ω : Set (E n)) (u : E n → ℝ) where
  ν : Measure Ω
  finite : IsFiniteMeasure ν
  mass : ν univ = bvVariation u Ω
  σ : Ω → E n
  unit : ∀ᵐ x ∂ν, ‖σ x‖ = 1
  pair : ∀ X, IsBVTest Ω X →
    (∫ x, ⟪X x.val, σ x⟫ ∂ν) = distributionalGradient Ω u X

lemma polar (ho : IsOpen Ω) (hu : IntegrableOn u Ω) (hf : bvVariation u Ω < ⊤) :
    Nonempty (Polar Ω u) := by
  haveI := ho.locallyCompactSpace
  have hl : L1Loc Ω u := fun _ _ hs => hu.mono_set hs
  have hb : IsBVLoc Ω u := by
    refine ⟨hl, fun U _ _ hs => lt_of_le_of_lt ?_ hf⟩
    refine iSup_le fun X => iSup_le fun h => iSup_le fun b => ?_
    have hs' := h.2.2.trans (subset_closure.trans hs)
    rw [BV.action_eq _ h.2.2, ← BV.action_eq _ hs']
    exact le_iSup_of_le X (le_iSup_of_le (show IsBVTest Ω X from ⟨h.1,h.2.1,hs'⟩)
      (le_iSup_of_le b le_rfl))
  obtain ⟨μ,hμ⟩ := BV.existsGradient ho hb
  obtain ⟨_,⟨σ,ha,hb',hp⟩,he⟩ := (bvVariation_theorem ho hl).2.1 μ hμ
  have hm : μ.variation univ = bvVariation u Ω := by
    rw [he Ω ho Subset.rfl, show (Subtype.val ⁻¹' Ω : Set Ω) = univ from
      eq_univ_of_forall fun x => x.property]
  refine ⟨⟨μ.variation, ⟨hm.trans_lt hf⟩, hm, σ, hb', fun X ht => ?_⟩⟩
  let f := (BV.testOf ho ht).val
  obtain ⟨W,hW,hs,_,hc⟩ := exists_open_between_and_isCompact_closure
    f.hasCompactSupport.isCompact isOpen_univ (subset_univ _)
  let U : RCOpen Ω := ⟨W,hW,hc⟩
  have hsub : (Subtype.val ⁻¹' tsupport X : Set Ω) ⊆ U.val := by
    rw [← BV.suppEq ho]
    exact hs
  exact (BV.polarPair ha hb' hp f U hs).symm.trans (hμ.2 X ht U hsub)

lemma polarWeak (P : Polar Ω u) (v : E n) :
    weak Ω [v] (byFunction Ω u)
      (fun φ => ∫ x, ⟪φ x.val • v, P.σ x⟫ ∂P.ν) := by
  intro φ hφ hc hs
  let X := φ • (fun _ : E n => v)
  have ht : IsBVTest Ω X := ⟨(hφ.of_le (by simp)).smul contDiff_const,
    hc.smul_right, (tsupport_smul_subset_left φ (fun _ => v)).trans hs⟩
  have he : ∀ y, divergence X y = fderiv ℝ φ y v := by
    intro y
    unfold divergence X
    rw [fderiv_smul (hφ.differentiable (by simp) y) (differentiableAt_const _),
      fderiv_const_apply, smul_zero, zero_add]
    exact LinearMap.trace_smulRight (fderiv ℝ φ y).toLinearMap v
  change (∫ x, ⟪X x.val, P.σ x⟫ ∂P.ν) = _
  rw [P.pair X ht, distributionalGradient, ← integral_neg, byFunction]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp [diff,he,mul_comm]


/-- Test the distributional derivative in the direction of the smoothed gradient. -/
lemma gradient_bound (ho : IsOpen Ω) (hu : IntegrableOn u Ω) (P : Polar Ω u)
    {t : ℝ} (ht : 0 < t) {x : E n} (hx : x ∈ inside Ω t) :
    ‖gradient (smooth (byFunction Ω u) t) x‖ ≤ smooth (byMeasure P.ν) t x := by
  haveI := P.finite
  let v := gradient (smooth (byFunction Ω u) t) x
  obtain ⟨hs,_,hn,_,_,hc,_,_⟩ := scaledMollifier_properties n t ht
  have h := commute Ω _ _ [v] ho (functionSmooth Ω u ho hu.locallyIntegrableOn).1
    (polarWeak P v) t ht hx
  change fderiv ℝ (smooth (byFunction Ω u) t) x v =
    ∫ y, ⟪scaledMollifier n t (x-y.val) • v, P.σ y⟫ ∂P.ν at h
  rw [← inner_gradient_left] at h
  change ⟪v,v⟫ = _ at h
  rw [real_inner_self_eq_norm_sq] at h
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with hz | hz
  · rw [← hz]
    exact (measureSmooth Ω P.ν ho inferInstance).2.2 t ht x hx
  apply le_of_mul_le_mul_right _ hz
  rw [← sq,h]
  unfold smooth byMeasure
  rw [← integral_mul_const]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((int_bounded P.ν (Smoothing.shift hs.continuous hc x)).mul_const ‖v‖)
  filter_upwards [P.unit] with y hy
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hy,mul_one,norm_smul,Real.norm_of_nonneg (hn _)]
  exact le_rfl


structure Cut (Ω : Set (E n)) (ψ : E n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  sub : tsupport ψ ⊆ Ω
  bounds : ∀ x, ψ x ∈ Icc (0 : ℝ) 1

structure Exhaust (Ω : Set (E n)) where
  θ : ℕ → E n → ℝ
  cut : ∀ i, Cut Ω (θ i)
  zero : θ 0 = 0
  mono : ∀ i x, θ i x ≤ θ (i+1) x
  full : ∀ x ∈ Ω, ∃ i, ∀ᶠ y in 𝓝 x, θ i y = 1

/-- Successive differences of these cutoffs form the partition. Two initial
empty compact sets ensure the first cutoff is identically zero. -/
lemma exhaustion (ho : IsOpen Ω) : Nonempty (Exhaust Ω) := by
  haveI := ho.locallyCompactSpace
  let K := (CompactExhaustion.choice Ω).shiftr.shiftr
  let L := fun i => Subtype.val '' K i
  have hc : ∀ i, IsCompact (L i) := fun i => (K.isCompact i).image continuous_subtype_val
  have hs : ∀ i, L i ⊆ interior (L (i+1)) := by
    intro i
    exact (image_mono (K.subset_interior_succ i)).trans (interior_maximal (image_mono interior_subset) (ho.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior))
  choose θ hd hb he h1 using fun i =>
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior (hc i).isClosed (hs i)
  have ht : ∀ i, tsupport (θ i) ⊆ L (i+1) := fun i =>
    closure_minimal ((he i).subset.trans interior_subset) (hc _).isClosed
  have hr : ∀ i x, θ i x ∈ Icc (0 : ℝ) 1 := fun i x => hb i (mem_range_self x)
  refine ⟨⟨θ, fun i => ⟨hd i, (hc _).of_isClosed_subset (isClosed_tsupport _) (ht i),
    (ht i).trans (by rintro _ ⟨x,_,rfl⟩; exact x.property), hr i⟩, ?_, ?_, ?_⟩⟩
  · funext x
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hx' := ht 0 hx
    change x ∈ Subtype.val '' (∅ : Set Ω) at hx'
    simp at hx'
  · intro i x
    by_cases hx : x ∈ tsupport (θ i)
    · rw [(h1 _ _).mp (ht i hx)]
      exact (hr i x).2
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact (hr _ _).1
  · intro x hx
    obtain ⟨i,hi⟩ := K.exists_mem ⟨x,hx⟩
    refine ⟨i+1, ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp (hs i ⟨⟨x,hx⟩,hi,rfl⟩)] with y hy
    exact (h1 _ _).mp hy

def Exhaust.ψ (D : Exhaust Ω) (i : ℕ) := D.θ (i+1) - D.θ i

lemma Exhaust.piece (D : Exhaust Ω) (i : ℕ) : Cut Ω (D.ψ i) := by
  refine ⟨(D.cut _).smooth.sub (D.cut _).smooth, (D.cut _).compact.sub (D.cut _).compact,
    (tsupport_sub _ _).trans (union_subset (D.cut _).sub (D.cut _).sub), fun x => ?_⟩
  exact ⟨sub_nonneg.mpr (D.mono i x), (sub_le_self _ ((D.cut i).bounds x).1).trans
    ((D.cut (i+1)).bounds x).2⟩


lemma sum_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ho : IsOpen Ω) {f : ℕ → E n → F} {g : E n → F} {b : ℕ → ℝ} {C : ℝ}
    (hi : ∀ i, IntegrableOn (f i) Ω)
    (hb : ∀ i, (∫ x in Ω, ‖f i x‖) ≤ b i)
    (hc : ∀ k, ∑ i ∈ Finset.range k, b i ≤ C)
    (ht : ∀ x ∈ Ω, ∀ᶠ k in atTop, ∑ i ∈ Finset.range k, f i x = g x) :
    IntegrableOn g Ω ∧ (∫ x in Ω, ‖g x‖) ≤ C := by
  let μ := (euclideanVolume n).restrict Ω
  let G := fun k x => ∑ i ∈ Finset.range k, f i x
  have hG : ∀ k, Integrable (G k) μ := fun k =>
    integrable_finsetSum _ fun i _ => hi i
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => G k x) atTop (𝓝 (g x)) :=
    (ae_restrict_mem ho.measurableSet).mono fun x hx =>
      tendsto_const_nhds.congr' ((ht x hx).mono fun _ e => e.symm)
  have hle : (∫⁻ x, ‖g x‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    have hn := lintegral_liminf_le' (u := atTop) (fun k => (hG k).1.enorm)
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hn.trans ?_)
    · exact hlim.mono fun x hx => hx.enorm.liminf_eq.symm
    apply liminf_le_of_frequently_le'
    refine Frequently.of_forall fun k => ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hG k)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (hc k)
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => hb i))
    rw [← integral_finsetSum _ (fun i _ => (hi i).norm)]
    exact integral_mono (hG k).norm (integrable_finsetSum _ (fun i _ => (hi i).norm))
      (fun x => norm_sum_le _ _)
  have hg : Integrable g μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ (fun k => (hG k).1) hlim,
      hle.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hg, ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_enorm hg] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by simpa using hc 0)).mp hle

lemma Exhaust.eventual (D : Exhaust Ω) {x : E n} (hx : x ∈ Ω) :
    ∃ m, ∀ᶠ y in 𝓝 x, ∀ k ≥ m, D.θ k y = 1 := by
  obtain ⟨m,hm⟩ := D.full x hx
  refine ⟨m, hm.mono fun y hy k hk => le_antisymm (((D.cut k).bounds y).2) ?_⟩
  rw [← hy]
  exact monotone_nat_of_le_succ (fun i => D.mono i y) hk

def glue (w : ℕ → E n → ℝ) (x : E n) := ∑' i, w i x

lemma Exhaust.stable (D : Exhaust Ω) (w : ℕ → E n → ℝ)
    (hw : ∀ i y, D.ψ i y = 0 → w i y = 0) {x : E n} (hx : x ∈ Ω) :
    ∀ᶠ k in atTop, (glue w =ᶠ[𝓝 x] ∑ i ∈ Finset.range k, w i) ∧
      D.θ k =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨m,hm⟩ := D.eventual hx
  filter_upwards [eventually_ge_atTop m] with k hk
  refine ⟨hm.mono fun y hy => ?_, hm.mono fun y hy => hy k hk⟩
  rw [glue, Finset.sum_apply]
  apply tsum_eq_sum
  intro i hi
  have hmi := hk.trans (le_of_not_gt (mt Finset.mem_range.mpr hi))
  exact hw i y (by simp [Exhaust.ψ, hy i hmi, hy (i+1) (Nat.le_succ_of_le hmi)])


lemma sum_grad (w : ℕ → E n → ℝ) (hw : ∀ i, ContDiff ℝ ∞ (w i)) (k : ℕ) (x : E n) :
    gradient (∑ i ∈ Finset.range k, w i) x = ∑ i ∈ Finset.range k, gradient (w i) x := by
  unfold gradient
  rw [fderiv_sum (fun i _ => (hw i).differentiable (by simp) x), map_sum]

lemma Exhaust.sumψ (D : Exhaust Ω) (k : ℕ) : ∑ i ∈ Finset.range k, D.ψ i = D.θ k := by
  unfold Exhaust.ψ
  rw [Finset.sum_range_sub, D.zero, sub_zero]

lemma int_cut {ψ : E n → ℝ} (h : Cut Ω ψ) (P : Polar Ω u) :
    Integrable (fun x => ψ x.val) P.ν := by
  haveI := P.finite
  apply Integrable.of_bound (h.smooth.continuous.comp continuous_subtype_val).aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by
    simpa [Real.norm_of_nonneg (h.bounds x.val).1] using (h.bounds x.val).2

lemma Exhaust.mass (D : Exhaust Ω) (P : Polar Ω u) (k : ℕ) :
    ∑ i ∈ Finset.range k, byMeasure P.ν (D.ψ i) ≤ (bvVariation u Ω).toReal := by
  haveI := P.finite
  unfold byMeasure
  rw [← integral_finsetSum _ (fun i _ => int_cut (D.piece i) P), ← P.mass]
  have h : (∫ _ : Ω, (1 : ℝ) ∂P.ν) = (P.ν univ).toReal := by simp [Measure.real]
  rw [← h]
  apply integral_mono (integrable_finsetSum _ (fun i _ => int_cut (D.piece i) P))
    (integrable_const _)
  intro x
  dsimp only
  rw [← Finset.sum_apply, D.sumψ]
  exact ((D.cut k).bounds _).2

/-- Subtract the cutoff derivative times the original function before estimating.
These correction terms sum to zero locally where the partition sums to one. -/
structure Piece (P : Polar Ω u) (ψ w : E n → ℝ) (δ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  vanish : ∀ y, ψ y = 0 → w y = 0
  err : IntegrableOn (fun x => w x - ψ x * u x) Ω
  small : (∫ x in Ω, ‖w x - ψ x * u x‖) ≤ δ
  deriv : IntegrableOn (fun x => gradient w x - u x • gradient ψ x) Ω
  cost : (∫ x in Ω, ‖gradient w x - u x • gradient ψ x‖) ≤ byMeasure P.ν ψ + 2 * δ

lemma assemble (ho : IsOpen Ω) (hu : IntegrableOn u Ω) (D : Exhaust Ω) (P : Polar Ω u)
    {ε : ℝ} {δ : ℕ → ℝ} (hδ : ∀ k, ∑ i ∈ Finset.range k, δ i ≤ ε)
    {w : ℕ → E n → ℝ} (hw : ∀ i, Piece P (D.ψ i) (w i) (δ i)) :
    Good Ω u (glue w) ε := by
  have st := fun {x} (hx : x ∈ Ω) => D.stable w (fun i => (hw i).vanish) hx
  have ha : ContDiffOn ℝ ∞ (glue w) Ω := by
    intro x hx
    obtain ⟨k,hk,_⟩ := (st hx).exists
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_ hk)
    simp only [show (∑ i ∈ Finset.range k, w i) = fun y => ∑ i ∈ Finset.range k, w i y
      from funext fun _ => Finset.sum_apply ..]
    exact ContDiffAt.sum fun i _ => (hw i).smooth.contDiffAt
  have he : IntegrableOn (glue w - u) Ω ∧ (∫ x in Ω, ‖glue w x - u x‖) ≤ ε := by
    apply sum_bound ho (fun i => (hw i).err) (fun i => (hw i).small) hδ
    intro x hx
    filter_upwards [st hx] with k hk
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_apply, D.sumψ,
      Pi.sub_apply, hk.1.eq_of_nhds, hk.2.eq_of_nhds, one_mul]
  have hb : ∀ k, ∑ i ∈ Finset.range k, (byMeasure P.ν (D.ψ i) + 2 * δ i) ≤
      (bvVariation u Ω).toReal + 2 * ε := by
    intro k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (D.mass P k) (mul_le_mul_of_nonneg_left (hδ k) (by norm_num))
  have hg : IntegrableOn (gradient (glue w)) Ω ∧
      (∫ x in Ω, ‖gradient (glue w) x‖) ≤ (bvVariation u Ω).toReal + 2 * ε := by
    apply sum_bound ho (fun i => (hw i).deriv) (fun i => (hw i).cost) hb
    intro x hx
    filter_upwards [st hx] with k hk
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← sum_grad w (fun i => (hw i).smooth),
      ← sum_grad D.ψ (fun i => (D.piece i).smooth), D.sumψ, hk.2.gradient_eq, hk.1.gradient_eq]
    simp [gradient]
  exact ⟨ha, by simpa using he.1.add hu, hg.1, he.2, hg.2⟩


lemma grad_cont {f : E n → ℝ} (h : ContDiff ℝ ∞ f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (h.continuous_fderiv (by simp))

lemma grad_product {f ψ : E n → ℝ} (hp : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f)
    (x : E n) :
    gradient (ψ * f) x - u x • gradient ψ x =
      ψ x • gradient f x + (f x - u x) • gradient ψ x := by
  unfold gradient
  rw [fderiv_mul (hp.differentiable (by simp) x) (hf.differentiable (by simp) x),
    map_add, map_smul, map_smul, sub_smul, add_sub_assoc]

lemma grad_zero {ψ : E n → ℝ} {x : E n} (h : x ∉ tsupport ψ) : gradient ψ x = 0 := by
  have e : fderiv ℝ ψ x = 0 := not_not.mp fun he => h (support_fderiv_subset ℝ he)
  simp [gradient,e]

lemma localize {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (E n)} (hs : K ⊆ Ω) (g : E n → F)
    (hz : ∀ x ∉ K, g x = 0) {B : E n → ℝ} (hb : IntegrableOn B K)
    (hm : AEStronglyMeasurable g (volume.restrict K))
    (hle : ∀ x ∈ K, ‖g x‖ ≤ B x) (hk : MeasurableSet K) :
    IntegrableOn g Ω ∧ (∫ x in Ω, ‖g x‖) ≤ ∫ x in K, B x := by
  have hle' := (ae_restrict_mem (μ := volume) hk).mono hle
  have hi : IntegrableOn g K := hb.mono' hm hle'
  have hi' : Integrable g := (integrableOn_iff_integrable_of_support_subset
    (show Function.support g ⊆ K from fun x h => not_not.mp fun hn => h (hz x hn))).mp hi
  refine ⟨hi'.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [hz x (mt (@hs x) hx)]), ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := K) (f := fun x => ‖g x‖) (fun x hx => by simp [hz x hx])]
  exact integral_mono_ae hi.norm hb hle'

lemma smooth_global (ho : IsOpen Ω) (hu : IntegrableOn u Ω) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (smooth (byFunction Ω u) t) := by
  rw [smooth_eq_conv Ω ho.measurableSet]
  obtain ⟨hs,_,_,_,_,hc,_,_⟩ := scaledMollifier_properties n t ht
  exact hc.contDiff_convolution_left _ hs (hu.integrable_indicator ho.measurableSet).locallyIntegrable

lemma error_limit (ho : IsOpen Ω) (hu : IntegrableOn u Ω) {K : Set (E n)}
    (hk : IsCompact K) (hs : K ⊆ Ω) :
    Tendsto (fun t => ∫ x in K, ‖smooth (byFunction Ω u) t x - u x‖) (𝓝[>] 0) (𝓝 0) := by
  have hl := localLp Ω u 1 ho le_rfl (by simp)
    (fun _ _ h => memLp_one_iff_integrable.mpr (hu.mono_set h)) K hk hs
  have h := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hl
  rw [ENNReal.toReal_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hi := (((smooth_global ho hu ht).continuous.continuousOn.integrableOn_compact hk).sub (hu.mono_set hs))
  dsimp only [Function.comp_apply]
  rw [eLpNorm_one_eq_lintegral_enorm hi.1 , ← integral_norm_eq_lintegral_enorm hi.1]
  rfl


open Metric

/-- Local L¹ convergence and vague convergence give a common radius for this piece. -/
lemma choose_radius (ho : IsOpen Ω) (hu : IntegrableOn u Ω) (P : Polar Ω u)
    {ψ : E n → ℝ} (hp : Cut Ω ψ) {δ : ℝ} (hd : 0 < δ) (C : ℝ) :
    ∃ t : ℝ, 0 < t ∧ tsupport ψ ⊆ inside Ω t ∧
      C * (∫ x in tsupport ψ, ‖smooth (byFunction Ω u) t x - u x‖) ≤ δ ∧
      byFunction Ω (smooth (byMeasure P.ν) t) ψ ≤ byMeasure P.ν ψ + δ := by
  haveI := P.finite
  obtain ⟨r,hr,hro⟩ := hp.compact.isCompact.exists_cthickening_subset_open ho hp.sub
  have h1 := (error_limit ho hu hp.compact hp.sub).const_mul C
  rw [mul_zero] at h1
  have h2 := (measureSmooth Ω P.ν ho inferInstance).2.1 ψ hp.smooth.continuous hp.compact hp.sub
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr),
    h1.eventually (gt_mem_nhds hd), h2.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd))] with t ht htr he hm
  exact ⟨ht, fun x hx => (closedBall_subset_closedBall (le_of_lt htr)).trans
    ((closedBall_subset_cthickening hx r).trans hro),he.le,hm.le⟩

lemma measure_integral (P : Polar Ω u) {ψ : E n → ℝ} (hp : Cut Ω ψ) (t : ℝ) :
    (∫ x in tsupport ψ, ψ x * smooth (byMeasure P.ν) t x) =
      byFunction Ω (smooth (byMeasure P.ν) t) ψ := by
  simp only [byFunction, smul_eq_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hp.sub x) hx), zero_mul])]


set_option maxHeartbeats 600000 in
lemma exists_piece (ho : IsOpen Ω) (hu : IntegrableOn u Ω) (P : Polar Ω u)
    {ψ : E n → ℝ} (hp : Cut Ω ψ) {δ : ℝ} (hd : 0 < δ) :
    ∃ w, Piece P ψ w δ := by
  haveI := P.finite
  let K := tsupport ψ
  have hk : IsCompact K := hp.compact
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (grad_cont hp.smooth).continuousOn
  let C := max 1 B
  obtain ⟨t,ht,hs,he,hm⟩ := choose_radius ho hu P hp hd C
  let f := smooth (byFunction Ω u) t
  let M := smooth (byMeasure P.ν) t
  have hf : ContDiff ℝ ∞ f := smooth_global ho hu ht
  have hw : ContDiff ℝ ∞ (ψ * f) := hp.smooth.mul hf
  have hM : ContinuousOn M K := ((measureSmooth Ω P.ν ho inferInstance).1 t ht).1.continuousOn.mono hs
  have hi : IntegrableOn (fun x => ψ x * M x) K :=
    (hp.smooth.continuous.continuousOn.mul hM).integrableOn_compact hk
  have hu' := hu.mono_set hp.sub
  have herr : IntegrableOn (fun x => C * ‖f x - u x‖) K :=
    ((hf.continuous.continuousOn.integrableOn_compact hk).sub hu').norm.const_mul _
  have hsmall : (∫ x in K, C * ‖f x - u x‖) ≤ δ := by
    rw [integral_const_mul]
    exact he
  have ha := localize hp.sub (fun x => (ψ * f) x - ψ x * u x)
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) herr
    (hw.continuous.aestronglyMeasurable.sub
      (hp.smooth.continuous.aestronglyMeasurable.mul hu'.1)) (by
        intro x _
        rw [Pi.mul_apply, ← mul_sub, norm_mul, Real.norm_of_nonneg (hp.bounds x).1]
        exact mul_le_mul_of_nonneg_right ((hp.bounds x).2.trans (le_max_left _ B))
          (norm_nonneg _)) hk.measurableSet
  have hg := localize hp.sub (fun x => gradient (ψ * f) x - u x • gradient ψ x)
    (fun x hx => by
      rw [grad_product hp.smooth hf, grad_zero hx, image_eq_zero_of_notMem_tsupport hx]
      simp)
    (hi.add herr)
    ((grad_cont hw).aestronglyMeasurable.sub
      (hu'.1.smul (grad_cont hp.smooth).aestronglyMeasurable)) (by
        intro x hx
        rw [grad_product hp.smooth hf,Pi.add_apply]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul,Real.norm_of_nonneg (hp.bounds x).1]
          exact mul_le_mul_of_nonneg_left (gradient_bound ho hu P ht (hs hx)) (hp.bounds x).1
        · rw [norm_smul,mul_comm]
          exact mul_le_mul_of_nonneg_right ((hB x hx).trans (le_max_right 1 B)) (norm_nonneg _))
    hk.measurableSet
  refine ⟨ψ * f,hw,fun y hy => by simp [hy],ha.1,ha.2.trans hsmall,hg.1,hg.2.trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi herr, measure_integral P hp t]
  exact (add_le_add hm hsmall).trans_eq (by ring)

end Strict

open Strict in
/-- Strict approximation on an arbitrary open Euclidean domain. -/
theorem strictBV : strictBVSpec := by
  intro n Ω ho u hu hf
  obtain ⟨P⟩ := polar ho hu hf
  obtain ⟨D⟩ := exhaustion ho
  apply of_good ho hu hf
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := (countable_univ (α := ℕ)).exists_pos_forall_sum_le hε
  choose w hw using fun i => exists_piece ho hu P (D.piece i) (hδ i)
  exact ⟨glue w, assemble ho hu D P (fun k => hs (Finset.range k) (subset_univ _)) hw⟩

end A056

