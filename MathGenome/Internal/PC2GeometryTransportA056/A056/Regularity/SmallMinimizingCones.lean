import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmallMinimizingCones
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_LINK_FLAT
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_PERIMETER_SPLITTING
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PlanarCone
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.UnitPlaneRegularPoint
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MinimizingLineBoundary
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.BVProduct
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MassRatioData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TranslationSpine
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_WEAK

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_LINK_FLAT
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_PERIMETER_SPLITTING
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PlanarCone
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.UnitPlaneRegularPoint
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal CompactlySupported InnerProductSpace ContDiff
namespace A056.SmallCones
open BVProduct

variable {n m : ℕ} {s t : Set (E n)} {V : Varifold (univ : Set (E n)) m}

lemma polar_change {μ : Measure (Whole n)} {ν : Whole n → E n}
    (hp : IsOutwardPolar t μ ν) (he : characteristic t =ᵐ[volume] characteristic s)
    (hs : GloballyMinimizesPerimeter s) : IsOutwardPolar s μ ν := by
  obtain ⟨ha,hu,D,hD,hd,hp⟩ := hp
  refine ⟨ha,hu,D,⟨hs.2.2.1.1,?_⟩,hd,hp⟩
  intro X hX W hw
  rw [hD.2 X hX W hw,distributionalGradient,distributionalGradient]
  exact congrArg Neg.neg (integral_congr_ae
    ((ae_restrict_of_ae he).mono fun x hx => by dsimp; rw [hx]))

/-- Uniqueness of the unit graph measure for any choice of outward polar. -/
lemma graph_eq (hv : V.IsUnitBoundary s) {μ : Measure (Whole n)} {ν : Whole n → E n}
    (hp : IsOutwardPolar s μ ν) {T : Whole n → G n m}
    (ht : ∀ᵐ x ∂μ, ∀ z, (T x).val z = z - ⟪ν x,z⟫ • ν x) :
    V.val = μ.map (fun x => (x,T x)) := by
  obtain ⟨_,a,Q,ha,_,hq,hv⟩ := hv
  have hw : V.weight = μ := by
    obtain ⟨D,hd,he,_⟩ := ha.2.2
    obtain ⟨B,hb,hf,_⟩ := hp.2.2
    rw [he,hf,Reduced.gradientUnique isOpen_univ hd hb]
  subst μ
  have := (GrassmannPush.weight_radon V).2.1
  have e := (Reduced.independence isOpen_univ ha ν hp).2
  rw [hv]
  apply Measure.map_congr
  filter_upwards [Surface.carried isOpen_univ ha, Surface.carried isOpen_univ hp,hq,ht]
    with x hx hy hq ht
  have h := hx.2.trans ((congrFun e x.val).trans hy.2.symm)
  exact Prod.ext rfl (Subtype.ext (ContinuousLinearMap.ext fun z => by
    change (Q x).val z = (T x).val z
    rw [hq,ht,h]))

lemma unique (hv : V.IsUnitBoundary s) (hs : GloballyMinimizesPerimeter s)
    {W : Varifold (univ : Set (E n)) m} (hw : W.IsUnitBoundary t)
    (he : characteristic t =ᵐ[volume] characteristic s) : W.val = V.val := by
  obtain ⟨_,ν,T,hp,_,ht,h⟩ := hw
  exact h.trans (graph_eq hv (polar_change hp he hs) ht).symm

/-- Identify the entire boundary measure of an a.e. half-space, including dimension zero. -/
lemma plane {s : Set (E (m+1))} (hs : GloballyMinimizesPerimeter s)
    {e : E (m+1)} (he : ‖e‖ = 1) (ha : s =ᵐ[volume] {x | ⟪x,e⟫ < 0}) :
    ∃ P : G (m+1) m, (planeSubspace P : Set (E (m+1))) = {x | ⟪x,e⟫ = 0} ∧
      ∀ W : Varifold (univ : Set (E (m+1))) m, W.IsUnitBoundary s →
        W.val.map (Prod.map Subtype.val id) =
          ((H m).restrict (planeSubspace P : Set (E (m+1)))).map (fun y => (y,P)) := by
  let L := (ℝ ∙ e)ᗮ
  have : Fact (Module.finrank ℝ (E (m+1)) = m+1) := ⟨by simp [E]⟩
  let P : G (m+1) m := ⟨L.starProjection,isStarProjection_starProjection,by
    rw [Submodule.range_starProjection]
    exact Submodule.finrank_orthogonal_span_singleton
      (norm_ne_zero_iff.mp (by rw [he]; norm_num))⟩
  have hL : (planeSubspace P : Set (E (m+1))) = {x | ⟪x,e⟫ = 0} := by
    change (L.starProjection.range : Set (E (m+1))) = _
    rw [Submodule.range_starProjection]
    ext x
    simp [L,Submodule.mem_orthogonal_singleton_iff_inner_left]
  refine ⟨P,hL,fun W hw => ?_⟩
  obtain ⟨_,μ,hμ,_,hp⟩ := PerimeterScaling.halfSpace e he
  simp only [Nat.add_sub_cancel] at hμ
  have H' := graph_eq hw (polar_change hp (PerimeterLimit.charAE ha.symm) hs)
    (T := fun _ => P) (Eventually.of_forall fun _ => PerimeterTransport.projection he hL)
  rw [H',hL,← hμ,Measure.map_map (measurable_subtype_coe.prodMap measurable_id)
    (show Measurable (fun x : Whole (m+1) => (x,P)) from measurable_id.prodMk measurable_const),
    Measure.map_map (show Measurable (fun y : E (m+1) => (y,P)) from
      measurable_id.prodMk measurable_const)
      measurable_subtype_coe]
  rfl

lemma expand {U : Set (E n)} (hu : U = univ) {W : Varifold U m} (hw : W.IsUnitBoundary t) :
    ∃ B : Varifold (univ : Set (E n)) m, B.IsUnitBoundary t ∧
      B.val = W.val.map (fun z => (⟨z.1.val,mem_univ _⟩,z.2)) := by
  subst U
  exact ⟨W,hw,Measure.map_id.symm⟩

lemma zoom (hv : V.IsUnitBoundary s) (hs : GloballyMinimizesPerimeter s)
    (a : E n) {r : ℝ} (hr : 0 < r) :
    ∃ B : Varifold (univ : Set (E n)) m, B.IsUnitBoundary (η a r '' s) ∧
      B.val = V.ambientRescale a r hr := by
  obtain ⟨ν,_,hp,_⟩ := hv.2
  have hf : ContDiff ℝ ∞ (η a r) := by unfold η; fun_prop
  have hg : ContDiff ℝ ∞ (fun y : E n => r • y + a) := by fun_prop
  obtain ⟨_,W,_,hw,he,_⟩ := PerimeterTransport.transport (V.rescaleDiffeo a r hr)
    hf.contDiffOn hg.contDiffOn hs.2.1 hv hp
  rw [inter_univ] at hw
  have hu : η a r '' (univ : Set (E n)) = univ :=
    eq_univ_of_forall fun x => ⟨r • x + a,trivial,by simp [η,inv_smul_smul₀ hr.ne']⟩
  obtain ⟨B,hB,h⟩ := expand hu hw
  rw [he] at h
  exact ⟨B,hB,h⟩

/-- Dilation invariance of the characteristic function passes to the unit varifold. -/
lemma cone (hv : V.IsUnitBoundary s) (hs : GloballyMinimizesPerimeter s)
    (hc : IsSetCone s) : V.IsCone := by
  intro r hr
  obtain ⟨B,hB,h⟩ := zoom hv hs 0 hr
  rw [← h]
  apply unique hv hs hB
  filter_upwards [hc.2 r hr] with x hx
  refine Eq.trans ?_ hx
  have e : x ∈ η 0 r '' s ↔ r • x ∈ s := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [η,smul_inv_smul₀ hr.ne'] using hy
    · exact fun hy => ⟨_,hy,by simp [η,inv_smul_smul₀ hr.ne']⟩
  by_cases hy : x ∈ η 0 r '' s
  · simp [characteristic,hy,e.mp hy]
  · simp [characteristic,hy,mt e.mpr hy]

lemma mass_eq (hv : V.IsUnitBoundary s) {U : Set (E n)} (ho : IsOpen U) :
    perimeter s U = V.weight (Subtype.val ⁻¹' U) := by
  obtain ⟨_,_,_,⟨_,_,D,hD,h,_⟩,_⟩ := hv
  rw [h]
  exact (bvVariation_theorem isOpen_univ hD.1).2.1 D hD |>.2.2 U ho (subset_univ _)

lemma nonzero (hv : V.IsUnitBoundary s) : perimeter s univ ≠ 0 ↔ V.val ≠ 0 := by
  rw [mass_eq hv isOpen_univ,preimage_univ,
    Measure.measure_univ_ne_zero,Varifold.weight,Measure.map_ne_zero_iff measurable_fst.aemeasurable]

lemma ball_mass (a : E n) {r : ℝ} (hr : 0 < r)
    {W : Varifold (univ : Set (E n)) m} (hw : W.val = V.ambientRescale a r hr)
    (R : ℝ) (hR : 0 < R) :
    W.ballMass 0 R = V.massRatio a (R*r) * ENNReal.ofReal R ^ m := by
  have h : W.ambientWeight = blowUp m V.ambientWeight a r := by
    let i : GrassmannBundle (η a r '' univ) m → GrassmannBundle (univ : Set (E n)) m :=
      fun z => (⟨z.1.val,mem_univ _⟩,z.2)
    have hi : Measurable i :=
      (measurable_subtype_coe.comp measurable_fst).subtype_mk.prodMk measurable_snd
    unfold Varifold.ambientWeight Varifold.weight
    rw [Measure.map_map measurable_subtype_coe measurable_fst,hw,Varifold.ambientRescale,
      Measure.map_map (measurable_subtype_coe.comp measurable_fst) hi]
    exact V.rescale_weight a r hr
  unfold Varifold.massRatio Varifold.ballMass
  rw [h,blowUp,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (show Measurable (η a r) from (PerimeterScaling.zoom a hr).measurable) measurableSet_ball,
    PerimeterLimit.ballEq a hr,ENNReal.ofReal_mul hR.le,mul_pow,
    ← ENNReal.div_eq_inv_mul]
  apply (ENNReal.mul_left_inj (show ENNReal.ofReal r ^ m ≠ 0 by positivity)
    (by finiteness)).mp
  rw [ENNReal.div_mul_cancel (by positivity) (by finiteness),mul_assoc,
    ENNReal.div_mul_cancel (by positivity) (by finiteness)]

/-- Uniform local bounds follow from the mass ratio bound at every center of a stationary cone. -/
lemma tangent (hm : 1 ≤ m) (hv : V.IsUnitBoundary s) (hs : GloballyMinimizesPerimeter s)
    (hc : V.IsCone) (a : E n) :
    ∃ T, V.IsTangentVarifold a T := by
  let r : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hr (i) : 0 < r i := by unfold r; positivity
  have hl : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose B _ hb using fun i => zoom hv hs a (hr i)
  have hbound (K : Set (Whole n)) (hk : IsCompact K) : (⨆ i, (B i).weight K) < ⊤ := by
    obtain ⟨R,hR,hK⟩ := (hk.image continuous_subtype_val).isBounded.subset_ball_lt 0 0
    refine lt_of_le_of_lt (b := V.ballMass 0 1 * ENNReal.ofReal R ^ m)
      (iSup_le fun i => ?_) (ENNReal.mul_lt_top
        (lt_top_iff_ne_top.mpr (V.ballMass_finite 0 ⟨hm,trivial,one_pos,subset_univ _⟩)) (by finiteness))
    have h : (B i).weight K ≤ (B i).ballMass 0 R := by
      rw [Varifold.ballMass,Varifold.ambientWeight,
        Measure.map_apply measurable_subtype_coe measurableSet_ball]
      exact measure_mono (image_subset_iff.mp hK)
    rw [ball_mass a (hr i) (hb i) R hR] at h
    exact h.trans (mul_le_mul_left (Varifold.SpineProof.upper V hm
      (PerimeterStationarity.stationary hs hv) hc a _ (mul_pos hR (hr i))) _)
  obtain ⟨φ,T,hφ,ht,_⟩ := Varifold.weakCompactness hm V.property.2.1 isOpen_univ B hbound
  refine ⟨T,mem_univ _,r ∘ φ,fun i => hr (φ i),hl.comp hφ.tendsto_atTop,?_,?_⟩
  · intro f
    exact Eventually.of_forall fun i z _ =>
      ⟨r (φ i) • z.1.val + a,trivial,by simp [η,inv_smul_smul₀ (hr (φ i)).ne']⟩
  · intro f
    refine (ht f).congr' (Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply,hb]

/-- Extend both sides of the convergence to the ambient Grassmann bundle. -/
lemma bundle_limit {a : E n} {r : ℕ → ℝ} {hr : ∀ i, 0 < r i}
    {T : Varifold (univ : Set (E n)) m} (ht : V.RescalesTo a r hr T) :
    A056.VaguelyConverges atTop
      (fun i => (V.rescale a (r i) (hr i)).map (Prod.map Subtype.val id))
      (T.val.map (Prod.map Subtype.val id)) := by
  let e := (Homeomorph.Set.univ (E n)).prodCongr (Homeomorph.refl (G n m))
  intro f
  let g : C_c(GrassmannBundle (univ : Set (E n)) m,ℝ) :=
    ⟨⟨f ∘ e,f.continuous.comp e.continuous⟩,f.hasCompactSupport.comp_isClosedEmbedding
      e.isClosedEmbedding⟩
  have h := ht.2 g
  rw [integral_map (measurable_subtype_coe.prodMap measurable_id).aemeasurable
    (show Continuous (⇑f) from f.continuous).aestronglyMeasurable]
  refine h.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  have hj : Measurable (fun z : GrassmannBundle (η a (r i) '' univ) m =>
      ((⟨z.1.val,mem_univ _⟩ : Whole n),z.2)) :=
    (measurable_subtype_coe.comp measurable_fst).subtype_mk.prodMk measurable_snd
  rw [Varifold.ambientRescale,integral_map hj.aemeasurable
    (show Continuous (⇑g) from g.continuous).aestronglyMeasurable,integral_map
      (measurable_subtype_coe.prodMap measurable_id).aemeasurable (show Continuous (⇑f) from f.continuous).aestronglyMeasurable]
  rfl

def Half (s : Set (E n)) : Prop := ∃ e : E n, ‖e‖ = 1 ∧ s =ᵐ[volume] {x | ⟪x,e⟫ < 0}

lemma line {s : Set (E 1)} (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    (hn : perimeter s univ ≠ 0) : Half s := by
  obtain ⟨p,_,_,h,hp⟩ := minimizingLineBoundary hs hn
  let e : E 1 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hi (x : E 1) : ⟪x,e⟫ = x 0 := by simp [e,EuclideanSpace.inner_single_right]
  rw [hp hc] at h
  rcases h with h|h
  · exact ⟨e,he,by simpa [hi] using h⟩
  refine ⟨-e,by simp [he],h.trans ?_⟩
  have hn : ∀ᵐ x : E 1 ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with x hx
  have h0 : x 0 ≠ 0 := fun heq => hx (Jumps.coord.injective
    (show Jumps.coord x = Jumps.coord 0 by rw [map_zero]; exact heq))
  apply propext
  simp [hi,le_iff_lt_or_eq,Ne.symm h0]

lemma planar {s : Set (E 2)} (base : PlanarConeSpec.conclusion)
    (hs : GloballyMinimizesPerimeter s) (hc : IsSetCone s)
    (hn : perimeter s univ ≠ 0) : Half s := by
  obtain ⟨C,hC⟩ := PerimeterTransport.existence (m := 1) isOpen_univ hs.2.1 hs.2.2.1
  apply base hs hc
  rw [mass_eq hC isOpen_ball,
    ← Measure.map_apply measurable_subtype_coe measurableSet_ball]
  change 0 < C.ballMass 0 1
  by_contra! hz
  have hzero : C.ambientWeight univ = 0 := by
    refine (congrArg C.ambientWeight (iUnion_ball_nat_succ (0 : E 2)).symm).trans ?_
    apply measure_iUnion_null
    intro i
    have hr : 0 < (i : ℝ) + 1 := by positivity
    have h := Varifold.SpineProof.origin C (cone hC hs hc) _ hr
    rw [Varifold.massRatio,hz.antisymm bot_le] at h
    have H := ENNReal.div_mul_cancel (show ENNReal.ofReal ((i : ℝ)+1) ^ 1 ≠ 0 by positivity)
      (by finiteness) (b := C.ballMass 0 ((i : ℝ)+1))
    rw [h,zero_mul] at H
    exact H.symm
  rw [Measure.measure_univ_eq_zero,Varifold.ambientWeight,
    Measure.map_eq_zero_iff measurable_subtype_coe.aemeasurable,Varifold.weight,
    Measure.map_eq_zero_iff measurable_fst.aemeasurable] at hzero
  exact (nonzero hC).mp hn hzero

lemma lift_half {k : ℕ} (L : Submodule ℝ (E n)) (J : E k ≃ₗᵢ[ℝ] ↥Lᗮ)
    {u : Set (E k)} (he : characteristic s =ᵐ[volume] characteristic u ∘ projection L J)
    (hu : Half u) : Half s := by
  obtain ⟨e,hn,ha⟩ := hu
  refine ⟨(J e).val, (J.norm_map e).trans hn, ?_⟩
  have emb : MeasurableEmbedding (assemble L J) := (coords L J).measurableEmbedding
  rw [← (mp L J).map_eq]
  apply emb.ae_map_iff.mpr
  filter_upwards [(mp L J).quasiMeasurePreserving.ae he,
    Measure.quasiMeasurePreserving_snd.ae ha] with p hp hy
  rcases p with ⟨b,y⟩
  simp only [Function.comp_apply,proj_add] at hp
  have h : assemble L J (b,y) ∈ s ↔ y ∈ u := by
    by_cases hx : assemble L J (b,y) ∈ s <;> by_cases hz : y ∈ u <;>
      simp [characteristic,hx,hz] at hp ⊢
  apply propext
  change assemble L J (b,y) ∈ s ↔ ⟪assemble L J (b,y),(J e).val⟫ < 0
  rw [h,← pr_inner]
  change y ∈ u ↔ ⟪projection L J (assemble L J (b,y)),e⟫ < 0
  rw [proj_add]
  exact iff_of_eq hy

/-- Vanishing variation on the section would kill the product perimeter measure. -/
lemma section_ne {k : ℕ} {L : Submodule ℝ (E n)} {J : E k ≃ₗᵢ[ℝ] ↥Lᗮ}
    {u : Set (E k)} (hv : V.IsUnitBoundary s) (hn : V.val ≠ 0)
    (hb : ProductBoundary L J s u) : perimeter u univ ≠ 0 := by
  obtain ⟨μ,ν,hu,hs,_⟩ := hb
  obtain ⟨_,_,D,hD,hμ,_⟩ := hu
  obtain ⟨_,_,B,hB,hm,_⟩ := hs
  intro h
  have h0 : μ = 0 := by
    rw [← Measure.measure_univ_eq_zero,hμ]
    rw [show perimeter u univ = D.variation (Subtype.val ⁻¹' univ) from
      (bvVariation_theorem isOpen_univ hD.1).2.1 D hD |>.2.2 univ isOpen_univ (subset_univ _),
      preimage_univ] at h
    exact h
  apply (nonzero hv).mpr hn
  rw [show perimeter s univ = B.variation (Subtype.val ⁻¹' univ) from
    (bvVariation_theorem isOpen_univ hB.1).2.1 B hB |>.2.2 univ isOpen_univ (subset_univ _),
    ← hm,h0,Measure.prod_zero,Measure.map_zero,Measure.coe_zero,Pi.zero_apply]

def Classify (m : ℕ) : Prop :=
  ∀ {s : Set (E (m+1))}, GloballyMinimizesPerimeter s → IsSetCone s →
    perimeter s univ ≠ 0 → Half s

/-- Split one radial direction from the tangent at each off-origin support point. -/
lemma step (flat : linkFlatSpec) (split : PerimeterSplittingSpec.split)
    (tan : PerimeterSplittingSpec.tangent) (trans : PerimeterSplittingSpec.translations)
    (reg : UnitPlaneRegularPointSpec.regular) (hm : 2 ≤ m+1) (h6 : m+1 ≤ 6)
    (ih : Classify m) : Classify (m+1) := by
  intro s hs hc hn
  obtain ⟨C,hC⟩ := PerimeterTransport.existence (m := m+1) isOpen_univ hs.2.1 hs.2.2.1
  have hcone := cone hC hs hc
  have pos : 1 ≤ m+1 := Nat.succ_pos _
  have smooth : ∀ y ∈ C.M, y.val ≠ 0 → IsSmoothSupportPoint (m+1) C.weight y := by
    intro y hy hne
    obtain ⟨T,ht⟩ := tangent pos hC hs hcone y.val
    obtain ⟨_,r,hr,hl,hw⟩ := ht
    obtain ⟨_,F,_,hF,hFc,hT,hTn,_⟩ := tan pos hs C T hC y hy r hr hl hw
    let L := ℝ ∙ y.val
    have : Fact (Module.finrank ℝ (E (m+1+1)) = m+1+1) := ⟨by simp [E]⟩
    have hd : Module.finrank ℝ ↥Lᗮ = m+1 :=
      Submodule.finrank_orthogonal_span_singleton hne
    let J : E (m+1) ≃ₗᵢ[ℝ] ↥Lᗮ :=
      ((stdOrthonormalBasis ℝ ↥Lᗮ).reindex (finCongr hd)).repr.symm
    have hi : ∀ v ∈ L, T.TranslationInvariant v := by
      intro v hv
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact trans C T y.val hcone ⟨trivial,r,hr,hl,hw⟩ a
    obtain ⟨u,hu,he,huc,hb⟩ := split pos hF T hT (cone hT hF hFc) L J hi
    have hhalf := ih hu (huc hFc) (section_ne hT hTn hb)
    obtain ⟨e,he',ha⟩ := lift_half L J he hhalf
    obtain ⟨P,_,hp⟩ := plane hF he' ha
    apply reg pos hs hC y hy P r hr hl
    rw [← hp T hT]
    exact bundle_limit hw
  obtain ⟨e,he,_,ha⟩ := flat hm h6 hs hC ((nonzero hC).mp hn) hcone smooth
  exact ⟨e,he,ha.mono fun _ h => propext h⟩

end A056.SmallCones

namespace A056
open SmallCones

theorem smallMinimizingCones_conditional
    (flat : linkFlatSpec) (split : PerimeterSplittingSpec.split)
    (tan : PerimeterSplittingSpec.tangent) (trans : PerimeterSplittingSpec.translations)
    (base : PlanarConeSpec.conclusion) (reg : UnitPlaneRegularPointSpec.regular) :
    smallMinimizingConesSpec := by
  have classify (m : ℕ) (hm : m ≤ 6) : Classify m := by
    induction m with
    | zero => exact fun hs hc hn => line hs hc hn
    | succ m ih =>
      by_cases h : m = 0
      · subst m
        exact fun hs hc hn => planar base hs hc hn
      exact step flat split tan trans reg (by omega) hm (ih (by omega))
  intro m hm s hs hc hn
  obtain ⟨e,he,ha⟩ := classify m hm hs hc hn
  obtain ⟨P,hP,hv⟩ := plane hs he ha
  exact ⟨e,P,he,ha,hP,hv⟩

end A056

theorem _root_.«A056».«smallMinimizingCones» : _root_.«A056».«smallMinimizingConesSpec» :=
  @_root_.«A056».«smallMinimizingCones_conditional» (@_root_.«A056».«linkFlat») (@_root_.«A056».«PerimeterSplitting».«split») (@_root_.«A056».«PerimeterSplitting».«tangent») (@_root_.«A056».«PerimeterSplitting».«translations») (@_root_.«A056».«planarCone») (@_root_.«A056».«Varifold».«unitPlaneRegularPoint»)
