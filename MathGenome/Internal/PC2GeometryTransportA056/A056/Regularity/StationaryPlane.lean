import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.StationaryPlane
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GrassmannPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FirstVariationData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ConstantDistribution
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ContDiff
namespace A056
open Smoothing
open private Smoothing.testLimit from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ConstantDistribution
variable {N m : ℕ} {U : Set (E N)}

private lemma scalarTest (V : Varifold U m) (hv : V.Stationary)
    (g : E N → ℝ) (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g)
    (hs : tsupport g ⊆ U) (w : E N) :
    (∫ z, fderiv ℝ g z.1.val (z.2.val w) ∂V.val) = 0 := by
  have ht : tsupport (fun y => g y • w) ⊆ tsupport g := by
    apply closure_mono
    exact fun y h h0 => h (by simp [h0])
  let X : VariationTest U := ⟨_, hg.smul contDiff_const,
    hk.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hs⟩
  refine Eq.trans ?_ (hv X)
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change _ = tangentialDiv z.2 (fun y => g y • w) z.1.val
  rw [tangentialDiv, (((hg.differentiable one_ne_zero) _).hasFDerivAt.smul_const w).fderiv]
  have e : (z.2.val.comp ((fderiv ℝ g z.1.val).smulRight w)).toLinearMap =
      (fderiv ℝ g z.1.val).toLinearMap.smulRight (z.2.val w) := by
    ext1 v
    exact map_smul z.2.val _ _
  rw [e, LinearMap.trace_smulRight]
  rfl

private lemma fixedDirection (V : Varifold U m) (a : E N) (P : G N m)
    (hv : V.Stationary) (hp : V.M ⊆ {x | x.val - a ∈ planeSubspace P}) :
    ∀ᵐ z ∂V.val, z.2 = P := by
  have := plane_compact N m
  have := V.property.2.2.2.1
  filter_upwards [V.val.support_mem_ae] with z hz
  suffices planeSubspace z.2 ≤ planeSubspace P by
    have e := Submodule.eq_of_le_of_finrank_eq this (z.2.property.2.trans P.property.2.symm)
    apply Subtype.ext
    rw [plane_projection z.2, plane_projection P, e]
  intro u hu
  rw [← Submodule.orthogonal_orthogonal (planeSubspace P), Submodule.mem_orthogonal]
  intro w hw
  obtain ⟨φ,hs,hk,hd,hr,h1⟩ := exists_contDiff_tsupport_subset (n := 1)
    (V.property.1.mem_nhds z.1.property)
  let L := innerSL ℝ w
  let g := fun x => φ x * (L x - L a)
  have hg : ContDiff ℝ 1 g := hd.mul (L.contDiff.sub contDiff_const)
  have ht : tsupport g ⊆ tsupport φ := tsupport_mul_subset_left
  have hi := scalarTest V hv g hg (hk.of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans hs) w
  let F := fun y : GrassmannBundle U m => φ y.1.val * ‖y.2.val w‖ ^ 2
  have hc : Continuous F := by unfold F; fun_prop
  have hkF : HasCompactSupport F := by
    apply ((compact_lift hk hs).prod (isCompact_univ (X := G N m))).of_isClosed_subset
      (isClosed_tsupport _)
    apply closure_minimal _ (((compact_lift hk hs).prod isCompact_univ).isClosed)
    exact fun y hy => ⟨subset_tsupport _ (show φ y.1.val ≠ 0 from fun h =>
      hy (by simp [F,h])), trivial⟩
  have he : (∫ y, F y ∂V.val) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) hi
    have ha : ∀ᵐ y ∂V.val, y.1 ∈ V.M :=
      ae_of_ae_map measurable_fst.aemeasurable (p := fun x => x ∈ V.M) V.weight.support_mem_ae
    filter_upwards [ha] with y hy
    have h0 : L y.1.val - L a = 0 := by
      rw [← map_sub]
      exact (Submodule.mem_orthogonal' _ _).mp hw _ (hp hy)
    have dh := ((hd.differentiable (by simp)) y.1.val).hasFDerivAt.mul
      (L.hasFDerivAt.sub_const (L a))
    have hn : ⟪w, y.2.val w⟫_ℝ = ‖y.2.val w‖ ^ 2 := by
      rw [real_inner_comm, plane_projection y.2]
      exact Submodule.re_inner_starProjection_eq_normSq (planeSubspace y.2) w
    change _ = fderiv ℝ (φ * fun x => L x - L a) y.1.val (y.2.val w)
    unfold F
    rw [dh.fderiv,h0]
    simp [L,hn]
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (show 0 ≤ᵐ[V.val] F from Eventually.of_forall fun y =>
      mul_nonneg (hr (mem_range_self y.1.val)).1 (sq_nonneg _))
    (hc.integrable_of_hasCompactSupport hkF)).mp he
  have hz' : F z = 0 := Measure.support_subset_of_isClosed
    (isClosed_eq hc continuous_const) hzero hz
  have hw0 : z.2.val w = 0 := by simpa [F,h1] using hz'
  have h := Submodule.starProjection_inner_eq_zero w u hu
  rwa [← plane_projection, hw0, sub_zero] at h

private lemma constantWeight {Ω : Set (E m)} (μ : Measure Ω) [IsLocallyFiniteMeasure μ]
    (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (hw : ∀ v, weak Ω [v] (byMeasure μ) 0) :
    ∃ c : ℝ, 0 ≤ c ∧ μ = ENNReal.ofReal c • (volume.comap (Subtype.val : Ω → E m)) := by
  have := ho.locallyCompactSpace
  obtain ⟨hr,hv,hn⟩ := measureSmooth Ω μ ho inferInstance
  rcases Ω.eq_empty_or_nonempty with h|⟨x,hx⟩
  · have : IsEmpty Ω := ⟨fun y => (show y.val ∉ Ω by simp [h]) y.property⟩
    exact ⟨0,le_rfl,Subsingleton.elim _ _⟩
  obtain ⟨r,hp,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let ψ := fun y => scaledMollifier m r (x-y)
  have hψ : tsupport ψ ⊆ closedBall x r := kernel_support hp x
  have hk : HasCompactSupport ψ :=
    (isCompact_closedBall x r).of_isClosed_subset (isClosed_tsupport _) hψ
  obtain ⟨hd,_,_,_,_,_,_,hi⟩ := scaledMollifier_properties m r hp
  have hi' : (∫ y in Ω, ψ y) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy =>
      image_eq_zero_of_notMem_tsupport (fun h => hy (hs (hψ h))))]
    exact (integral_sub_left_eq_self (scaledMollifier m r) volume x).trans hi
  have hl := Smoothing.testLimit ho hc hr hv hw hx ψ
    (hd.continuous.comp (continuous_const.sub continuous_id)) hk (hψ.trans hs)
  simp only [hi', one_mul] at hl
  have hpos : 0 ≤ byMeasure μ ψ := by
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)]
      with t ht htr
    exact hn t ht x ((closedBall_subset_closedBall (le_of_lt htr)).trans hs)
  refine ⟨_,hpos,?_⟩
  have : IsFiniteMeasureOnCompacts (ENNReal.ofReal (byMeasure μ ψ) •
      (volume.comap (Subtype.val : Ω → E m))) := by
    constructor
    intro K hK
    rw [Measure.smul_apply, smul_eq_mul, (MeasurableEmbedding.subtype_coe ho.measurableSet).comap_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK.image continuous_subtype_val).measure_lt_top
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hf := f.hasCompactSupport
  let φ := Function.extend Subtype.val f 0
  have he : byMeasure μ φ = (∫ y in Ω, φ y) * byMeasure μ ψ :=
    tendsto_nhds_unique (Smoothing.testLimit ho hc hr hv hw hx φ
      (HasCompactSupport.continuous_extend_zero ho f.continuous hf)
      (hf.extend_zero continuous_subtype_val)
      ((hf.tsupport_extend_zero_subset continuous_subtype_val).trans
        (Subtype.coe_image_subset _ _))) (tendsto_const_nhds.mul hl)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hpos, smul_eq_mul, mul_comm]
  rw [byMeasure, ← integral_subtype ho.measurableSet] at he
  simpa only [φ, Function.Injective.extend_apply Subtype.val_injective] using! he

private lemma extendTest (f : E m →ᵃⁱ[ℝ] E N) (q : E N → E m)
    (hq : ContDiff ℝ 1 q) (hi : Function.LeftInverse q f)
    (ho : IsOpen U) (φ : E m → ℝ) (hd : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ f ⁻¹' U) :
    ∃ g : E N → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧ g ∘ f = φ := by
  obtain ⟨W,hW,hw,hwu,hkW⟩ := exists_open_between_and_isCompact_closure
    (hk.image f.continuous) ho (image_subset_iff.mpr hs)
  obtain ⟨χ,hχ,_,hsχ,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    hW (hk.image f.continuous).isClosed hw
  have ht : tsupport (fun x => χ x * φ (q x)) ⊆ closure W := by
    rw [← hsχ]
    exact tsupport_mul_subset_left
  refine ⟨_, hχ.mul ((hd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp hq),
    hkW.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hwu, ?_⟩
  funext y
  change χ (f y) * φ (q (f y)) = φ y
  rw [hi y]
  by_cases hy : y ∈ tsupport φ
  · rw [(h1 _).mp (mem_image_of_mem f hy), one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

private lemma chartWeight (V : Varifold U m) (P : G N m)
    (hv : V.Stationary) (hdir : ∀ᵐ z ∂V.val, z.2 = P)
    (f : E m →ᵃⁱ[ℝ] E N) (q : E N → E m)
    (hq : ContDiff ℝ 1 q) (hi : Function.LeftInverse q f)
    (ht : ∀ v, f.toContinuousAffineMap.contLinear v ∈ planeSubspace P)
    (hc : Convex ℝ U) (hr : ∀ᵐ x ∂V.weight, x.val ∈ range f) :
    ∃ c : ℝ, 0 ≤ c ∧ V.weight = ENNReal.ofReal c •
      (((H m).restrict (range f)).comap (Subtype.val : U → E N)) := by
  let Ω := f ⁻¹' U
  have ho : IsOpen Ω := V.property.1.preimage f.continuous
  let j : Ω → U := fun x => ⟨f x.val,x.property⟩
  have hj : Continuous j := (f.continuous.comp continuous_subtype_val).subtype_mk _
  have hjr : range j = Subtype.val ⁻¹' range f := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,rfl⟩
    · rintro ⟨y,hy⟩
      exact ⟨⟨y,show f y ∈ U from hy.symm ▸ x.property⟩,Subtype.ext hy⟩
  have hjm : MeasurableEmbedding j := by
    have hjiso : Isometry j := fun x y => f.isometry x.val y.val
    apply hjiso.isEmbedding.measurableEmbedding
    rw [hjr]
    exact measurable_subtype_coe (f.isometry.isClosedEmbedding.isClosed_range.measurableSet)
  let μ := V.weight.comap j
  have := ho.locallyCompactSpace
  have := (GrassmannPush.weight_radon V).2.1
  have : IsFiniteMeasureOnCompacts μ := by
    constructor
    intro K hK
    rw [show μ = V.weight.comap j from rfl, hjm.comap_apply]
    exact (hK.image hj).measure_lt_top
  have hm : μ.map j = V.weight := by
    rw [show μ = V.weight.comap j from rfl, hjm.map_comap,hjr]
    exact Measure.restrict_eq_self_of_ae_mem hr
  have hw : ∀ v, weak Ω [v] (byMeasure μ) 0 := by
    intro v φ hd hk hs
    obtain ⟨g,hg,hkg,hsg,he⟩ := extendTest f q hq hi V.property.1 φ hd hk hs
    let w := f.toContinuousAffineMap.contLinear v
    have hP : P.val w = w := by
      rw [plane_projection]
      exact Submodule.starProjection_eq_self_iff.mpr (ht v)
    let D := fun x : U => fderiv ℝ g x.val w
    have hD : Continuous D :=
      (hg.continuous_fderiv one_ne_zero |>.comp continuous_subtype_val).clm_apply continuous_const
    have hz : (∫ x, D (j x) ∂μ) = 0 := by
      rw [← hjm.integral_map, hm, Varifold.weight, integral_map measurable_fst.aemeasurable
        hD.aestronglyMeasurable]
      refine Eq.trans (integral_congr_ae ?_) (scalarTest V hv g hg hkg hsg w)
      filter_upwards [hdir] with z hz
      rw [hz,hP]
    have he' : (fun x : Ω => fderiv ℝ φ x.val v) = fun x => D (j x) := by
      funext x
      have ha : HasFDerivAt f f.toContinuousAffineMap.contLinear x.val :=
        f.toContinuousAffineMap.hasFDerivAt
      rw [← he, (((hg.differentiable one_ne_zero) _).hasFDerivAt.comp x.val ha).fderiv]
      rfl
    simp only [Pi.zero_apply, byMeasure, List.length_cons, List.length_nil,
      zero_add, pow_one, neg_one_mul, diff, integral_neg]
    rw [he',hz,neg_zero]
  obtain ⟨c,hc',he⟩ := constantWeight μ ho
    (hc.affine_preimage f.toAffineMap).isPreconnected hw
  refine ⟨c,hc',?_⟩
  rw [← hm,he,Measure.map_smul _ hjm.measurable.aemeasurable]
  congr 1
  ext s hms
  rw [Measure.map_apply hjm.measurable hms, (MeasurableEmbedding.subtype_coe ho.measurableSet).comap_apply,
    (MeasurableEmbedding.subtype_coe V.property.1.measurableSet).comap_apply,
    Measure.restrict_apply' f.isometry.isClosedEmbedding.isClosed_range.measurableSet]
  have e : Subtype.val '' s ∩ range f = f '' (Subtype.val '' (j ⁻¹' s)) := by
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,t,ht'⟩
      let z : Ω := ⟨t,show f t ∈ U from ht'.symm ▸ x.property⟩
      have ez : j z = x := Subtype.ext ht'
      exact ⟨t,⟨z,show j z ∈ s from ez.symm ▸ hx,rfl⟩,ht'⟩
    · rintro ⟨t,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨⟨j z,hz,rfl⟩,_,rfl⟩
  rw [e,H_affineIsometry_image,lebesgueVolume_apply]

theorem stationaryPlane : StationaryPlaneSpec.stationaryPlane := by
  intro N m U V a P hU hv hp
  have hc : Convex ℝ U := by
    rcases hU with rfl | ⟨b,r,rfl⟩
    · exact convex_univ
    · exact convex_ball b r
  obtain ⟨B⟩ := plane_frame P
  let e : E m ≃ₗᵢ[ℝ] planeSubspace P := B.repr.symm
  let L := (planeSubspace P).subtypeₗᵢ.comp e.toLinearIsometry
  let f := (AffineIsometryEquiv.constVAdd ℝ (E N) a).toAffineIsometry.comp L.toAffineIsometry
  have hf (y : E m) : f y = a + (e y).val := rfl
  have hr : range f = {x | x - a ∈ planeSubspace P} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      rw [mem_ofPred_eq,hf,add_sub_cancel_left]
      exact (e y).property
    · intro hx
      let z : planeSubspace P := ⟨x-a,hx⟩
      refine ⟨e.symm z,?_⟩
      rw [hf,e.apply_symm_apply]
      change a + (x - a) = x
      abel
  let q := fun x => e.symm ((planeSubspace P).orthogonalProjectionOnto (x-a))
  have hq : ContDiff ℝ 1 q := by unfold q; fun_prop
  have hi : Function.LeftInverse q f := by
    intro x
    unfold q
    rw [hf,add_sub_cancel_left,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      e.symm_apply_apply]
  have ht : ∀ v, f.toContinuousAffineMap.contLinear v ∈ planeSubspace P :=
    fun v => (e v).property
  have ha : ∀ᵐ x ∂V.weight, x.val ∈ range f := by
    rw [hr]
    filter_upwards [V.weight.support_mem_ae] with x hx using hp hx
  have hd := fixedDirection V a P hv hp
  obtain ⟨c,hc',he⟩ := chartWeight V P hv hd f q hq hi ht hc ha
  rw [hr] at he
  let i := fun x : U => (x,P)
  have hm : Measurable i := measurable_id.prodMk measurable_const
  have he' : V.weight.map i = V.val := by
    rw [Varifold.weight,Measure.map_map hm measurable_fst]
    refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
    filter_upwards [hd] with z hz
    exact Prod.ext rfl hz.symm
  refine ⟨c,hc',?_⟩
  rw [← he',he,Measure.map_smul _ hm.aemeasurable]
  rfl

end A056
