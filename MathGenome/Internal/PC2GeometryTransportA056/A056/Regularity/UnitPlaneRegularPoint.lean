import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.UnitPlaneRegularPoint
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_ALLARD
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_SMOOTH_GRAPH
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VarifoldRescaling
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GoodTiltGraph
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiableVarifoldTangent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TiltData
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_ALLARD
noncomputable section
open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal CompactlySupported InnerProductSpace
namespace A056.Varifold
namespace PlaneCriterion
open private A056.WeightPortmanteau.upper A056.WeightPortmanteau.intK from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau
variable {N m : ℕ} {U W : Set (E N)}

abbrev Bundle (N m : ℕ) := E N × G N m
def flat (P : G N m) : Measure (Bundle N m) :=
  ((H m).restrict (planeSubspace P : Set (E N))).map (fun y => (y,P))

lemma flatMass (P : G N m) {r : ℝ} (hr : 0 ≤ r) :
    flat P (Prod.fst ⁻¹' closedBall 0 r) = ω m * ENNReal.ofReal r ^ m := by
  obtain ⟨B⟩ := plane_frame P
  let L := (planeSubspace P).subtypeₗᵢ.comp B.repr.symm.toLinearIsometry
  have eq : closedBall (0 : E N) r ∩ (planeSubspace P : Set (E N)) =
      L.toAffineIsometry '' closedBall (0 : E m) r := by
    ext x
    simp only [mem_inter_iff,mem_closedBall,dist_zero_right,mem_image]
    constructor
    · rintro ⟨hx,hp⟩
      let y : planeSubspace P := ⟨x,hp⟩
      exact ⟨B.repr y,by rw [B.repr.norm_map]; exact hx,by
        change (B.repr.symm (B.repr y)).val = x
        rw [B.repr.symm_apply_apply]⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨show ‖L y‖ ≤ r by rwa [L.norm_map], (B.repr.symm y).property⟩
  rw [flat, Measure.map_apply (show Measurable (fun y : E N => (y,P)) from measurable_id.prodMk measurable_const)
    (measurable_fst measurableSet_closedBall)]
  change (H m).restrict _ (closedBall (0 : E N) r) = _
  rw [Measure.restrict_apply measurableSet_closedBall, eq,H_affineIsometry_image,
    lebesgueVolume_closedBall _ hr]

lemma flatFinite (P : G N m) : IsFiniteMeasureOnCompacts (flat P) := by
  constructor
  intro K hk
  obtain ⟨r,hr,hs⟩ := (hk.image continuous_fst).isBounded.subset_closedBall_lt 0 0
  apply lt_of_le_of_lt (measure_mono (image_subset_iff.mp hs))
  rw [flatMass P hr.le]
  exact ENNReal.mul_lt_top (ω_lt_top _) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

lemma small (P : G N m) {v : ℕ → Measure (Bundle N m)}
    (hf : ∀ K, IsCompact K → ∀ᶠ i in atTop, v i K < ∞)
    (hv : A056.VaguelyConverges atTop v (flat P)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, v i (Prod.fst ⁻¹' ball 0 1) ≤ ω m + ENNReal.ofReal ε ∧
      (∫⁻ z in Prod.fst ⁻¹' ball 0 1, ENNReal.ofReal (projectionGapSq z.2 P) ∂v i) ≤
        ENNReal.ofReal ε := by
  have := plane_compact N m
  have := flatFinite P
  let K : Set (Bundle N m) := Prod.fst ⁻¹' closedBall 0 1
  let A : Set (Bundle N m) := Prod.fst ⁻¹' ball 0 1
  have hk : IsCompact K := (isCompact_closedBall (0 : E N) 1).prod isCompact_univ |>.of_isClosed_subset
    (isClosed_closedBall.preimage continuous_fst) (fun _ h => ⟨h,mem_univ _⟩)
  have hs : ∀ O, IsOpen O → K ⊆ O → ∀ᶠ _i : ℕ in atTop, A ⊆ O :=
    fun _ _ h => Eventually.of_forall fun _ => (preimage_mono ball_subset_closedBall).trans h
  have hm := A056.WeightPortmanteau.upper hf hv hk (fun _ => A) hs
  have eq : flat P K = ω m := by simp [K, flatMass P zero_le_one]
  rw [eq] at hm
  let f : Bundle N m → ℝ := fun z => projectionGapSq z.2 P
  have hc : Continuous f := (continuous_projectionGapSq P).comp continuous_snd
  let w := fun z => ENNReal.ofReal (f z)
  have fin (ν : Measure (Bundle N m)) (S) (hS : IsCompact S) (hn : ν S < ∞) :
      ν.withDensity w S < ∞ := by
    rw [withDensity_apply _ hS.measurableSet, ← ofReal_integral_eq_lintegral_ofReal
      (A056.WeightPortmanteau.intK hS hn hc) (ae_of_all _ fun z => by
        unfold f projectionGapSq; positivity)]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasureOnCompacts ((flat P).withDensity w) :=
    ⟨fun {S} h => fin _ S h h.measure_lt_top⟩
  have hw : A056.VaguelyConverges atTop (fun i => (v i).withDensity w) ((flat P).withDensity w) := by
    intro g
    have e (ν : Measure (Bundle N m)) : (∫ z, g z ∂ν.withDensity w) = ∫ z, f z * g z ∂ν := by
      rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hp (z) : 0 ≤ f z := by unfold f projectionGapSq; positivity
      simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
    simp_rw [e]
    exact hv ⟨⟨_,hc.mul g.continuous⟩,g.hasCompactSupport.mul_left⟩
  have ht := A056.WeightPortmanteau.upper (fun S h => (hf S h).mono fun i hi => fin _ S h hi)
    hw hk (fun _ => A) hs
  have hz : (flat P).withDensity w K = 0 := by
    apply le_antisymm _ bot_le
    apply le_trans (measure_mono (subset_univ K))
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, flat,
      lintegral_map hc.measurable.ennreal_ofReal (show Measurable (fun y : E N => (y,P)) from measurable_id.prodMk measurable_const)]
    simp [f,projectionGapSq]
  rw [hz] at ht
  have hp := ENNReal.ofReal_pos.mpr he
  filter_upwards [eventually_lt_of_limsup_lt (hm.trans_lt (ENNReal.lt_add_right (ω_lt_top m).ne hp.ne')),
    eventually_lt_of_limsup_lt (ht.trans_lt hp)] with i hi hj
  rw [withDensity_apply _ (measurable_fst measurableSet_ball)] at hj
  exact ⟨hi.le,hj.le⟩

-- SCALE
def ambient (V : Varifold U m) : Measure (Bundle N m) :=
  V.val.map (Prod.map Subtype.val id)

lemma eventual_domain (hu : IsOpen U) (x : U) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (ht : Tendsto r atTop (𝓝 0)) {K : Set (E N)} (hk : IsCompact K) :
    ∀ᶠ i in atTop, K ⊆ η x.val (r i) '' U := by
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hu _ x.property
  obtain ⟨R,hR,hK⟩ := hk.isBounded.subset_closedBall_lt 0 0
  filter_upwards [ht.eventually (gt_mem_nhds (div_pos hd hR))] with i hi y hy
  refine ⟨r i • y + x.val,hsub ?_,by simp [η,inv_smul_smul₀ (hr i).ne']⟩
  rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (hr i)]
  exact (mul_le_mul_of_nonneg_left (by simpa using hK hy : ‖y‖ ≤ R) (hr i).le).trans_lt
    ((lt_div_iff₀ hR).mp hi)

lemma finite_ambient (V : Varifold U m) {K : Set (Bundle N m)} (hk : IsCompact K)
    (hs : Prod.fst '' K ⊆ U) : ambient V K < ∞ := by
  have := V.property.2.2.2.1
  have hj : IsOpenEmbedding (Prod.map Subtype.val id : GrassmannBundle U m → Bundle N m) :=
    V.property.1.isOpenEmbedding_subtypeVal.prodMap .id
  rw [ambient,Measure.map_apply hj.continuous.measurable hk.measurableSet]
  apply IsCompact.measure_lt_top
  rw [hj.isEmbedding.isCompact_iff, image_preimage_eq_of_subset]
  · exact hk
  · intro z hz
    exact ⟨(⟨z.1,hs (mem_image_of_mem _ hz)⟩,z.2),rfl⟩

lemma cut (V : Varifold U m) (hw : IsOpen W) (i : W ⊆ U)
    (hi : V.IsIntegral) (hst : V.Stationary) :
    ∃ B : Varifold W m, B.IsIntegral ∧ B.Stationary ∧
      B.ambientWeight = V.ambientWeight.restrict W := by
  let k := fun z : GrassmannBundle W m => (inclusion i z.1,z.2)
  have hj := IsOpenEmbedding.of_comp (inclusion i)
    V.property.1.isOpenEmbedding_subtypeVal hw.isOpenEmbedding_subtypeVal
  have hk : IsOpenEmbedding k := hj.prodMap .id
  let B : Varifold W m := ⟨V.val.comap k,hw,V.property.2.1,
    Rescaling.cut_radon _ V.property.2.2 hw k hk⟩
  refine ⟨B,Good.cutIntegral i V B rfl hi,?_,?_⟩
  · intro X
    let Y : VariationTest U := ⟨X.val,X.property.1,X.property.2.1,X.property.2.2.trans i⟩
    let φ := fun z : GrassmannBundle U m => tangentialDiv z.2 X.val z.1.val
    have hs : ∀ z ∉ range k, φ z = 0 := by
      intro z hz
      have ht : z.1.val ∉ tsupport X.val := fun h =>
        hz ⟨(⟨z.1.val,X.property.2.2 h⟩,z.2),rfl⟩
      simp [φ,tangentialDiv,fderiv_of_notMem_tsupport ℝ ht]
    change (∫ z, φ (k z) ∂V.val.comap k) = _
    rw [← hk.measurableEmbedding.integral_map,hk.measurableEmbedding.map_comap,
      setIntegral_eq_integral_of_forall_compl_eq_zero hs]
    exact hst Y
  · ext S hS
    rw [ambientWeight,ambientWeight,Measure.restrict_apply hS,
      Measure.map_apply measurable_subtype_coe hS,
      Measure.map_apply measurable_subtype_coe (hS.inter hw.measurableSet),
      weight,weight,Measure.map_apply measurable_fst (measurable_subtype_coe hS),
      Measure.map_apply measurable_fst (measurable_subtype_coe (hS.inter hw.measurableSet))]
    change V.val.comap k _ = _
    rw [hk.measurableEmbedding.comap_apply]
    congr 1
    ext z
    constructor
    · rintro ⟨w,hw',rfl⟩
      exact ⟨hw',w.1.property⟩
    · rintro ⟨hs,hw'⟩
      exact ⟨(⟨_,hw'⟩,z.2),hs,rfl⟩

lemma zeroCurvature (V : Varifold U m) (h : V.Stationary) :
    V.HasBoundedMeanCurvature 0 ∧ V.curvatureBound 0 = 0 := by
  have eq : V.curvatureBound 0 = 0 := by simp [curvatureBound]
  let ν : LocalVectorMeasure U (E N) :=
    ⟨fun _ => 0,fun _ => by simp; infer_instance, fun _ _ _ => by simp⟩
  refine ⟨⟨⟨locallyIntegrable_zero,ν,?_,?_⟩,by simp [eq]⟩,eq⟩
  · intro X W _
    simp [h X,ν,VectorMeasure.integral_zero_vectorMeasure]
  · intro W s _
    simp [ν]

open Rescaling
local notation "D₁" => ball (0 : E N) 1
local notation "Q₀" => LinearIsometryEquiv.refl ℝ (E N)

lemma cut_ambient (A : Varifold U m) (B : Varifold W m) (i : W ⊆ U)
    (hb : B.val = A.val.comap (fun z : GrassmannBundle W m => (inclusion i z.1,z.2))) :
    ambient B = (ambient A).restrict (Prod.fst ⁻¹' W) := by
  let k := fun z : GrassmannBundle W m => (inclusion i z.1,z.2)
  have hj := IsOpenEmbedding.of_comp (inclusion i)
    A.property.1.isOpenEmbedding_subtypeVal B.property.1.isOpenEmbedding_subtypeVal
  have hk : MeasurableEmbedding k := (hj.prodMap IsOpenEmbedding.id).measurableEmbedding
  let f : GrassmannBundle U m → Bundle N m := Prod.map Subtype.val id
  have hf : Measurable f := measurable_subtype_coe.prodMap measurable_id
  have he : f ⁻¹' (Prod.fst ⁻¹' W) = range k := by
    ext z
    constructor
    · intro hz
      exact ⟨(⟨_,hz⟩,z.2),rfl⟩
    · rintro ⟨w,rfl⟩
      exact w.1.property
  change B.val.map (f ∘ k) = (A.val.map f).restrict _
  rw [← Measure.map_map hf hk.measurable,hb,hk.map_comap,
    Measure.restrict_map hf (measurable_fst B.property.1.measurableSet),he]

lemma unitBounds (B : Varifold D₁ m) (P : G N m) :
    B.ballMass 0 1 = ambient B univ ∧
    B.tilt P 0 1 = ∫⁻ z, ENNReal.ofReal (projectionGapSq z.2 P) ∂ambient B := by
  have hf : Measurable (Prod.map Subtype.val id : GrassmannBundle D₁ m → Bundle N m) :=
    measurable_subtype_coe.prodMap measurable_id
  have hg : Measurable (fun z : Bundle N m => ENNReal.ofReal (projectionGapSq z.2 P)) :=
    ((continuous_projectionGapSq P).comp continuous_snd).measurable.ennreal_ofReal
  constructor
  · rw [ballMass,ambientWeight,Measure.map_apply measurable_subtype_coe measurableSet_ball,
      show (Subtype.val : ↥D₁ → E N) ⁻¹' D₁ = univ from eq_univ_of_forall fun x => x.property,
      weight,Measure.map_apply measurable_fst MeasurableSet.univ,ambient,
      Measure.map_apply hf MeasurableSet.univ,preimage_univ,preimage_univ]
  · rw [tilt,show {z : GrassmannBundle D₁ m | z.1.val ∈ D₁} = univ from
        eq_univ_of_forall fun z => z.1.property,Measure.restrict_univ,ENNReal.ofReal_one,
        one_pow,div_one,ambient,lintegral_map hg hf]
    rfl

def zoom (V : Varifold U m) (x : U) (r : ℝ) (hr : 0 < r) :
    Varifold (η x.val r '' U) m :=
  ⟨V.rescale x.val r hr,(V.rescaleDiffeo x.val r hr).property.2.1,V.property.2.1,
    GrassmannPush.push_radon V _⟩

set_option maxHeartbeats 900000 in
lemma chooseScale (V : Varifold U m) (hm : 1 ≤ m) (hi : V.IsIntegral)
    (hst : V.Stationary) (x : U) (hx : x ∈ V.M) (P : G N m)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop (𝓝 0))
    (hv : A056.VaguelyConverges atTop (fun i => ambient (zoom V x (r i) (hr i))) (flat P))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (R : ℝ) (B : Varifold D₁ m), 0 < R ∧ ball x.val R ⊆ U ∧
      B.IsIntegral ∧ B.Stationary ∧ 0 ∈ B.relativeSupport ∧
      B.ballMass 0 1 ≤ ω m + ENNReal.ofReal ε ∧ B.tilt P 0 1 ≤ ENNReal.ofReal ε ∧
      ∀ y ∈ ball x.val R, y ∈ V.relativeSupport ↔ η x.val R y ∈ B.relativeSupport := by
  have hf : ∀ K, IsCompact K → ∀ᶠ i in atTop, ambient (zoom V x (r i) (hr i)) K < ∞ := by
    intro K hk
    exact (eventual_domain V.property.1 x hr ht (hk.image continuous_fst)).mono fun _ hs =>
      finite_ambient _ hk hs
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp V.property.1 _ x.property
  obtain ⟨n,⟨hμ,hE⟩,hn⟩ := ((small P hf hv he).and (ht.eventually (gt_mem_nhds hd))).exists
  let R := r n
  have hR : 0 < R := hr n
  have hs : ball x.val R ⊆ U := (ball_subset_ball hn.le).trans hsub
  have i : D₁ ⊆ forward x.val R Q₀ '' U := by
    intro z hz
    refine ⟨back x.val R Q₀ z,hs ((Good.forward_ball _ _ hR).mp ?_),right x.val R Q₀ hR z⟩
    rwa [right x.val R Q₀ hR]
  obtain ⟨F,hF,h⟩ := transform V x.val R hR Q₀
  have eq : F = simDiff x.val R Q₀ hR V.property.1 := Subtype.ext hF
  subst F
  obtain ⟨B,j,hb,hj,_,hM,_,hvar,_⟩ := h D₁ isOpen_ball i
  have hiB : B.IsIntegral := by
    obtain ⟨S,θ,T,hp,_⟩ := id hi
    obtain ⟨A,ha,_,_,ha'⟩ := RectifiablePush.push hm hp (simDiff x.val R Q₀ hR V.property.1)
    exact Good.cutIntegral i A B (by rwa [ha]) (ha' hi)
  have hstB : B.Stationary := by
    intro X
    obtain ⟨Y,_,hy⟩ := hvar X
    rw [hy,hst Y,mul_zero]
  have heq (y : E N) (hy : y ∈ ball x.val R) :
      y ∈ V.relativeSupport ↔ η x.val R y ∈ B.relativeSupport := by
    let z : ↥D₁ := ⟨_,(Good.forward_ball _ _ hR).mpr hy⟩
    have hjz : (j z).val = y := (hj z).trans (left x.val R Q₀ hR y)
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨z,?_,rfl⟩
      rw [hM,mem_preimage,show j z = w from Subtype.ext hjz]
      exact hw
    · rintro ⟨w,hw,hwz⟩
      have e : w = z := Subtype.ext hwz
      subst w
      rw [hM] at hw
      exact ⟨j z,hw,hjz⟩
  have hz := (heq _ (mem_ball_self hR)).mp ⟨x,hx,rfl⟩
  simp only [η,sub_self,smul_zero] at hz
  refine ⟨R,B,hR,hs,hiB,hstB,hz,?_,?_,heq⟩
  · rw [(unitBounds B P).1,cut_ambient (zoom V x R hR) B i hb,Measure.restrict_apply_univ]
    exact hμ
  · rw [(unitBounds B P).2,cut_ambient (zoom V x R hR) B i hb]
    exact hE

-- CHART
open scoped ContDiff

/- Choose the classical tangent at every point of a small graph patch.
The a.e. identification follows from the chart clause for the identity. -/
set_option maxHeartbeats 800000 in
lemma chart (D : Disk m) (hn : m ≤ N) (g : E m → E N) (p : E N →L[ℝ] E m)
    (hp : Function.LeftInverse p g) (hl : LipschitzWith 1 p)
    {L : ℝ≥0} (hg : LipschitzOnWith L g D.domain) (hd : ContDiffOn ℝ 1 g D.domain) :
    MeasurableSet (g '' D.domain) ∧ CountablyRectifiable m (g '' D.domain) ∧
    ∃ T : E N → G N m, HasChartTangents (g '' D.domain) T ∧
      ∀ x ∈ D.domain, planeSubspace (T (g x)) = (fderiv ℝ g x).range := by
  let S := g '' D.domain
  have hb : MeasurableSet S := measurableSet_ball.image_of_continuousOn_injOn
    hg.continuousOn hp.injective.injOn
  have hr : CountablyRectifiable m S := ⟨fun _ => D.domain, fun _ => g,fun _ => ⟨L,hg⟩,
    by rw [iUnion_const]; simp [S]⟩
  have hf : H m S < ⊤ := by
    apply (H_image_le_lipschitz hg (Nat.cast_nonneg m)).trans_lt
    rw [ENNReal.rpow_natCast,H_eq_euclideanVolume]
    exact ENNReal.mul_lt_top (by finiteness) measure_ball_lt_top
  have : IsFiniteMeasure ((H m).restrict S) := isFiniteMeasure_restrict.mpr hf.ne
  have hd' (x) (hx : x ∈ D.domain) : DifferentiableAt ℝ g x :=
    (hd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  obtain ⟨F,_,hF⟩ := FlatProof.planes hn
  let T := fun y => F (fderiv ℝ g (p y))
  have ht (x) (hx : x ∈ D.domain) : planeSubspace (T (g x)) = (fderiv ℝ g x).range := by
    unfold T
    rw [hp x]
    apply hF
    have e := (p.hasFDerivAt.comp x (hd' x hx).hasFDerivAt)
    rw [show p ∘ g = id from funext hp] at e
    have e' := e.unique (hasFDerivAt_id x)
    exact Function.LeftInverse.injective (g := p) (fun z => DFunLike.congr_fun e' z)
  refine ⟨hb,hr,T,?_,ht⟩
  obtain ⟨R,_,_,_,ha,hc⟩ := ChartDifferential.chartDifferential D.dim_pos hn
    hb.nullMeasurableSet hr inferInstance isOpen_univ (subset_univ _)
    (LocallyLipschitz.id.locallyLipschitzOn (s := (univ : Set (E N))))
  have hi (x) (_ : x ∈ D.domain) (y) (_ : y ∈ D.domain) :
      dist x y ≤ (1 : ℝ≥0) * dist (g x) (g y) := by
    simpa only [hp x,hp y] using hl.dist_le_mul (g x) (g y)
  have he : ∀ᵐ x ∂volume, x ∈ D.domain → planeSubspace (R (g x)) = planeSubspace (T (g x)) := by
    filter_upwards [hc (mapsTo_image g _) hg hi] with x h hx
    have df := (hd' x hx).hasFDerivAt.hasFDerivWithinAt (s := D.domain)
    rw [ht x hx]
    exact ((h hx).2.2 _ _ df df).2.1.symm
  refine ⟨fun _ => S,by rw [iUnion_const]; simp [S],fun _ => ⟨Subset.rfl,hf,?_⟩⟩
  have hz := ae_iff.mp (ha.mono fun _ h => h.1)
  rw [Measure.restrict_apply' hb] at hz
  let A := {x ∈ D.domain | planeSubspace (R (g x)) ≠ planeSubspace (T (g x))}
  have hA : H m A = 0 := by
    rw [H_eq_euclideanVolume]
    apply measure_mono_null _ (ae_iff.mp he)
    exact fun x hx h => hx.2 (h hx.1)
  have hgA := H_image_le_lipschitz (hg.mono (show A ⊆ D.domain from fun _ h => h.1))
    (Nat.cast_nonneg m)
  rw [hA,mul_zero] at hgA
  apply measure_mono_null _ (measure_union_null hz (le_zero_iff.mp hgA))
  rintro y ⟨hy,hny⟩
  by_cases h : planeSubspace (R y) = planeSubspace (T y)
  · have e : R y = T y := Subtype.ext (by rw [plane_projection,plane_projection (T y),h])
    exact Or.inl ⟨by simpa only [mem_ofPred_eq,e] using hny,hy⟩
  · obtain ⟨x,hx,rfl⟩ := hy
    exact Or.inr ⟨x,⟨hx,h⟩,rfl⟩

-- GRAPH
lemma stationaryPatch (B : Varifold U m) (hi : B.IsIntegral) (hs : B.Stationary)
    (hw : IsOpen W) (i : W ⊆ U) (D : Disk m) (g : E m → E N)
    (p : E N →L[ℝ] E m) (hp : Function.LeftInverse p g) (hl : LipschitzWith 1 p)
    {L : ℝ≥0} (hg : LipschitzOnWith L g D.domain) (hd : ContDiffOn ℝ 1 g D.domain)
    (hsub : g '' D.domain ⊆ W)
    (he : B.ambientWeight.restrict W = (H m).restrict (g '' D.domain)) :
    ∃ (V : Varifold W m) (T : E N → G N m), V.Represents (g '' D.domain) (fun _ => 1) T ∧
      (∀ x ∈ D.domain, planeSubspace (T (g x)) = (fderiv ℝ g x).range) ∧ V.Stationary := by
  obtain ⟨V,hV,hstat,hwV⟩ := cut B hw i hi hs
  obtain ⟨hb,hr,T,ht,hT⟩ := chart D B.property.2.1 g p hp hl hg hd
  have eq : surfaceWeight m (g '' D.domain) (fun _ : W => 1) = V.weight := by
    rw [surfaceWeight,surfaceMeasure,← he,← hwV,ambientWeight,
      (MeasurableEmbedding.subtype_coe hw.measurableSet).comap_map]
    simp
  have hlf : IsLocallyFiniteMeasure (surfaceWeight m (g '' D.domain) (fun _ : W => 1)) :=
    eq.symm ▸ (GrassmannPush.weight_radon V).2.1
  obtain ⟨Z,hZ⟩ := VarifoldTheory.realization hw B.property.2.1 hsub hb.nullMeasurableSet
    hr ht aemeasurable_const (ae_of_all _ (fun _ => zero_lt_one)) hlf
  obtain ⟨M,θ,R,hR,_⟩ := hV
  have e : Z = V := VarifoldTheory.eq_of_weight ⟨_,_,_,hZ⟩ ⟨_,_,_,hR⟩ (hZ.weight_eq.trans eq)
  subst Z
  exact ⟨V,T,hZ,hT,hstat⟩

open StationaryGraph

set_option maxHeartbeats 800000 in
lemma smoothPatch {B : Varifold (ball (0 : E (m+1)) 1) m}
    (hi : B.IsIntegral) (hs : B.Stationary) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1)
    (hμ : B.ambientWeight.restrict (ball 0 γ) = (H m).restrict (B.relativeSupport ∩ ball 0 γ))
    {D : Disk m} (hD : D.center = 0) {α : ℝ≥0} (ha : 0 < α)
    (u : E m → ℝ) (hu : D.LocalHolder 1 α u)
    (ι : E m →ₗᵢ[ℝ] E (m+1)) (n : E (m+1)) (hn : ‖n‖ = 1)
    (ho : ∀ v, ⟪ι v,n⟫_ℝ = 0) (g : E m → E (m+1)) (eg : g = parametrization 0 ι n u)
    (hg : g 0 = 0) (p : E (m+1) →L[ℝ] E m) (hp : Function.LeftInverse p g)
    (hl : LipschitzWith 1 p)
    (he : B.relativeSupport ∩ ball 0 γ = g '' D.domain ∩ ball 0 γ) :
    (∀ᶠ z in 𝓝 (0 : E m), ContDiffAt ℝ ∞ u z) ∧ ∀ᶠ y in 𝓝 (0 : E (m+1)), y ∈ B.relativeSupport ↔ g (p y) = y := by
  have hd : ContDiffOn ℝ 1 g D.domain := by
    rw [eg]
    exact graph_contDiff (by simpa using hu.1)
  have h₀ : (0 : E m) ∈ D.domain := by rw [Disk.domain,hD]; exact mem_ball_self D.radius_pos
  have hD₀ := isOpen_ball.mem_nhds h₀
  have hc := hd.contDiffAt hD₀
  obtain ⟨L,S,hS,hL⟩ := hc.exists_lipschitzOnWith
  have hball : ball (0 : E (m+1)) γ ∈ 𝓝 (g 0) := hg.symm ▸ ball_mem_nhds _ hγ
  obtain ⟨d,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hD₀ (inter_mem hS (hc.continuousAt.preimage_mem_nhds hball)))
  let A : Disk m := ⟨D.dim_pos,0,d,hδ⟩
  have hAD : A.domain ⊆ D.domain := fun _ h => (hsub h).1
  let W := ball (0 : E (m+1)) γ ∩ p ⁻¹' A.domain
  have hw : IsOpen W := isOpen_ball.inter (isOpen_ball.preimage p.continuous)
  have i : W ⊆ ball 0 1 := inter_subset_left.trans (ball_subset_ball hγ'.le)
  have hWA : g '' A.domain ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(hsub hx).2.2,show p (g x) ∈ A.domain from (hp x).symm ▸ hx⟩
  have eq : W ∩ (B.relativeSupport ∩ ball 0 γ) = g '' A.domain := by
    rw [he]
    apply Set.Subset.antisymm
    · rintro y ⟨hy,⟨x,hx,rfl⟩,_⟩
      exact ⟨x,by simpa only [hp x] using (show p (g x) ∈ A.domain from hy.2),rfl⟩
    · intro y hy
      exact ⟨hWA hy,image_mono hAD hy,(hWA hy).1⟩
  have hweight : B.ambientWeight.restrict W = (H m).restrict (g '' A.domain) := by
    rw [← Measure.restrict_restrict_of_subset (show W ⊆ ball 0 γ from inter_subset_left),
      hμ,Measure.restrict_restrict hw.measurableSet,eq]
  obtain ⟨V,T,hrep,hT,hstat⟩ := stationaryPatch B hi hs hw i A g p hp hl
    (hL.mono (fun _ h => (hsub h).2.1)) (hd.mono hAD) hWA hweight
  have hsu : StationaryUnit A u := by
    refine ⟨0,ι,n,hn,ho,?_⟩
    rw [← eg]
    exact ⟨W,V,T,hrep,hT,hstat⟩
  have hu' : A.LocalHolder 1 α u := ⟨hu.1.mono hAD,fun C h => hu.2 C (h.trans hAD)⟩
  have ha₀ : (0 : E m) ∈ A.domain := mem_ball_self hδ
  refine ⟨?_,?_⟩
  · filter_upwards [isOpen_ball.mem_nhds ha₀] with z hz
    exact (smoothGraph A u α ha hu' hsu).2.2.contDiffAt (isOpen_ball.mem_nhds hz)
  have hw₀ : (0 : E (m+1)) ∈ W := hg ▸ hWA (mem_image_of_mem g ha₀)
  filter_upwards [hw.mem_nhds hw₀] with y hy
  constructor
  · intro hy'
    obtain ⟨x,hx,rfl⟩ := (show y ∈ g '' A.domain by rw [← eq]; exact ⟨hy,hy',hy.1⟩)
    rw [hp x]
  · intro hy'
    have hx : y ∈ g '' A.domain := ⟨p y,hy.2,hy'⟩
    rw [← eq] at hx
    exact hx.2.1

-- RETURN
lemma scaleBack {V : Varifold U m} (hdim : N = m + 1) {x : U} (hx : x ∈ V.M)
    {R : ℝ} (hR : 0 < R) (hs : ball x.val R ⊆ U) (B : Varifold D₁ m)
    (he : ∀ y ∈ ball x.val R, y ∈ V.relativeSupport ↔ η x.val R y ∈ B.relativeSupport)
    (P : G N m) (f : E N → E N)
    (hf : ∀ᶠ z in 𝓝 (0 : E N), ContDiffAt ℝ ∞ f z)
    (hg : ∀ᶠ z in 𝓝 (0 : E N), z ∈ B.relativeSupport ↔ perpProj P z = perpProj P (f (P.val z))) :
    IsSmoothSupportPoint m V.weight x := by
  have hc : ContDiff ℝ ∞ (η x.val R) := (contDiff_id.sub contDiff_const).const_smul R⁻¹
  have ht : Tendsto (η x.val R) (𝓝 x.val) (𝓝 0) := by
    simpa [η] using hc.continuous.continuousAt (x := x.val) |>.tendsto
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds x.val hR) (ht.eventually (hf.and hg)))
  refine ⟨hdim,hx,P,fun y => R • f (η x.val R y),d,hd,fun y hy => hs (h hy).1,?_,?_⟩
  · intro y hy
    have hyf : ContDiffAt ℝ ∞ f (η x.val R y) := (h hy).2.1
    exact ((hyf.comp y hc.contDiffAt).const_smul R).contDiffWithinAt
  · intro y hy
    change y ∈ V.relativeSupport ↔ _
    rw [he y (h hy).1,(show η x.val R y ∈ B.relativeSupport ↔ _ from (h hy).2.2)]
    have e : η x.val R (x.val + P.val (y - x.val)) = P.val (η x.val R y) := by
      simp [η]
    simp only [e,map_smul]
    have e' : perpProj P (y - x.val) = R • perpProj P (η x.val R y) := by
      rw [← map_smul,η,smul_inv_smul₀ hR.ne']
    rw [e',smul_right_inj hR.ne']

lemma projectGraph (P : G N m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
    (v : E m → ↥(planeSubspace P)ᗮ)
    (g : E m → E N) (hg : ∀ z, g z = (I z).val + (v z).val) :
    ∃ p : E N →L[ℝ] E m, Function.LeftInverse p g ∧ LipschitzWith 1 p ∧
      ∀ y, g (p y) = y ↔ perpProj P y = perpProj P (g (p (P.val y))) := by
  let A := (planeSubspace P).orthogonalProjectionOnto
  let p := I.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp A
  have hp (x) : p x = I.symm (A x) := rfl
  have hpg : Function.LeftInverse p g := by
    intro x
    rw [hp,hg,map_add]
    simp only [A,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (v x).property,
      add_zero,LinearIsometryEquiv.symm_apply_apply]
  have hL : LipschitzWith 1 A := ContinuousLinearMap.lipschitzWith_of_opNorm_le
    (by simpa using (planeSubspace P).orthogonalProjectionOnto_norm_le)
  refine ⟨p,hpg,?_,?_⟩
  · exact LipschitzWith.of_dist_le_mul fun x y => by
      rw [hp,hp,I.symm.isometry.dist_eq]
      exact hL.dist_le_mul _ _
  intro y
  have ha (z) : P.val z = (A z).val := by rw [plane_projection]; rfl
  have he : p (P.val y) = p y := by
    rw [hp,hp y,ha]
    exact congrArg I.symm (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (A y))
  have eq : P.val (g (p y)) = P.val y := by
    rw [ha,ha y]
    exact congrArg Subtype.val (I.symm.injective (hpg (p y)))
  rw [he]
  constructor
  · intro h
    rw [h]
  · intro h
    change y - P.val y = g (p y) - P.val (g (p y)) at h
    rw [eq] at h
    exact (sub_left_inj.mp h).symm

-- NORMAL
set_option maxHeartbeats 1000000 in
lemma normal {B : Varifold (ball (0 : E (m+1)) 1) m}
    (hi : B.IsIntegral) (hs : B.Stationary) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1)
    (hμ : B.ambientWeight.restrict (ball 0 γ) = (H m).restrict (B.relativeSupport ∩ ball 0 γ))
    {D : Disk m} (hD : D.center = 0) {α : ℝ≥0} (ha : 0 < α)
    (P : G (m+1) m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
    {k : ℕ} (hk : k = 1) (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E k)
    (u : E m → E k) (hu : D.LocalHolder 1 α u) (hu₀ : u 0 = 0)
    (he : B.relativeSupport ∩ ball 0 γ =
      (fun z => (I z).val + (J.symm (u z)).val) '' D.domain ∩ ball 0 γ) :
    ∃ f : E (m+1) → E (m+1), (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f z) ∧
      ∀ᶠ z in 𝓝 0, z ∈ B.relativeSupport ↔ perpProj P z = perpProj P (f (P.val z)) := by
  subst k
  let a : E 1 := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let n := (J.symm a).val
  let ι := (planeSubspace P).subtypeₗᵢ.comp I.toLinearIsometry
  let w : E m → ℝ := fun z => u z 0
  have hn : ‖n‖ = 1 := by
    change ‖J.symm a‖ = 1
    rw [J.symm.norm_map,scalar_norm,norm_one]
  have ho (v) : ⟪ι v,n⟫_ℝ = 0 :=
    ((planeSubspace P).mem_orthogonal n).mp (J.symm a).property _ (I v).property
  have hw : D.LocalHolder 1 α w := by
    apply localHolder_scalar hu _ (Filter.EventuallyEq.rfl)
    exact (show E 1 →L[ℝ] ℝ from PiLp.proj 2 _ 0).continuous.comp_continuousOn hu.1.continuousOn
  let g := fun z => (I z).val + (J.symm (u z)).val
  have eg : g = parametrization 0 ι n w := by
    funext z
    have eu : u z = w z • a := by
      ext j
      have ej : j = 0 := Subsingleton.elim _ _
      subst j
      simp [a,w]
    unfold g parametrization
    rw [eu,map_smul,zero_add]
    rfl
  have hg : g 0 = 0 := by simp [g,hu₀]
  obtain ⟨p,hp,hl,eq⟩ := projectGraph P I (fun z => J.symm (u z)) g (fun _ => rfl)
  obtain ⟨hsm,hgr⟩ := smoothPatch hi hs hγ hγ' hμ hD ha w hw ι n hn ho g eg hg p hp hl he
  refine ⟨g ∘ p,?_,hgr.mono fun y hy => hy.trans (eq y)⟩
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa using p.continuous.continuousAt (x := 0) |>.tendsto
  filter_upwards [ht.eventually hsm] with y hy
  apply ContDiffAt.comp y _ p.contDiff.contDiffAt
  rw [eg]
  exact (contDiffAt_const.add ι.toContinuousLinearMap.contDiff.contDiffAt).add
    ((show ContDiffAt ℝ ∞ w (p y) from hy).smul contDiffAt_const)

end PlaneCriterion
open PlaneCriterion

set_option maxHeartbeats 800000 in
theorem unitPlaneRegularPoint_conditional (allard : AllardSpec.allard) :
    UnitPlaneRegularPointSpec.regular := by
  intro m hm U s hmin V hV x hx P r hr ht hv
  obtain ⟨ε,γ,α,he,hγ,hγ',ha,_,hA⟩ := allard hm (Nat.lt_succ_self m)
  have hi := (PerimeterTransport.structureLaw hV).1
  have hs := PerimeterStationarity.stationary hmin hV
  obtain ⟨R,B,hR,hsub,hB,hstat,h₀,hμ,hE,hback⟩ :=
    chooseScale V hm hi hs x hx P r hr ht hv he
  obtain ⟨hF,hb⟩ := zeroCurvature B hstat
  have h := hA 0 1 one_pos P B 0 hB hF h₀ (by simpa using hμ) (by simp [hb]) hE
  simp only [mul_one,one_smul,add_zero] at h
  obtain ⟨hw,D,I,J,u,hD,_,hu₀,hu,hg⟩ := h
  obtain ⟨f,hf,heq⟩ := normal hB hstat hγ hγ' hw hD ha P I
    (show m + 1 - m = 1 by omega) J u hu hu₀ hg
  exact scaleBack (V := V) rfl hx hR hsub B hback P f hf heq

end A056.Varifold

theorem _root_.«A056».«Varifold».«unitPlaneRegularPoint» : _root_.«A056».«UnitPlaneRegularPointSpec».«regular» :=
  @_root_.«A056».«Varifold».«unitPlaneRegularPoint_conditional» (@_root_.«A056».«Varifold».«allard»)
