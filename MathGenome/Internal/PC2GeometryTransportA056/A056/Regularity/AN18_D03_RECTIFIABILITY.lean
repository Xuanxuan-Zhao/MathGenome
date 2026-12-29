import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_RECTIFIABILITY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FullScaleVarifoldPlane
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiableVarifoldTangent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_RECTIFIABLE_MEASURE
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Metric Filter Topology Function
open scoped ENNReal CompactlySupported
namespace A056
namespace PositiveDensity
open PlaneLimits TangentExtraction VarifoldTheory
open private weight_local from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VariationDensity
open private bundleCompact from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau
variable {N m : ℕ} {U : Set (E N)} {V : Varifold U m}

def FlatAt (m : ℕ) (μ : Measure (E N)) (x : E N) (P : G N m) :=
  ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ tendstoOnCompactTests (blowUp m μ x) (𝓝[>] 0)
    (c • (H m).restrict (planeSubspace P : Set (E N)))

lemma projected (x : U) (P : G N m) (c : ℝ≥0∞) (hp : 0 < c) (ht : c < ∞)
    (hv : VaguelyConverges (𝓝[>] (0 : ℝ)) (fun r => if hr : 0 < r then
      scaledV V x r hr else 0) (c • unitPlaneVarifold univ 0 P)) :
    FlatAt m V.ambientWeight x.val P := by
  have := plane_compact N m
  refine ⟨c,hp,ht,fun f hf hs => ?_⟩
  have hc : HasCompactSupport (fun z : PlaneLimits.X N m => f z.1.val) :=
    HasCompactSupport.intro (bundleCompact (m := m) (compactPre hs.isCompact (subset_univ _)))
      fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have h := hv ⟨⟨_,hf.comp (continuous_subtype_val.comp continuous_fst)⟩,hc⟩
  have he : (unitPlaneVarifold univ 0 P).map (base (Whole N) m) =
      (H m).restrict (planeSubspace P : Set (E N)) := by
    unfold unitPlaneVarifold
    rw [Measure.map_map (show Measurable (base (Whole N) m) by unfold base; fun_prop)
      (show Measurable (fun x : Whole N => (x,P)) by fun_prop)]
    change Measure.map (Subtype.val : Whole N → E N) _ = _
    rw [map_comap_subtype_coe MeasurableSet.univ, Measure.restrict_univ]
    simp
  rw [integral_smul_measure] at h
  rw [integral_smul_measure,← he,integral_map
    (show Measurable (base (Whole N) m) by unfold base; fun_prop).aemeasurable hf.aestronglyMeasurable]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [dite_eq_left hr,scaledV]
  change (∫ z, (f ∘ Subtype.val ∘ Prod.fst) z ∂scaledV V x r hr) = _
  rw [scaledV,integral_map contLift.measurable.aemeasurable
    (hf.comp (continuous_subtype_val.comp continuous_fst)).aestronglyMeasurable,
    ← V.rescale_weight _ _ hr,integral_map
      (show Measurable (fun z : GrassmannBundle (η x.val r '' U) m => z.1.val) by fun_prop).aemeasurable hf.aestronglyMeasurable]
  rfl

lemma localize {μ : Measure (E N)} {x : E N} {P : G N m} {K : Set (E N)}
    (hk : K ∈ 𝓝 x) (h : FlatAt m μ x P) : FlatAt m (μ.restrict K) x P := by
  obtain ⟨c,hc,hf,ht⟩ := h
  refine ⟨c,hc,hf,fun f hcont hs => (ht f hcont hs).congr' ?_⟩
  have := plane_compact N m
  have hcp : HasCompactSupport (fun z : E N × G N m => f z.1) :=
    HasCompactSupport.intro (hs.isCompact.prod (isCompact_univ (X := G N m)))
      fun z hz => image_eq_zero_of_notMem_tsupport (fun h => hz ⟨h,trivial⟩)
  obtain ⟨R,hR,hz⟩ := test_radius (x := x) (⟨⟨_,hcont.comp continuous_fst⟩,hcp⟩ :
    C_c(E N × G N m, ℝ))
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp hk
  filter_upwards [self_mem_nhdsWithin,(scale_radius hR).eventually
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd))] with r hr hd'
  have he : Measurable (η x r) := by unfold η; fun_prop
  rw [blowUp,blowUp,integral_smul_measure,integral_smul_measure,
    integral_map he.aemeasurable hcont.aestronglyMeasurable,
    integral_map he.aemeasurable hcont.aestronglyMeasurable]
  congr 1
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (fun y hy => hz r hr y (fun h => hy (hsub (ball_subset_ball (le_of_lt hd') h))) P)).symm

lemma unionRect {A : ℕ → Set (E N)} (ha : ∀ i, CountablyRectifiable m (A i)) :
    CountablyRectifiable m (⋃ i, A i) := by
  choose D f hl hz using ha
  refine ⟨fun i => D i.unpair.1 i.unpair.2,fun i => f i.unpair.1 i.unpair.2,
    fun i => hl _ _,measure_mono_null ?_ (measure_iUnion_null hz)⟩
  rintro x ⟨hx,h⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨i,hi,fun hh => h ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hh
  exact mem_iUnion.mpr ⟨Nat.pair i j,by simpa using hj⟩

lemma subRect {A B : Set (E N)} (h : A ⊆ B) (hr : CountablyRectifiable m B) :
    CountablyRectifiable m A := by
  obtain ⟨D,f,hl,hz⟩ := hr
  exact ⟨D,f,hl,measure_mono_null (sdiff_subset_sdiff_left h) hz⟩


lemma carried (V : Varifold U m) (hm : 1 ≤ m)
    (h : ∀ᵐ x ∂V.weight, ∃ P, FlatAt m V.ambientWeight x.val P) :
    ∃ M ⊆ U, MeasurableSet M ∧ CountablyRectifiable m M ∧
      V.ambientWeight ≪ (H m).restrict M := by
  have hu := V.property.1
  have := hu.locallyCompactSpace
  have := weight_local V
  let L := CompactExhaustion.choice U
  let K := fun j => (Subtype.val : U → E N) '' interior (L j)
  have hk (j) : IsOpen (K j) := hu.isOpenMap_subtype_val _ isOpen_interior
  have hall : ∀ᵐ x ∂V.ambientWeight, ∃ P, FlatAt m V.ambientWeight x P :=
    (MeasurableEmbedding.subtype_coe hu.measurableSet).ae_map_iff.mpr h
  have aux (j : ℕ) : ∃ A : Set (E N), MeasurableSet A ∧ CountablyRectifiable m A ∧
      V.ambientWeight.restrict (K j) Aᶜ = 0 ∧ V.ambientWeight.restrict (K j) ≪ H m := by
    have : IsFiniteMeasure (V.ambientWeight.restrict (K j)) := by
      apply isFiniteMeasure_restrict.mpr
      rw [Varifold.ambientWeight,Measure.map_apply measurable_subtype_coe (hk j).measurableSet]
      unfold K
      rw [Set.preimage_image_eq _ Subtype.val_injective]
      exact ((measure_mono interior_subset).trans_lt (L.isCompact j).measure_lt_top).ne
    obtain ⟨⟨A,ha,hz⟩,hc⟩ := flatImpliesRectifiable hm V.property.2.1
      (V.ambientWeight.restrict (K j)) (by
        filter_upwards [ae_restrict_mem (hk j).measurableSet,ae_restrict_of_ae hall] with x hx hp
        obtain ⟨P,hP⟩ := hp
        exact ⟨P,localize ((hk j).mem_nhds hx) hP⟩)
    exact ⟨_,MeasurableSet.iUnion fun i => (ha i).1,unionRect fun i => (ha i).2,hz,hc⟩
  choose A ha hr hz hc using aux
  let M := U ∩ ⋃ j, A j
  have hM : MeasurableSet M := hu.measurableSet.inter (MeasurableSet.iUnion ha)
  refine ⟨M,inter_subset_left,hM,subRect inter_subset_right (unionRect hr),?_⟩
  intro s hs
  rw [Measure.restrict_apply' hM] at hs
  have hnull (j : ℕ) : V.ambientWeight (s ∩ K j) = 0 := by
    have eq : V.ambientWeight.restrict (K j) (s ∩ K j) = V.ambientWeight (s ∩ K j) := by rw [Measure.restrict_apply' (hk j).measurableSet,inter_assoc,inter_self]
    rw [← eq]
    apply measure_mono_null _ (measure_union_null (hc j hs) (hz j))
    intro x hx
    by_cases hxa : x ∈ A j
    · exact Or.inl ⟨hx.1,(show x ∈ U from by obtain ⟨y,_,rfl⟩ := hx.2; exact y.property),mem_iUnion.mpr ⟨j,hxa⟩⟩
    exact Or.inr hxa
  have hu' : V.ambientWeight Uᶜ = 0 := by
    rw [Varifold.ambientWeight,Measure.map_apply measurable_subtype_coe hu.measurableSet.compl]
    simp
  apply measure_mono_null _ (measure_union_null (measure_iUnion_null hnull) hu')
  intro x hx
  by_cases hxu : x ∈ U
  · obtain ⟨j,hj⟩ := L.exists_mem ⟨x,hxu⟩
    exact Or.inl (mem_iUnion.mpr ⟨j+1,hx,⟨x,hxu⟩,L.subset_interior_succ j hj,rfl⟩)
  exact Or.inr hxu

lemma model (V : Varifold U m) {A : Set (E N)} (hs : A ⊆ U)
    (ha : MeasurableSet A) (hr : CountablyRectifiable m A)
    (hac : V.ambientWeight ≪ (H m).restrict A) :
    ∃ (W : Varifold U m), ∃ M θ T, W.Represents M θ T ∧ W.weight = V.weight := by
  have hu := V.property.1
  have := hu.locallyCompactSpace
  have := weight_local V
  have emb := MeasurableEmbedding.subtype_coe hu.measurableSet
  have : SigmaFinite V.ambientWeight := emb.sigmaFinite_map
  let σ := (H m).restrict A
  have : SigmaFinite σ := by
    obtain ⟨_,_,D,hD,hd⟩ := tangents V.property.2.1 ha.nullMeasurableSet hr
    let B := (⋃ i, D i)ᶜ
    have hb : σ B = 0 := by
      rw [show σ = (H m).restrict A from rfl,Measure.restrict_apply' ha,inter_comm]
      exact hD
    apply Measure.sigmaFinite_of_countable ((countable_range D).insert B)
    · rintro s (rfl|⟨i,rfl⟩)
      · exact hb.trans_lt ENNReal.zero_lt_top
      exact (Measure.le_iff'.mp (Measure.restrict_le_self (s := A) (μ := H m)) (D i)).trans_lt (hd i).2.1
    · rw [sUnion_insert,sUnion_range,compl_union_self]
  let g := V.ambientWeight.rnDeriv σ
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  let M := {x | 0 < g x ∧ g x < ∞} ∩ A
  have hM : MeasurableSet M :=
    ((measurableSet_lt measurable_const hg).inter (measurableSet_lt hg measurable_const)).inter ha
  have sub : M ⊆ U := inter_subset_right.trans hs
  have hm : ∀ᵐ x ∂V.ambientWeight, x ∈ M :=
    ((Measure.rnDeriv_pos hac).and (hac.ae_le (Measure.rnDeriv_lt_top _ σ))).and
      (hac.ae_le (ae_restrict_mem ha))
  have he : ((H m).restrict M).withDensity g = V.ambientWeight := by
    have eq : σ.restrict M = (H m).restrict M := by
      unfold σ
      rw [Measure.restrict_restrict hM,inter_eq_left.mpr inter_subset_right]
    rw [← eq,← restrict_withDensity hM,Measure.withDensity_rnDeriv_eq _ _ hac,
      Measure.restrict_eq_self_of_ae_mem hm]
  let θ := fun x : U => (g x.val).toReal
  have hmap : (surfaceMeasure U m M).map Subtype.val = (H m).restrict M := by
    rw [surfaceMeasure,map_comap_subtype_coe hu.measurableSet,
      Measure.restrict_restrict hu.measurableSet,inter_eq_right.mpr sub]
  have hpos := ae_of_ae_map (μ := surfaceMeasure U m M) measurable_subtype_coe.aemeasurable
    (show ∀ᵐ x ∂(surfaceMeasure U m M).map Subtype.val, x ∈ M by
      rw [hmap]; exact ae_restrict_mem hM)
  have hw : surfaceWeight m M θ = V.weight := by
    apply emb.map_injective
    change _ = V.ambientWeight
    rw [← he,← hmap,surfaceWeight]
    ext s h
    rw [Measure.map_apply emb.measurable h,withDensity_apply _ (emb.measurable h),
      withDensity_apply _ h,Measure.restrict_map emb.measurable h,emb.lintegral_map]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hpos] with x hx using ENNReal.ofReal_toReal hx.1.2.ne
  have hrect := subRect (show M ⊆ A from inter_subset_right) hr
  obtain ⟨T,_,ht⟩ := tangents V.property.2.1 hM.nullMeasurableSet hrect
  obtain ⟨W,hW⟩ := realization hu V.property.2.1 sub hM.nullMeasurableSet hrect ht
    (θ := θ) (hg.ennreal_toReal.comp measurable_subtype_coe).aemeasurable
    (hpos.mono fun _ hx => ENNReal.toReal_pos hx.1.1.ne' hx.1.2.ne) (by rw [hw]; infer_instance)
  exact ⟨W,M,θ,T,hW,hW.weight_eq.trans hw⟩

lemma graphFlat {μ : Measure (E N)} {x : E N} {T : E N → G N m} {c : ℝ}
    (hc : 0 < c) (h : GraphLimit μ x T c) : FlatAt m μ x (T x) := by
  have := plane_compact N m
  refine ⟨_,ENNReal.ofReal_pos.mpr hc,ENNReal.ofReal_lt_top,fun f hf hs => ?_⟩
  have hcp : HasCompactSupport (fun z : E N × G N m => f z.1) :=
    HasCompactSupport.intro (hs.isCompact.prod (isCompact_univ (X := G N m)))
      fun z hz => image_eq_zero_of_notMem_tsupport (fun h => hz ⟨h,trivial⟩)
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul]
  apply (h ⟨⟨_,hf.comp continuous_fst⟩,hcp⟩).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he : Measurable (η x r) := by unfold η; fun_prop
  rw [blowUp,integral_smul_measure,integral_map he.aemeasurable hf.aestronglyMeasurable,
    ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofReal (le_of_lt hr),smul_eq_mul]
  rfl

lemma flatUnique (hm : 1 ≤ m) (hn : m ≤ N) {μ : Measure (E N)}
    {x : E N} {P Q : G N m} {K : Set (E N)} (hk : K ∈ 𝓝 x) (hf : μ K < ∞)
    (hp : FlatAt m μ x P) (hq : FlatAt m μ x Q) : Q = P := by
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hf.ne
  obtain ⟨a,ha,ha',ta⟩ := localize hk hp
  obtain ⟨b,hb,hb',tb⟩ := localize hk hq
  exact (flatConsequences hm hn _ _ _ _ ha ha' ta).2.2 Q fun t ht _ =>
    (flatConsequences hm hn _ _ _ _ hb hb' tb).2.1 t ht

def positivePart (f : C(G N m, ℝ)) : C(G N m, ℝ) :=
  ⟨fun S => max (f S) 0, f.continuous.max continuous_const⟩

lemma marginalPositive (V : Varifold U m) (f : C(G N m, ℝ)) :
    ∀ᵐ z ∂V.val, 0 < f z.2 →
      0 < ((planeMarginal V (positivePart f)).rnDeriv V.weight z.1).toReal -
        ((planeMarginal V (-(positivePart f))).rnDeriv V.weight z.1).toReal := by
  have := V.property.1.locallyCompactSpace
  have := weight_local V
  let g := positivePart f
  have := marginalLocal V g
  have hac : planeMarginal V g ≪ V.weight :=
    (withDensity_absolutelyContinuous V.val (w g)).map measurable_fst
  have hder := Measure.rnDeriv_pos hac
  have hp := ae_of_ae_map (μ := V.val.withDensity (w g)) measurable_fst.aemeasurable
    hder
  have ht := ae_of_ae_map (μ := V.val) measurable_fst.aemeasurable
    (Measure.rnDeriv_lt_top (planeMarginal V g) V.weight)
  have hz : planeMarginal V (-g) = 0 := by
    have hw : w (U := U) (-g) = 0 := by
      funext z
      exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (le_max_right _ _))
    change (V.val.withDensity (w (-g))).map Prod.fst = 0
    rw [hw]
    simp
  have hn := ae_of_ae_map (μ := V.val) measurable_fst.aemeasurable
    (Measure.rnDeriv_zero V.weight)
  filter_upwards [(ae_withDensity_iff (wmeas g)).mp hp,ht,hn] with z h hfin hzero
  intro hpos
  change 0 < ((planeMarginal V g).rnDeriv V.weight z.1).toReal -
    ((planeMarginal V (-g)).rnDeriv V.weight z.1).toReal
  rw [hz,hzero]
  simp only [Pi.zero_apply,ENNReal.toReal_zero,sub_zero]
  exact ENNReal.toReal_pos (h (ENNReal.ofReal_pos.mpr
    (lt_max_of_lt_left hpos)).ne').ne' hfin.ne

lemma positiveValues (V : Varifold U m) (hm : 1 ≤ m)
    (hv : V.LocallyBoundedFirstVariation)
    (ψ : ℕ → C(G N m, ℝ)) (hd : DenseRange ψ) :
    ∀ᵐ x ∂V.weight, ∀ P, 0 < V.theta x.val → V.theta x.val < ∞ →
      V.HasTheta x.val (V.theta x.val) → ValueAt V x ψ P →
      ValueAt V x (positivePart ∘ ψ) P := by
  obtain ⟨ν,hν⟩ := hv
  let F := fun n : ℕ => if n.unpair.2 = 0 then ψ n.unpair.1 else positivePart (ψ n.unpair.1)
  filter_upwards [Varifold.ae_variation_bound V hm ν.variation ⟨ν,hν,rfl⟩,approxAE V,
    ae_all_iff.mpr (fun n => (aeDiff V (F n)).and (aeDiff V (-(F n))))] with x hvar ha hdif
  intro P hp ht hθ he
  rw [← V.theta_eq_lowerTheta x.val ⟨_,hθ⟩] at ha
  have hb : Ratio V x ν := by
    obtain ⟨A,R,_,hR,hh⟩ := hvar
    refine ⟨ENNReal.ofReal A,ENNReal.ofReal_lt_top,?_⟩
    filter_upwards [Ioo_mem_nhdsGT hR.2.2.1] with r hr
    rw [Varifold.ballMass,Varifold.ambientWeight,
      Measure.map_apply measurable_subtype_coe measurableSet_ball]
    exact (hh r hr).2
  obtain ⟨u,_,hu,hu'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨Q,_,hq,_⟩ := extractPlane V hm x hp ht hθ ν hν hb ha F hdif u hu hu'
  have heq : P = Q := PlaneLimits.unique hd he (fun n => by
    simpa [F] using hq (Nat.pair n 0))
  subst Q
  intro n
  simpa [F] using hq (Nat.pair n 1)

lemma detect {ψ : ℕ → C(G N m, ℝ)} (hd : DenseRange ψ) {P S : G N m}
    (h : ∀ i, 0 < ψ i S → 0 < positivePart (ψ i) P) : S = P := by
  by_contra hn
  have hp := dist_pos.mpr hn
  let O := {f : C(G N m, ℝ) | 0 < f S ∧ f P < 0}
  have ho : IsOpen O := by
    have hS : Continuous (fun f : C(G N m, ℝ) => f S) := continuous_eval_const _
    have hP : Continuous (fun f : C(G N m, ℝ) => f P) := continuous_eval_const _
    exact (isOpen_lt (continuous_const (y := (0 : ℝ))) hS).inter (isOpen_lt hP continuous_const)
  have ne : O.Nonempty := by
    refine ⟨⟨fun x => dist x P - dist S P / 2,by fun_prop⟩,?_⟩
    change 0 < dist S P - dist S P / 2 ∧ dist P P - dist S P / 2 < 0
    rw [dist_self]
    constructor <;> linarith
  obtain ⟨i,hi⟩ := hd.exists_mem_open ho ne
  exact (not_lt_of_ge (max_le hi.2.le le_rfl)) (h i hi.1)

lemma finiteNear (V : Varifold U m) (x : U) :
    ∃ K ∈ 𝓝 x.val, V.ambientWeight K < ∞ := by
  have hu := V.property.1
  have := hu.locallyCompactSpace
  have := weight_local V
  let L := CompactExhaustion.choice U
  obtain ⟨j,hj⟩ := L.exists_mem x
  let K := (Subtype.val : U → E N) '' interior (L (j+1))
  have ho : IsOpen K := hu.isOpenMap_subtype_val _ isOpen_interior
  refine ⟨K,ho.mem_nhds ⟨x,L.subset_interior_succ j hj,rfl⟩,?_⟩
  rw [Varifold.ambientWeight,Measure.map_apply measurable_subtype_coe ho.measurableSet]
  unfold K
  rw [Set.preimage_image_eq _ Subtype.val_injective]
  exact (measure_mono interior_subset).trans_lt (L.isCompact _).measure_lt_top

end PositiveDensity
open PositiveDensity VarifoldTheory PlaneLimits

theorem positiveDensityRectifiability : positiveDensityRectifiabilitySpec := by
  intro N m U V hm hv hp
  obtain ⟨ψ,hd,h⟩ := fullScaleVarifoldPlane V hm hv hp
  obtain ⟨A,hs,ha,hr,hac⟩ := carried V hm (by
    filter_upwards [h] with x hx
    obtain ⟨P,_,hp',ht,hl,_⟩ := hx
    exact ⟨P,projected x P _ hp' ht hl⟩)
  obtain ⟨W,M,θ,T,hW,he⟩ := model V hs ha hr hac
  have hμ : W.ambientWeight = V.ambientWeight := by rw [Varifold.ambientWeight,he]; rfl
  have hw := ambient_limits hm hW
  rw [he,hμ] at hw
  have hpos : ∀ᵐ x ∂V.weight, 0 < θ x := by
    rw [← he,hW.weight_eq]
    exact (withDensity_absolutelyContinuous _ _).ae_le hW.1.2.2.2.2.2.2.1
  have hval : ∀ᵐ x ∂V.weight, ValueAt V x (positivePart ∘ ψ) (T x.val) := by
    filter_upwards [h,hw,hpos,positiveValues V hm hv ψ hd] with x hx ht hθ htest
    obtain ⟨P,hden,hp',hf,hl,hv'⟩ := hx
    obtain ⟨K,hk,hfin⟩ := finiteNear V x
    have eq := flatUnique hm V.property.2.1 hk hfin (projected x P _ hp' hf hl)
      (graphFlat hθ ht.2.1)
    rw [eq]
    exact htest P hp' hf hden hv'
  have hg : ∀ᵐ z ∂V.val, z.2 = T z.1.val := by
    filter_upwards [ae_of_ae_map (μ := V.val) measurable_fst.aemeasurable hval,
      ae_all_iff.mpr fun n => marginalPositive V (ψ n)] with z hz htest
    apply detect hd
    intro i hi
    exact (htest i hi).trans_eq (hz i)
  have eq : V = W := by
    apply Subtype.ext
    rw [hW.2,tangentGraphMeasure,← hW.weight_eq,he]
    have hmeas := hW.1.graph_aemeasurable
    rw [← hW.weight_eq,he] at hmeas
    rw [Varifold.weight,AEMeasurable.map_map_of_aemeasurable hmeas measurable_fst.aemeasurable]
    exact Measure.map_id.symm.trans (Measure.map_congr (hg.mono fun z hz => Prod.ext rfl hz))
  subst W
  exact ⟨M,θ,T,hW,tangent hm hW⟩

end A056
