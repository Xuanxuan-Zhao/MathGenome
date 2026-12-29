import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_VARIFOLD
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_TANGENT_COMPATIBILITY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GrassmannPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiableVarifoldData

open MeasureTheory Set Filter
open scoped ENNReal
namespace A056.VarifoldTheory

variable {N m : ℕ} {U M : Set (E N)} {T R : E N → G N m}

private lemma zeroTangents (hr : CountablyRectifiable 0 M) :
    HasChartTangents M (fun _ => zeroPlane N) := by
  obtain ⟨D,f,_,hc⟩ := hr
  let A := fun i => M ∩ {f i 0}
  refine ⟨A,measure_mono_null ?_ hc, fun i => ⟨inter_subset_left,?_,?_⟩⟩
  · intro x hx
    refine ⟨hx.1, fun h => hx.2 ?_⟩
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,hx.1,congrArg (f i) (Subsingleton.elim y 0)⟩
  · apply lt_of_le_of_lt (measure_mono (show A i ⊆ {f i 0} from inter_subset_right))
    simp [H_zero]
  · refine measure_mono_null (t := ∅) ?_ measure_empty
    intro x hx
    apply hx.2
    apply hasApproxTangent_isolated (δ := 1) one_pos
    exact Subset.antisymm (fun y hy => (show y = f i 0 from hy.1.2).trans
      (show x = f i 0 from hx.1.2).symm)
      (singleton_subset_iff.mpr ⟨hx.1,Metric.mem_ball_self one_pos⟩)

private lemma cover (hm : 1 ≤ m) (hn : m ≤ N) (hr : CountablyRectifiable m M) :
    ∃ B : ℕ → Set (E N), H m (M \ ⋃ i, B i) = 0 ∧
      ∀ i, MeasurableSet (B i) ∧ H m (B i) < ∞ := by
  obtain ⟨C,hC,hcov,h⟩ := RectifiableStructure.parametrizations hm hn hr 1 one_pos
  obtain ⟨B,hB⟩ := (hC.insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨B,measure_mono_null (sdiff_subset_sdiff_right ?_) hcov,fun i => ?_⟩
  · rw [← sUnion_range, ← hB]
    exact sUnion_mono (subset_insert _ _)
  · have hi : B i ∈ insert ∅ C := hB.symm ▸ mem_range_self i
    rcases mem_insert_iff.mp hi with e|hi
    · simp [e]
    obtain ⟨K,f,L,_,hk,hf,e,_⟩ := h _ hi
    rw [e]
    refine ⟨(hk.image hf.continuous).measurableSet,
      lt_of_le_of_lt (H_image_le_lipschitz hf.lipschitzOnWith (Nat.cast_nonneg m)) ?_⟩
    rw [H_eq_euclideanVolume, ENNReal.rpow_natCast]
    exact ENNReal.mul_lt_top (by finiteness) hk.measure_lt_top

theorem tangents : VarifoldSpec.tangents := by
  intro N m M hn hs hr
  rcases m.eq_zero_or_pos with rfl|hm
  · exact ⟨_,measurable_const,zeroTangents hr⟩
  obtain ⟨B,hc,hB⟩ := cover hm hn hr
  let D := fun i => disjointed B i ∩ M
  have hd (i) : MeasurableSet (disjointed B i) :=
    MeasurableSet.disjointed (fun j => (hB j).1) i
  have hs' (i) : NullMeasurableSet (D i) (H m) := (hd i).nullMeasurableSet.inter hs
  have hf (i) : H m (D i) < ∞ :=
    (measure_mono (inter_subset_left.trans (disjointed_le B i))).trans_lt (hB i).2
  have localT (i) : ∃ g : E N → G N m, Measurable g ∧
      ∀ᵐ x ∂(H m).restrict (D i), HasApproxTangent (D i) x (g x) := by
    have : IsFiniteMeasure ((H m).restrict (D i)) := isFiniteMeasure_restrict.mpr (hf i).ne
    have hri : CountablyRectifiable m (D i) := by
      obtain ⟨A,f,hf',hz⟩ := hr
      exact ⟨A,f,hf',measure_mono_null (sdiff_subset_sdiff_left inter_subset_right) hz⟩
    obtain ⟨g,hg,ha,_⟩ := flatBlowup hm hn (hs' i) hri inferInstance
    exact ⟨g,hg,ha.mono fun _ hx => hx.2.2.2.1⟩
  choose g hg ha using localT
  obtain ⟨T,hT,he⟩ := exists_measurable_piecewise (disjointed B) hd g hg
    (fun _ _ hij _ hx => (Set.disjoint_left.mp (disjoint_disjointed B hij) hx.1 hx.2).elim)
  refine ⟨T,hT,D,measure_mono_null ?_ hc,fun i => ⟨inter_subset_right,hf i,?_⟩⟩
  · intro x hx
    refine ⟨hx.1,fun h => hx.2 ?_⟩
    rw [← iUnion_disjointed] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,hi,hx.1⟩
  · have hz := ae_iff.mp (ha i)
    rw [Measure.restrict_apply₀' (hs' i)] at hz
    apply measure_mono_null _ hz
    intro x hx
    exact ⟨fun h => hx.2 ((he i hx.1.1).symm ▸ h),hx.1⟩

theorem overlap : VarifoldSpec.overlap := by
  intro N m M L T R hr hl ht hv
  rcases m.eq_zero_or_pos with rfl|hm
  · have e (P : G N 0) : planeSubspace P = ⊥ := Submodule.finrank_eq_zero.mp P.property.2
    refine Eventually.of_forall fun x _ => Subtype.ext ?_
    rw [plane_projection,plane_projection (R x),e,e]
  · have hn : m ≤ N := by
      rw [← (T 0).property.2]
      simpa [E] using (T 0).val.range.finrank_le
    exact chartTangentCompatibility hm hn hr hl ht hv

private lemma surfaceAgreement (hu : IsOpen U) (hs : NullMeasurableSet M (H m))
    (hr : CountablyRectifiable m M) (ht : HasChartTangents M T) (hv : HasChartTangents M R) :
    (fun x : U => T x.val) =ᵐ[surfaceMeasure U m M] (fun x => R x.val) := by
  apply (ae_restrict_iff_subtype (μ := (H m).restrict M)
    (p := fun x => T x = R x) hu.measurableSet).mp
  apply ae_restrict_of_ae
  exact (ae_restrict_iff'₀ hs).mpr ((overlap hr hr ht hv).mono fun _ h hx => h ⟨hx,hx⟩)

theorem realization : VarifoldSpec.realization := by
  intro N m U M θ T hu hn hsub hs hr ht ha hp hl
  obtain ⟨R,hR,hv⟩ := tangents hn hs hr
  have ht' : AEMeasurable (fun x : U => T x.val) (surfaceMeasure U m M) :=
    (hR.comp measurable_subtype_coe).aemeasurable.congr (surfaceAgreement hu hs hr hv ht)
  have pres : IsRectifiablePresentation M θ T := ⟨hsub,hs,hr,ht,ht',ha,hp,hl⟩
  have := hu.locallyCompactSpace
  have := plane_compact N m
  have : IsFiniteMeasureOnCompacts (tangentGraphMeasure M θ T) := by
    constructor
    intro K hK
    rw [tangentGraphMeasure, Measure.map_apply_of_aemeasurable pres.graph_aemeasurable
      hK.measurableSet]
    have hsubK : (fun x : U => (x,T x.val)) ⁻¹' K ⊆ Prod.fst '' K :=
      fun x hx => ⟨(x,T x.val),hx,rfl⟩
    exact (measure_mono hsubK).trans_lt (hK.image continuous_fst).measure_lt_top
  have rad : IsRadon (tangentGraphMeasure M θ T) :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  exact ⟨⟨tangentGraphMeasure M θ T,hu,hn,rad⟩,pres,rfl⟩

theorem representation : VarifoldSpec.representation := by
  intro N m U M θ T V h
  refine ⟨h.weight_eq,?_,?_,fun hi => ⟨M,θ,T,h,hi⟩⟩
  · intro φ hφ
    rw [h.2,h.1.lintegral_graph hφ]
    exact lintegral_congr fun _ => mul_comm _ _
  · intro R hv
    have hr := h.1.2.2.1
    have he := surfaceAgreement V.property.1 h.1.2.1 hr h.1.2.2.2.1 hv
    rw [h.2]
    apply Measure.map_congr
    filter_upwards [(withDensity_absolutelyContinuous (surfaceMeasure U m M)
      (fun x => ENNReal.ofReal (θ x))).ae_le he] with x hx
    exact Prod.ext rfl hx

theorem bundle : VarifoldSpec.bundle :=
  ⟨GrassmannPush.weight_radon,GrassmannPush.push_radon,GrassmannPush.push_test⟩

end A056.VarifoldTheory
