import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_TANGENTIAL_AREA
import Mathlib.Topology.Compactness.Lindelof
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SurfaceCoareaChart
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Metric Function Filter
open scoped Topology NNReal ENNReal
namespace A056
namespace TangentialArea
variable {m n q d : ℕ} {S U : Set (E n)} {f : E n → E q}
  {T : E n → G n m} {D : E n → E n →L[ℝ] E q}

lemma patches (hu : IsOpen U) (hf : LocallyLipschitzOn U f) :
    ∃ V : ℕ → Set (E n), U ⊆ ⋃ i, V i ∧ ∀ i, IsOpen (V i) ∧
      Bornology.IsBounded (V i) ∧ ∃ L : ℝ≥0, LipschitzOnWith L f (V i) := by
  let I := {V : Set (E n) // IsOpen V ∧ Bornology.IsBounded V ∧
    ∃ L : ℝ≥0, LipschitzOnWith L f V}
  have aux (x) (hx : x ∈ U) : ∃ V : I, x ∈ V.val := by
    obtain ⟨L,W,hw,hL⟩ := hf hx
    rw [hu.nhdsWithin_eq hx] at hw
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hw
    exact ⟨⟨ball x r,isOpen_ball,isBounded_ball,L,hL.mono hb⟩,mem_ball_self hr⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨fun _ => ∅,empty_subset _,fun _ =>
      ⟨isOpen_empty, Bornology.isBounded_empty,0,by simp [LipschitzOnWith]⟩⟩
  let : Nonempty I := ⟨(aux x hx).choose⟩
  obtain ⟨a,ha⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
    (fun i : I => i.val) (fun i => i.property.1) (fun z hz => mem_iUnion.mpr (aux z hz))
  exact ⟨fun i => (a i).val,ha,fun i => (a i).property⟩

lemma rectCover {R : ℕ → Set (E n)} (hr : ∀ i, CountablyRectifiable d (R i))
    (he : (⋃ i, R i) =ᵐ[H d] S) : CountablyRectifiable d S := by
  choose A p hp hz using hr
  refine ⟨fun k => A (Nat.unpair k).1 (Nat.unpair k).2,
    fun k => p (Nat.unpair k).1 (Nat.unpair k).2,fun k => hp _ _,?_⟩
  apply measure_mono_null _ (measure_union_null (ae_eq_set.mp he).2 (measure_iUnion_null hz))
  intro x hx
  by_cases h : x ∈ ⋃ i, R i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    refine Or.inr (mem_iUnion.mpr ⟨i,hi,fun h' => ?_⟩)
    obtain ⟨j,hj⟩ := mem_iUnion.mp h'
    exact hx.2 (mem_iUnion.mpr ⟨Nat.pair i j,by simpa only [Nat.unpair_pair] using hj⟩)
  exact Or.inl ⟨hx.1,h⟩

lemma fiberCover {R : ℕ → Set (E n)} (hs : ∀ i, R i ⊆ S) {y : E q}
    (hz : H d (fiber (S \ ⋃ i, R i) f y) = 0) :
    (⋃ i, fiber (R i) f y) =ᵐ[H d] fiber S f y := by
  apply ae_eq_set.mpr
  constructor
  · apply measure_mono_null _ measure_empty
    rintro x ⟨hx,hn⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (hn ⟨hs i hi.1,hi.2⟩).elim
  · apply measure_mono_null _ hz
    rintro x ⟨hx,hn⟩
    refine ⟨⟨hx.1,fun h => ?_⟩,hx.2⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hn (mem_iUnion.mpr ⟨i,hi,hx.2⟩)

lemma sumSlices {R : ℕ → Set (E n)} (hd : Pairwise (Disjoint on R)) {y : E q}
    (hm : ∀ i, NullMeasurableSet (fiber (R i) f y) (H d))
    (he : (⋃ i, fiber (R i) f y) =ᵐ[H d] fiber S f y) (g : E n → ℝ≥0∞) :
    (∑' i, sliceLIntegral d (R i) f g y) = sliceLIntegral d S f g y := by
  have ha : Pairwise (AEDisjoint (H d) on fun i => fiber (R i) f y) := by
    intro i j hij
    exact ((hd hij).mono (show fiber (R i) f y ⊆ R i from fun _ h => h.1)
      (show fiber (R j) f y ⊆ R j from fun _ h => h.1)).aedisjoint
  unfold sliceLIntegral
  rw [← Measure.restrict_congr_set he,lintegral_iUnion₀ hm ha]

lemma refineCover {R V : ℕ → Set (E n)} (hr : ∀ i, R i ⊆ S ∧ MeasurableSet (R i))
    (he : (⋃ i, R i) =ᵐ[H m] S) (hv : S ⊆ ⋃ i, V i) (hm : ∀ i, MeasurableSet (V i)) :
    ∃ W : ℕ → Set (E n), Pairwise (Disjoint on W) ∧ (⋃ i, W i) =ᵐ[H m] S ∧
      ∀ i, MeasurableSet (W i) ∧ ∃ j k, W i ⊆ R j ∧ W i ⊆ V k := by
  classical
  let B := fun i => R (Nat.unpair i).1 ∩ V (Nat.unpair i).2
  refine ⟨disjointed B,disjoint_disjointed _,?_,fun i =>
    ⟨MeasurableSet.disjointed (fun j => (hr _).2.inter (hm _)) i,
      (Nat.unpair i).1,(Nat.unpair i).2,(disjointed_le B i).trans inter_subset_left,
      (disjointed_le B i).trans inter_subset_right⟩⟩
  rw [iUnion_disjointed]
  suffices (⋃ i, B i) = ⋃ i, R i by rwa [this]
  refine Subset.antisymm (iUnion_subset fun i => inter_subset_left.trans
    (subset_iUnion R (Nat.unpair i).1)) (iUnion_subset fun j x hx => ?_)
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hv ((hr j).1 hx))
  exact mem_iUnion.mpr ⟨Nat.pair j k, by simp only [B,Nat.unpair_pair]; exact ⟨hx,hk⟩⟩

def KernelTangent (d : ℕ) (S : Set (E n)) (T : E n → G n m)
    (D : E n → E n →L[ℝ] E q) (x : E n) : Prop :=
  ∃ P : G n d, HasApproxTangent S x P ∧ planeSubspace P = planeSubspace (T x) ⊓ (D x).ker

def Good (d : ℕ) (S : Set (E n)) (T : E n → G n m)
    (D : E n → E n →L[ℝ] E q) : Prop :=
  NullMeasurableSet S (H d) ∧ CountablyRectifiable d S ∧
  IsLocallyFiniteMeasure ((H d).restrict S) ∧
  ∀ᵐ x ∂(H d).restrict S, KernelTangent d S T D x

open private ae_zero_upper from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_FIBER_MEASURABILITY

lemma nullSlices
    (hq : 1 ≤ q) (hqm : q ≤ m) (hz : H m S = 0)
    {V : ℕ → Set (E n)} (hv : S ⊆ ⋃ i, V i)
    (hl : ∀ i, ∃ L : ℝ≥0, LipschitzOnWith L f (V i)) :
    ∀ᵐ y ∂euclideanVolume q, H (↑(m-q) : ℝ) (fiber S f y) = 0 := by
  have h (i) : ∀ᵐ y ∂euclideanVolume q, H (↑(m-q) : ℝ) (fiber (S ∩ V i) f y) = 0 := by
    obtain ⟨L,hL⟩ := hl i
    have b := slicing_bound hq (m-q) (hL.mono (inter_subset_right (s := S)))
    rw [Nat.add_sub_of_le hqm,measure_mono_null inter_subset_left hz,mul_zero] at b
    exact ae_zero_upper (μ := lebesgueVolume q) b
  filter_upwards [ae_all_iff.mpr h] with y hy
  apply measure_mono_null _ (measure_iUnion_null hy)
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hv hx.1)
  exact mem_iUnion.mpr ⟨i,⟨hx.1,hi⟩,hx.2⟩

lemma localSlices (hq : 1 ≤ q) (hqm : q ≤ m) [IsLocallyFiniteMeasure ((H m).restrict S)]
    {V : ℕ → Set (E n)} (hv : S ⊆ ⋃ i, V i)
    (hl : ∀ i, IsOpen (V i) ∧ Bornology.IsBounded (V i) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L f (V i)) :
    ∀ᵐ y ∂euclideanVolume q, ∀ x ∈ fiber S f y, ∃ W ∈ 𝓝 x,
      H (↑(m-q) : ℝ) (fiber S f y ∩ W) < ∞ := by
  have h (i) : ∀ᵐ y ∂euclideanVolume q, H (↑(m-q) : ℝ) (fiber (V i ∩ S) f y) < ∞ := by
    obtain ⟨ho,hb,L,hL⟩ := hl i
    have hm : (H m).restrict S (V i) < ∞ := hb.measure_lt_top
    rw [Measure.restrict_apply ho.measurableSet] at hm
    have b := slicing_bound hq (m-q) (hL.mono (inter_subset_left (t := S)))
    rw [Nat.add_sub_of_le hqm] at b
    have ht := b.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.div_ne_top
        (ENNReal.mul_ne_top (ω_lt_top q).ne (ω_lt_top _).ne) (ω_pos m).ne')
        (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hm.ne))
    simp only [upperIntegral,iInf_lt_iff] at ht
    obtain ⟨g,hg,hle,hfin⟩ := ht
    have hh : ∀ᵐ y ∂lebesgueVolume q, H (↑(m-q) : ℝ) (fiber (V i ∩ S) f y) < ∞ := by
      filter_upwards [ae_lt_top hg hfin.ne] with y hy using (hle y).trans_lt hy
    exact hh
  filter_upwards [ae_all_iff.mpr h] with y hy x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hv hx.1)
  refine ⟨V i,(hl i).1.mem_nhds hi,lt_of_le_of_lt (measure_mono ?_) (hy i)⟩
  exact fun z hz => ⟨⟨hz.2,hz.1.1⟩,hz.1.2⟩

/-- Transfer the kernel description from each piece to the entire fiber. -/
lemma glue (hd : d ≤ n) {R : ℕ → Set (E n)} (hsub : ∀ i, R i ⊆ S)
    (hr : ∀ i, Good d (R i) T D)
    (he : (⋃ i, R i) =ᵐ[H d] S)
    (hl : ∀ x ∈ S, ∃ W ∈ 𝓝 x, H d (S ∩ W) < ∞) :
    NullMeasurableSet S (H d) ∧ CountablyRectifiable d S ∧
      ∀ᵐ x ∂(H d).restrict S, KernelTangent d S T D x := by
  have hs := (NullMeasurableSet.iUnion fun i => (hr i).1).congr he
  have hc := rectCover (fun i => (hr i).2.1) he
  refine ⟨hs,hc,(ae_restrict_iff'₀ hs).mpr ?_⟩
  have hk := ae_all_iff.mpr fun i => (ae_restrict_iff'₀ (hr i).1).mp (hr i).2.2.2
  rcases Nat.eq_zero_or_pos d with rfl | hp
  · filter_upwards [he,hk] with x hx h hxS
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, R i from hx.symm ▸ hxS)
    obtain ⟨P,_,e⟩ := h i hi
    obtain ⟨W,hw,hfin⟩ := hl x hxS
    have : IsFiniteMeasure ((H 0).restrict (S ∩ W)) := isFiniteMeasure_restrict.mpr
      (by simpa using hfin.ne)
    refine ⟨HasApproxTangent.zeroPlane n,(LevelProof.local_iff hw _).mp
      (SurfaceCoareaChart.isolated ⟨hxS,mem_of_mem_nhds hw⟩),?_⟩
    rw [← e,show planeSubspace P = ⊥ from Submodule.finrank_eq_zero.mp P.property.2]
    exact Submodule.finrank_eq_zero.mp (HasApproxTangent.zeroPlane n).property.2
  · have hu := ae_all_iff.mpr fun i => ae_uniqueApproxTangent hp hd
      (hr i).2.1 (hr i).2.2.1
    filter_upwards [he,hk,hu,LevelProof.unique_local hp hd hc hl] with x hx h u v hxS
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, R i from hx.symm ▸ hxS)
    obtain ⟨P,hp,e⟩ := h i hi
    obtain ⟨Q,hq,_⟩ := v hxS hxS
    have hiq := hq.of_subset (hsub i) hp.1
    exact ⟨P,(u i hi).unique hiq hp ▸ hq,e⟩

lemma chartCover (hm : 1 ≤ m) (hn : m ≤ n) (hs : NullMeasurableSet S (H m))
    (hr : CountablyRectifiable m S) {V : ℕ → Set (E n)} (hv : S ⊆ ⋃ i, V i)
    (ho : ∀ i, IsOpen (V i)) (hl : ∀ i, ∃ L : ℝ≥0, LipschitzOnWith L f (V i)) :
    ∃ W : ℕ → Set (E n), Pairwise (Disjoint on W) ∧ (⋃ i, W i) =ᵐ[H m] S ∧
      ∀ i, W i ⊆ S ∧ SurfaceArea.Piece m (W i) ∧ ∃ L : ℝ≥0, LipschitzOnWith L f (W i) := by
  obtain ⟨R,hR,_,he⟩ := SurfaceArea.atlas hm hn hs hr
  obtain ⟨W,hd,hw,hh⟩ := refineCover (fun i => ⟨(hR i).1,(hR i).2.1⟩) he hv
    (fun i => (ho i).measurableSet)
  refine ⟨W,hd,hw,fun i => ?_⟩
  obtain ⟨hi,j,k,hj,hk⟩ := hh i
  obtain ⟨K,hK⟩ := hl k
  obtain ⟨A,p,L,M,ha,hp,e,hd,hl⟩ := (hR j).2.2
  refine ⟨hj.trans (hR j).1,⟨hi,A ∩ p ⁻¹' W i,p,L,M,ha.inter
    (hi.preimage hp.continuous.measurable),hp,?_,fun a h => hd a h.1,
    fun a h b g => hl a h.1 b g.1⟩,K,hK.mono hk⟩
  rw [image_inter_preimage,e.symm,inter_eq_self_of_subset_right hj]

lemma onPiece (hq : 1 ≤ q) (hqm : q ≤ m) (hn : m ≤ n) (ht : Measurable T)
    (hd : Measurable D) (hc : SurfaceAreaSpec.onCharts S f T D)
    {W : Set (E n)} (hw : W ⊆ S) (hp : SurfaceArea.Piece m W)
    (hl : ∃ L : ℝ≥0, LipschitzOnWith L f W)
    {g : E n → ℝ≥0∞} (hg : AEMeasurable g ((H m).restrict S)) :
    AEMeasurable (sliceLIntegral (↑(m-q) : ℝ) W f g) (euclideanVolume q) ∧
    (∫⁻ x in W, g x * SurfaceCoareaChart.J T D x ∂H m) =
      (∫⁻ y, sliceLIntegral (↑(m-q) : ℝ) W f g y ∂euclideanVolume q) ∧
    ∀ᵐ y ∂euclideanVolume q, Good (m-q) (fiber W f y) T D := by
  obtain ⟨_,A,p,L,M,ha,hp,rfl,_,hb⟩ := hp
  obtain ⟨K,hK⟩ := hl
  exact SurfaceCoareaChart.chart hq hqm hn ha.nullMeasurableSet hp.lipschitzOnWith hb hK
    ht hd (fun h => hc (fun _ hx => hw (h hx))) (hg.mono_set hw)

end TangentialArea

open TangentialArea

theorem tangentialArea : TangentialAreaSpec.statement := by
  intro m n q hm hn S U f hs hr hfin hu hsu hf
  obtain ⟨T,D,ht,hd,ha,hc⟩ := ChartDifferential.chartDifferential hm hn hs hr hfin hu hsu hf
  refine ⟨T,D,ht,hd,ha,hc,fun hq => SurfaceArea.area hm hn hq hs hr hfin hu hsu hf hc,?_⟩
  intro hq hqm
  obtain ⟨V,hv,hL⟩ := patches hu hf
  have cov := hsu.trans hv
  have lip := fun i => (hL i).2.2
  obtain ⟨W,hw,he,h⟩ := chartCover hm hn hs hr cov (fun i => (hL i).1) lip
  have hz := nullSlices hq hqm (ae_eq_set.mp he).2 (sdiff_subset.trans cov) lip
  have sub := fun i => (h i).1
  have pieces := fun {g : E n → ℝ≥0∞} (hg : AEMeasurable g ((H m).restrict S)) (i : ℕ) =>
    onPiece hq hqm hn ht hd hc (sub i) (h i).2.1 (h i).2.2 hg
  constructor
  · intro g hg
    have ai := fun i => (pieces hg i).1
    have ew : (fun y => ∑' i, sliceLIntegral (↑(m-q) : ℝ) (W i) f g y) =ᵐ[euclideanVolume q]
        sliceLIntegral (↑(m-q) : ℝ) S f g := by
      filter_upwards [hz,ae_all_iff.mpr fun i => (pieces hg i).2.2] with y hy hgood
      exact sumSlices hw (fun i => (hgood i).1) (fiberCover sub hy) g
    refine ⟨(AEMeasurable.tsum ai).congr ew,?_⟩
    rw [← Measure.restrict_congr_set he,lintegral_iUnion (fun i => (h i).2.1.1) hw,
      ← lintegral_congr_ae ew,lintegral_tsum ai]
    exact tsum_congr fun i => (pieces hg i).2.1
  · have good := ae_all_iff.mpr fun i =>
      (pieces (g := fun _ => 1) aemeasurable_const i).2.2
    filter_upwards [hz,good,localSlices hq hqm cov hL] with y hy hgood hloc
    exact glue ((Nat.sub_le m q).trans hn) (fun i _ hx => ⟨sub i hx.1,hx.2⟩)
      hgood (fiberCover sub hy) hloc

end A056
