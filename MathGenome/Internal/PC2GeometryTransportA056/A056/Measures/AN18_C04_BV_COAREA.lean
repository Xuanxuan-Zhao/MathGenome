import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C04_BV_COAREA
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LayerVariation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothLevels
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.StrictBV
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace A056
namespace Coarea
variable {n : ℕ} {Ω U : Set (E n)} {u : E n → ℝ}

lemma levelInt (h : MeasurableSet U) (hc : IsCompact (closure U))
    (hu : IntegrableOn u U) (t : ℝ) :
    IntegrableOn (characteristic (superlevel U u t)) U := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hc.measure_lt_top⟩
  exact (integrable_const (1 : ℝ)).indicator₀
    (h.nullMeasurableSet.inter (hu.aemeasurable.nullMeasurableSet_preimage
      (measurableSet_Ioi (a := t))))

def error (U : Set (E n)) (v u : E n → ℝ) (t : ℝ) :=
  ∫ x in U, ‖characteristic (superlevel U v t) x - characteristic (superlevel U u t) x‖

lemma errorMeas (h : MeasurableSet U) {v : E n → ℝ}
    (hv : AEMeasurable v (volume.restrict U)) (hu : AEMeasurable u (volume.restrict U)) :
    Measurable (error U v u) := by
  open Layer in
    have hm : Measurable (fun p : ℝ × E n =>
        ‖step (hv.mk v p.2) p.1 - step (hu.mk u p.2) p.1‖) :=
      ((step_meas (hv.measurable_mk.comp measurable_snd) measurable_fst).sub
        (step_meas (hu.measurable_mk.comp measurable_snd) measurable_fst)).norm
    convert (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict U)).measurable using 1
    funext t
    apply integral_congr_ae
    filter_upwards [level_ae h Subset.rfl hv t, level_ae h Subset.rfl hu t] with x a b
    rw [a,b]

lemma sublevels (h : MeasurableSet U) (hc : IsCompact (closure U))
    (hu : IntegrableOn u U) {v : ℕ → E n → ℝ} (hv : ∀ j, IntegrableOn (v j) U)
    (ht : Tendsto (fun j => ∫ x in U, ‖v j x - u x‖) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ t : ℝ ∂volume,
      Tendsto (fun j => error U (v (k j)) u t) atTop (𝓝 0) := by
  suffices TendstoInMeasure volume (fun j => error U (v j) u) atTop (0 : ℝ → ℝ) from
    this.exists_seq_tendsto_ae
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have ht' := (ENNReal.continuous_ofReal.tendsto _).comp ht
  rw [ENNReal.ofReal_zero] at ht'
  apply ht'.congr
  intro j
  rw [sub_zero, eLpNorm_one_eq_lintegral_enorm
    (errorMeas h (hv j).aemeasurable hu.aemeasurable).aestronglyMeasurable]
  simp only [Function.comp_apply]
  rw [ofReal_integral_norm_eq_lintegral_enorm (f := fun x => v j x - u x) ((hv j).sub hu),
    ← layerDistance h Subset.rfl (hv j).aemeasurable hu.aemeasurable]
  apply lintegral_congr
  intro t
  exact (enorm_integral_norm_eq_lintegral_enorm
    ((levelInt h hc (hv j) t).sub (levelInt h hc hu t))).symm


lemma zeroDim (v : E 0 → ℝ) (W : Set (E 0)) : bvVariation v W = 0 := by
  have h (X : E 0 → E 0) (x : E 0) : divergence X x = 0 := by
    have z : (fderiv ℝ X x).toLinearMap = 0 := Subsingleton.elim _ _
    simp [divergence,z]
  simp [bvVariation, h]

lemma reverseBound (h : IsOpen U) (hc : IsCompact (closure U))
    (hu : IntegrableOn u U) (hf : bvVariation u U < ⊤) :
    (∫⁻ t : ℝ, perimeter (superlevel U u t) U) ≤ bvVariation u U := by
  by_cases hn : n = 0
  · subst n
    simp [perimeter, zeroDim]
  obtain ⟨v, hv, ht, hg⟩ := strictBV h hu hf
  obtain ⟨k, hk, ha⟩ := sublevels h.measurableSet hc hu (fun j => (hv j).2.1.1) ht
  let f := fun j t => perimeter (superlevel U (v (k j)) t) U
  have hm (j) : Measurable (f j) :=
    Layer.perimeter_meas h.measurableSet hc Subset.rfl (hv (k j)).2.1.1.aemeasurable
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (u := atTop) hm).trans ?_)
  · filter_upwards [ha] with t ht'
    exact BV.lsc (Strict.localLimit (levelInt h.measurableSet hc hu t)
      (fun j => levelInt h.measurableSet hc (hv (k j)).2.1.1 t) ht') Subset.rfl
  · have hl := (ENNReal.continuous_ofReal.tendsto _).comp (hg.comp hk.tendsto_atTop)
    rw [ENNReal.ofReal_toReal hf.ne] at hl
    apply le_of_eq
    apply Tendsto.liminf_eq
    apply hl.congr
    intro j
    simp only [Function.comp_apply]
    rw [ofReal_integral_norm_eq_lintegral_enorm (hv (k j)).2.2.1]
    have he := (smoothLevels (Nat.one_le_iff_ne_zero.mpr hn) h hc (hv (k j)).1
      (hv (k j)).2.1).2
    simpa only [ofReal_norm] using he.symm

lemma localEq (ho : IsOpen Ω) (hu : IsBVLoc Ω u)
    (h : IsOpen U) (hc : IsCompact (closure U)) (hs : closure U ⊆ Ω) :
    bvVariation u U = ∫⁻ t : ℝ, perimeter (superlevel Ω u t) U := by
  refine le_antisymm (layerVariation ho hu h hc hs).2 ?_
  refine le_trans ?_ (reverseBound h hc ((hu.1 _ hc hs).mono_set subset_closure) (hu.2 U h hc hs))
  apply lintegral_mono
  intro t
  unfold perimeter bvVariation
  refine iSup_mono fun X => iSup_mono fun _ => iSup_mono fun _ => le_of_eq ?_
  apply congrArg ENNReal.ofReal
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem h.measurableSet] with x hx
  simp [superlevel,characteristic,indicator,hx,hs (subset_closure hx)]


section Extension
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
def Identity (μ : Measure X) (P : ℝ → Measure X) (A : Set X) : Prop :=
  Measurable (fun t => P t A) ∧ μ A = ∫⁻ t : ℝ, P t A

lemma finiteExtension (μ : Measure X) (P : ℝ → Measure X)
    (hf : μ univ < ⊤) (hp : ∀ t, P t univ < ⊤)
    (hop : ∀ A, IsOpen A → Identity μ P A) :
    ∀ A, MeasurableSet A → Identity μ P A := by
  apply MeasurableSpace.induction_on_inter (C := fun A _ => Identity μ P A)
    BorelSpace.measurable_eq isPiSystem_isOpen
  · exact hop _ isOpen_empty
  · exact hop
  · intro A hA ih
    have hu := hop _ isOpen_univ
    have e (t) : P t Aᶜ = P t univ - P t A :=
      measure_compl hA ((measure_mono (subset_univ A)).trans_lt (hp t)).ne
    have ha : μ A < ⊤ := (measure_mono (subset_univ A)).trans_lt hf
    unfold Identity
    simp_rw [e]
    refine ⟨hu.1.sub ih.1, ?_⟩
    rw [lintegral_sub ih.1 (by rw [← ih.2]; exact ha.ne)
      (Eventually.of_forall fun t => measure_mono (subset_univ A)),
      ← hu.2, ← ih.2, measure_compl hA ha.ne]
  · intro s hd hm ih
    unfold Identity
    simp_rw [measure_iUnion hd hm]
    refine ⟨Measurable.tsum (fun i => (ih i).1), ?_⟩
    rw [lintegral_tsum (fun i => (ih i).1.aemeasurable)]
    exact tsum_congr fun i => (ih i).2

lemma extendAll (μ : Measure X) (P : ℝ → Measure X) (W : ℕ → Set X)
    (hw : ∀ i, IsOpen (W i)) (hm : Monotone W) (he : ⋃ i, W i = univ)
    (hf : ∀ i, μ (W i) < ⊤) (hp : ∀ i t, P t (W i) < ⊤)
    (hop : ∀ i A, IsOpen A → A ⊆ W i → Identity μ P A)
    (A : Set X) (hA : MeasurableSet A) : Identity μ P A := by
  have hi (i) : Identity μ P (A ∩ W i) := by
    have hs := finiteExtension (μ.restrict (W i)) (fun t => (P t).restrict (W i))
      (by rw [Measure.restrict_apply_univ]; exact hf i)
      (fun t => by rw [Measure.restrict_apply_univ]; exact hp i t)
      (fun B hB => by
        unfold Identity
        simp_rw [Measure.restrict_apply hB.measurableSet]
        exact hop i _ (hB.inter (hw i)) inter_subset_right) A hA
    unfold Identity at hs
    simp_rw [Measure.restrict_apply hA] at hs
    exact hs
  have mono : Monotone (fun i => A ∩ W i) := fun _ _ h => inter_subset_inter_right _ (hm h)
  have eq (ν : Measure X) : ν A = ⨆ i, ν (A ∩ W i) := by
    rw [← mono.measure_iUnion, ← inter_iUnion, he, inter_univ]
  unfold Identity
  simp_rw [eq]
  refine ⟨Measurable.iSup fun i => (hi i).1, ?_⟩
  rw [lintegral_iSup (fun i => (hi i).1) (fun _ _ h _ => measure_mono (mono h))]
  exact iSup_congr fun i => (hi i).2
end Extension


structure Windows (Ω : Set (E n)) where
  W : ℕ → Set (E n)
  op : ∀ i, IsOpen (W i)
  compact : ∀ i, IsCompact (closure (W i))
  sub : ∀ i, closure (W i) ⊆ Ω
  mono : Monotone W
  cover : ⋃ i, W i = Ω

lemma windows (ho : IsOpen Ω) : Nonempty (Windows Ω) := by
  have := ho.locallyCompactSpace
  let K := CompactExhaustion.choice Ω
  let W := fun i => Subtype.val '' interior (K i)
  have hs (i) : closure (W i) ⊆ Subtype.val '' K i :=
    closure_minimal (image_mono interior_subset) ((K.isCompact i).image continuous_subtype_val).isClosed
  have hs' (i) : closure (W i) ⊆ Ω := (hs i).trans (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  refine ⟨⟨W, fun i => ho.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior,
    fun i => ((K.isCompact i).image continuous_subtype_val).of_isClosed_subset
      isClosed_closure (hs i), hs', fun _ _ h => image_mono (interior_mono (K.subset h)), ?_⟩⟩
  refine Subset.antisymm (iUnion_subset fun i => subset_closure.trans (hs' i)) ?_
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (show (⟨x,hx⟩ : Ω) ∈ ⋃ i, K i by rw [K.iUnion_eq]; trivial)
  exact mem_iUnion.mpr ⟨i+1, ⟨x,hx⟩, K.subset_interior_succ i hi, rfl⟩

lemma variationMono (hs : U ⊆ Ω) : bvVariation u U ≤ bvVariation u Ω := by
  refine iSup_le fun X => iSup_le fun h => iSup_le fun b =>
    le_iSup_of_le X (le_iSup_of_le (show IsBVTest Ω X from ⟨h.1,h.2.1,h.2.2.trans hs⟩)
      (le_iSup_of_le b ?_))
  rw [BV.action_eq u h.2.2, BV.action_eq u (h.2.2.trans hs)]

lemma goodLevels (ho : IsOpen Ω) (hu : IsBVLoc Ω u) (w : Windows Ω) :
    ∃ G : Set ℝ, MeasurableSet G ∧ (∀ᵐ t : ℝ ∂volume, t ∈ G) ∧
      ∀ t ∈ G, HasLocallyFinitePerimeter Ω (superlevel Ω u t) := by
  let F := fun i t => perimeter (superlevel Ω u t) (w.W i)
  have hm (i) : Measurable (F i) :=
    (layerVariation ho hu (w.op i) (w.compact i) (w.sub i)).1
  have ha (i) : ∀ᵐ t : ℝ ∂volume, F i t < ⊤ :=
    ae_lt_top (hm i) (by
      unfold F
      rw [← localEq ho hu (w.op i) (w.compact i) (w.sub i)]
      exact (hu.2 _ (w.op i) (w.compact i) (w.sub i)).ne)
  refine ⟨⋂ i, {t | F i t < ⊤}, MeasurableSet.iInter fun i =>
    measurableSet_lt (hm i) measurable_const, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr ha] with t ht
    exact mem_iInter.mpr ht
  intro t ht
  have hn : NullMeasurableSet (superlevel Ω u t) volume := by
    change NullMeasurableSet (Ω ∩ u ⁻¹' Ioi t) volume
    rw [inter_comm, ← w.cover, inter_iUnion]
    apply NullMeasurableSet.iUnion
    intro i
    apply (nullMeasurableSet_restrict (w.op i).measurableSet.nullMeasurableSet).mp
    exact ((hu.1 _ (w.compact i) (w.sub i)).mono_set subset_closure).aemeasurable.nullMeasurableSet_preimage
      measurableSet_Ioi
  refine ⟨fun _ hx => hx.1, hn, fun K hc _ => ?_, fun V _ hc hs => ?_⟩
  · have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
    exact (integrable_const (1 : ℝ)).indicator₀ (hn.mono Measure.restrict_le_self)
  · obtain ⟨i, hi⟩ := hc.elim_directed_cover w.W w.op (by rw [w.cover]; exact hs) w.mono.directed_le
    exact (variationMono (subset_closure.trans hi)).trans_lt (mem_iInter.mp ht i)


lemma mass (ho : IsOpen Ω) {D : LocalVectorMeasure Ω (E n)}
    (hd : RepresentsGradient Ω u D) (h : IsOpen U) (hs : U ⊆ Ω) :
    D.variation (Subtype.val ⁻¹' U) = bvVariation u U :=
  (((bvVariation_theorem ho hd.1).2.1 D hd).2.2 U h hs).symm

lemma identityAll (ho : IsOpen Ω) (hu : IsBVLoc Ω u) (w : Windows Ω)
    {G : Set ℝ} (hm : MeasurableSet G) (ha : ∀ᵐ t : ℝ ∂volume, t ∈ G)
    (P : ℝ → Measure Ω)
    (hg : ∀ t ∈ G, HasLocallyFinitePerimeter Ω (superlevel Ω u t) ∧
        IsPerimeterMeasure (superlevel Ω u t) (P t))
    (hz : ∀ t ∉ G, P t = 0)
    {D : LocalVectorMeasure Ω (E n)} (hd : RepresentsGradient Ω u D) :
    ∀ A, MeasurableSet A → Identity D.variation P A := by
  have ep (t) (ht : t ∈ G) (U : Set (E n)) (h : IsOpen U) (hs : U ⊆ Ω) :
      P t (Subtype.val ⁻¹' U) = perimeter (superlevel Ω u t) U := by
    obtain ⟨M,hM,e⟩ := (hg t ht).2
    rw [e]
    exact mass ho hM h hs
  apply extendAll _ _ (fun i => Subtype.val ⁻¹' w.W i)
    (fun i => (w.op i).preimage continuous_subtype_val)
    (fun _ _ h => preimage_mono (w.mono h))
  · rw [← preimage_iUnion, w.cover]
    exact eq_univ_of_forall fun x => x.property
  · intro i
    rw [mass ho hd (w.op i) (subset_closure.trans (w.sub i))]
    exact hu.2 _ (w.op i) (w.compact i) (w.sub i)
  · intro i t
    by_cases ht : t ∈ G
    · rw [ep t ht _ (w.op i) (subset_closure.trans (w.sub i))]
      exact (hg t ht).1.2.2.2 _ (w.op i) (w.compact i) (w.sub i)
    · simp [hz t ht]
  intro i A hA hs
  let V := Subtype.val '' A
  have hV : IsOpen V := ho.isOpenEmbedding_subtypeVal.isOpenMap _ hA
  have hsub : V ⊆ w.W i := image_subset_iff.mpr hs
  have hc := (w.compact i).of_isClosed_subset isClosed_closure (closure_mono hsub)
  have hs' := (closure_mono hsub).trans (w.sub i)
  have he : (Subtype.val ⁻¹' V : Set Ω) = A := preimage_image_eq _ Subtype.val_injective
  rw [← he]
  have eq (t) (ht : t ∈ G) := ep t ht V hV (subset_closure.trans hs')
  constructor
  · have e : (fun t => P t (Subtype.val ⁻¹' V)) =
        G.indicator (fun t => perimeter (superlevel Ω u t) V) := by
      funext t
      by_cases ht : t ∈ G
      · rw [indicator_of_mem ht, eq t ht]
      · simp [ht,hz t ht]
    rw [e]
    exact (layerVariation ho hu hV hc hs').1.indicator hm
  · rw [mass ho hd hV (subset_closure.trans hs'), localEq ho hu hV hc hs']
    exact lintegral_congr_ae (ha.mono fun t ht => (eq t ht).symm)

end Coarea
open Coarea

theorem bvCoarea : bvCoareaSpec := by
  intro n Ω u ho hu
  obtain ⟨w⟩ := windows ho
  obtain ⟨G,hm,ha,hg⟩ := goodLevels ho hu w
  have existsP (t : ℝ) : ∃ p : Measure Ω,
      (t ∈ G → IsPerimeterMeasure (superlevel Ω u t) p) ∧ (t ∉ G → p = 0) := by
    by_cases ht : t ∈ G
    · obtain ⟨D,hd⟩ := BV.existsGradient ho (hg t ht).2.2
      exact ⟨D.variation, fun _ => ⟨D,hd,rfl⟩, fun h => (h ht).elim⟩
    exact ⟨0, fun h => (ht h).elim, fun _ => rfl⟩
  choose P hP using existsP
  refine ⟨G,hm,ha,P,fun t ht => ⟨hg t ht,(hP t).1 ht⟩,fun t => (hP t).2,?_⟩
  intro A hA
  have H := fun (D : LocalVectorMeasure Ω (E n)) (hd : RepresentsGradient Ω u D) =>
    identityAll ho hu w hm ha P (fun t ht => ⟨hg t ht,(hP t).1 ht⟩)
      (fun t => (hP t).2) hd A hA
  obtain ⟨D,hd⟩ := BV.existsGradient ho hu
  exact ⟨(H D hd).1, fun M hM => (H M hM).2⟩

end A056

