import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SurfaceArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ChartDifferential
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TangentialGram
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Metric Set Function
open scoped Topology NNReal ENNReal
namespace A056.SurfaceArea
open SurfaceAreaSpec ChartDifferential
open private A056.Area.jac_meas from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA
variable {m n q : ℕ} {S U R : Set (E n)} {f : E n → E q}
  {T : E n → G n m} {D : E n → E n →L[ℝ] E q} {g : E n → ℝ≥0∞}

theorem nullImage : SurfaceAreaSpec.nullImage := by
  intro m n q U N f hf hn hz
  have localCover : ∀ x ∈ N, ∃ V ∈ 𝓝[N] x, H m (f '' V) = 0 := by
    intro x hx
    obtain ⟨K,V,hv,hK⟩ := (hf.mono hn) hx
    have b := H_image_le_lipschitz (hK.mono (inter_subset_left (t := N))) (Nat.cast_nonneg m)
    rw [measure_mono_null inter_subset_right hz, mul_zero] at b
    exact ⟨V ∩ N, inter_mem hv self_mem_nhdsWithin, le_zero_iff.mp b⟩
  choose! V hV hnull using localCover
  obtain ⟨t, ht, hc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin hV
  apply measure_mono_null (image_mono (f := f) hcover)
  simp only [image_iUnion]
  exact (measure_biUnion_null_iff hc).2 fun x hx => hnull x (ht hx)

lemma restricted (hm : 1 ≤ m) (hn : m ≤ n) {V A : Set (E m)} {p : E m → E n}
    (hv : IsOpen V) (hp : LocallyLipschitzOn V p) (ha : MeasurableSet A) (hs : A ⊆ V)
    {w : E m → ℝ≥0∞} (hw : AEMeasurable w (volume.restrict A)) :
    AEMeasurable (weightedMultiplicity A p w) (H m) ∧
    (∫⁻ a in A, w a * columnJacobianAtENNReal p a) =
      ∫⁻ y, weightedMultiplicity A p w y ∂H m := by
  have hi : AEMeasurable (A.indicator w) volume := (aemeasurable_indicator_iff ha).2 hw
  have e : weightedMultiplicity V p (A.indicator w) = weightedMultiplicity A p w := by
    funext y
    rw [Area.weighted_tsum,Area.weighted_tsum,tsum_subtype _ (A.indicator w),tsum_subtype _ w]
    apply tsum_congr
    intro a
    by_cases h : a ∈ A
    · simp [indicator, fiber, h, hs h]
    · rw [indicator_of_notMem (show a ∉ fiber A p y from fun k => h k.1)]
      by_cases k : a ∈ fiber V p y
      · rw [indicator_of_mem k,indicator_of_notMem h]
      · rw [indicator_of_notMem k]
  obtain ⟨h1,h2⟩ := Area.area hm hn hv hp (hi.restrict (s := V))
  rw [e] at h1 h2
  refine ⟨h1, ?_⟩
  rw [← h2]
  simp_rw [← indicator_mul_left]
  rw [lintegral_indicator ha,Measure.restrict_restrict ha,inter_eq_self_of_subset_left hs]

lemma chartArea (hm : 1 ≤ m) (hn : m ≤ n) {A : Set (E m)} {p : E m → E n}
    {L : ℝ≥0} (hp : LipschitzWith L p) (ha : MeasurableSet A) (hi : InjOn p A)
    (hr : MeasurableSet (p '' A)) (hg : AEMeasurable (g ∘ p) (volume.restrict A)) :
    AEMeasurable g ((H m).restrict (p '' A)) ∧
    (∫⁻ a in A, g (p a) * columnJacobianAtENNReal p a) = ∫⁻ x in p '' A, g x ∂H m := by
  have e : weightedMultiplicity A p (g ∘ p) = (p '' A).indicator g := by
    funext x
    rw [Area.weighted_tsum]
    simp only [comp_apply]
    rw [← tsum_image g (hi.mono (show fiber A p x ⊆ A from fun _ h => h.1))]
    by_cases h : x ∈ p '' A
    · rw [indicator_of_mem h, show p '' fiber A p x = {x} by
            ext z
            exact ⟨by rintro ⟨a,ha,rfl⟩; exact ha.2, by
              rintro rfl; obtain ⟨a,ha,rfl⟩ := h; exact ⟨a,⟨ha,rfl⟩,rfl⟩⟩]
      simp
    · rw [indicator_of_notMem h, show p '' fiber A p x = ∅ by
            apply eq_empty_of_forall_notMem
            rintro _ ⟨a,ha,_⟩; exact h ⟨a,ha.1,ha.2⟩]
      simp
  obtain ⟨h1,h2⟩ := restricted hm hn isOpen_univ
    (fun _ _ => ⟨L,univ,self_mem_nhdsWithin,hp.lipschitzOnWith⟩) ha (subset_univ _) hg
  rw [e] at h1 h2
  rw [lintegral_indicator hr] at h2
  exact ⟨(aemeasurable_indicator_iff hr).1 h1,h2⟩

def Piece (m : ℕ) (R : Set (E n)) : Prop :=
  MeasurableSet R ∧ ∃ (A : Set (E m)) (p : E m → E n) (L M : ℝ≥0),
    MeasurableSet A ∧ LipschitzWith L p ∧ R = p '' A ∧
    (∀ a ∈ A, DifferentiableAt ℝ p a ∧ Injective (fderiv ℝ p a)) ∧
    (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M * dist (p x) (p y))

lemma atlas (hm : 1 ≤ m) (hn : m ≤ n) (hs : NullMeasurableSet S (H m))
    (hr : CountablyRectifiable m S) :
    ∃ s : ℕ → Set (E n), (∀ i, s i ⊆ S ∧ Piece m (s i)) ∧ Pairwise (Disjoint on s) ∧
      (⋃ i, s i) =ᵐ[H m] S := by
  classical
  obtain ⟨B,hb,hB,he⟩ := hs.exists_measurable_subset_ae_eq
  obtain ⟨C,hC,hcov,hh⟩ := RectifiableStructure.parametrizations hm hn hr 1 one_pos
  obtain ⟨t,ht⟩ := (hC.insert ∅).exists_eq_range (insert_nonempty _ _)
  have pt (i : ℕ) : Piece m (t i) := by
    have hi : t i ∈ insert ∅ C := by rw [ht]; exact mem_range_self _
    rcases mem_insert_iff.mp hi with h|h
    · rw [h]
      exact ⟨MeasurableSet.empty,∅,fun _ => 0,0,0,MeasurableSet.empty,LipschitzWith.const 0,
        (image_empty _).symm,by simp,by simp⟩
    obtain ⟨K,p,L,M,hk,hp,e,hd,hl,_⟩ := hh _ h
    rw [e]
    exact ⟨(hk.image hp.continuous).measurableSet,K,p,L,M,hk.measurableSet,hp,rfl,hd,hl⟩
  let s := fun i => B ∩ disjointed t i
  have sub (i) : s i ⊆ S := inter_subset_left.trans hb
  refine ⟨s,fun i => ⟨sub i,?_⟩,fun i j hij =>
    (disjoint_disjointed t hij).mono inter_subset_right inter_subset_right,?_⟩
  · have hi := hB.inter (MeasurableSet.disjointed (fun j => (pt j).1) i)
    obtain ⟨K,p,L,M,hk,hp,e,hd,hl⟩ := (pt i).2
    refine ⟨hi,K ∩ p ⁻¹' s i,p,L,M,hk.inter (hi.preimage hp.continuous.measurable),hp,?_,
      fun a ha => hd a ha.1,fun x hx y hy => hl x hx.1 y hy.1⟩
    rw [image_inter_preimage,e.symm,inter_eq_self_of_subset_right]
    exact inter_subset_right.trans (disjointed_le t i)
  · apply ae_eq_set.mpr
    refine ⟨measure_mono_null (sdiff_subset_iff.mpr ?_) (measure_empty),?_⟩
    · exact (iUnion_subset sub).trans subset_union_left
    unfold s
    rw [← inter_iUnion,iUnion_disjointed,← sUnion_range,← ht]
    apply measure_mono_null _ (measure_union_null (ae_eq_set.mp he).2 hcov)
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inr ⟨hx.1,fun hz => hx.2 ⟨h,sUnion_mono (subset_insert _ _) hz⟩⟩
    exact Or.inl ⟨hx.1,h⟩

lemma product {B : E m →L[ℝ] E n} {P : G n m} (e : B.range = planeSubspace P)
    (C : E n →L[ℝ] E q) :
    columnJacobian (C.comp B) = columnJacobian (C.comp (planeSubspace P).subtypeL) *
      columnJacobian B := by
  rw [← e]
  simp only [GramVolumes.column_eq]
  exact LinearMap.normDet_comp B.toLinearMap C.toLinearMap

lemma pieceArea (hm : 1 ≤ m) (hn : m ≤ n) (hq : m ≤ q) (hu : IsOpen U) (hsu : S ⊆ U)
    (hf : LocallyLipschitzOn U f) (hc : onCharts S f T D) (hr : R ⊆ S) (pr : Piece m R) :
    AEMeasurable (jac T D) ((H m).restrict R) ∧
    ∀ {g : E n → ℝ≥0∞}, AEMeasurable g ((H m).restrict R) →
      AEMeasurable (weightedMultiplicity R f g) (H m) ∧
      (∫⁻ x in R, g x * jac T D x ∂H m) = ∫⁻ y, weightedMultiplicity R f g y ∂H m := by
  obtain ⟨hR,A,p,L,M,ha,hp,rfl,hd,hb⟩ := pr
  have hi := (invLip hb).1.injOn
  have hs : MapsTo p A S := fun a h => hr ⟨a,h,rfl⟩
  have hv := hu.preimage hp.continuous
  have sub : A ⊆ p ⁻¹' U := fun _ h => hsu (hs h)
  have hl : LocallyLipschitzOn (p ⁻¹' U) (f ∘ p) := by
    intro a h
    obtain ⟨K,t,ht,hk⟩ := hf (show p a ∈ U from h)
    rw [hu.nhdsWithin_eq h] at ht
    exact ⟨K*L,p ⁻¹' t,mem_nhdsWithin_of_mem_nhds (hp.continuous.continuousAt ht),
      hk.comp hp.lipschitzOnWith (fun _ h => h)⟩
  have he : ∀ᵐ a ∂volume.restrict A, columnJacobianAtENNReal (f ∘ p) a =
      jac T D (p a) * columnJacobianAtENNReal p a := by
    apply (ae_restrict_iff' ha).mpr
    filter_upwards [hc hs hp.lipschitzOnWith hb,ae_comp hu hf hp] with a h h' ha'
    have d := (hd a ha').1
    have d' := h' (sub ha')
    obtain ⟨_,e,c⟩ := (h ha').2.2 _ _ d.hasFDerivAt.hasFDerivWithinAt
      d'.hasFDerivAt.hasFDerivWithinAt
    simp only [columnJacobianAtENNReal,columnJacobianAt,ite_eq_left d,ite_eq_left d',← c,
      product e,jac,ENNReal.ofReal_mul (columnJacobian_nonneg _)]
  have hj : AEMeasurable (jac T D ∘ p) (volume.restrict A) := by
    have jp := (A056.Area.jac_meas isOpen_univ (f := p)
      (fun _ _ => ⟨L,univ,self_mem_nhdsWithin,hp.lipschitzOnWith⟩)).mono_set (subset_univ A)
    have jq := (A056.Area.jac_meas hv hl).mono_set sub
    apply (jq.ennreal_ofReal.div jp.ennreal_ofReal).congr
    filter_upwards [he,ae_restrict_mem ha] with a e h
    change columnJacobianAtENNReal (f ∘ p) a / columnJacobianAtENNReal p a = jac T D (p a)
    rw [e]
    refine ENNReal.mul_div_cancel_right ?_ ENNReal.ofReal_ne_top
    obtain ⟨d,i⟩ := hd a h
    rw [columnJacobianAtENNReal,columnJacobianAt,ite_eq_left d,GramVolumes.column_eq]
    apply (ENNReal.ofReal_pos.mpr _).ne'
    exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) (Ne.symm fun hz =>
      LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp hz (LinearMap.ker_eq_bot.mpr i))
  refine ⟨(chartArea hm hn hp ha hi hR hj).1,?_⟩
  intro g hg
  have hg' : AEMeasurable (g ∘ p) (volume.restrict A) := by
    apply ((hg.measurable_mk.comp hp.continuous.measurable).aemeasurable).congr
    apply (ae_restrict_iff' ha).mpr
    filter_upwards [pull hb ((ae_restrict_iff' hR).mp hg.ae_eq_mk)] with a h ha'
    exact (h ha' ⟨a,ha',rfl⟩).symm
  obtain ⟨h1,h2⟩ := restricted hm hq hv hl ha sub hg'
  have ew : weightedMultiplicity (p '' A) f g = weightedMultiplicity A (f ∘ p) (g ∘ p) := by
    funext y
    have ef : fiber (p '' A) f y = p '' fiber A (f ∘ p) y := by
      ext x
      exact ⟨by rintro ⟨⟨a,h,rfl⟩,e⟩; exact ⟨a,⟨h,e⟩,rfl⟩,
        by rintro ⟨a,h,rfl⟩; exact ⟨⟨a,h.1,rfl⟩,h.2⟩⟩
    rw [Area.weighted_tsum,Area.weighted_tsum,ef,tsum_image g
      (hi.mono (show fiber A (f ∘ p) y ⊆ A from fun _ h => h.1))]
    rfl
  rw [ew]
  refine ⟨h1,?_⟩
  rw [← h2,← (chartArea hm hn hp ha hi hR (g := fun x => g x * jac T D x) (hg'.mul hj)).2]
  apply lintegral_congr_ae
  filter_upwards [he] with a e
  simp only [comp_apply,e,mul_assoc]

lemma sumPieces (s : ℕ → Set (E n)) (hd : Pairwise (Disjoint on s)) (y : E q) :
    weightedMultiplicity (⋃ i, s i) f g y = ∑' i, weightedMultiplicity (s i) f g y := by
  simp only [Area.weighted_tsum,tsum_subtype _ g]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  by_cases h : x ∈ fiber (⋃ i, s i) f y
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h.1
    rw [indicator_of_mem h,tsum_eq_single i,indicator_of_mem
      (show x ∈ fiber (s i) f y from ⟨hi,h.2⟩)]
    intro j hji
    exact indicator_of_notMem (fun hj => disjoint_left.mp (hd hji) hj.1 hi) _
  · rw [indicator_of_notMem h]
    symm
    rw [← tsum_zero (α := ℝ≥0∞) (β := ℕ)]
    exact tsum_congr fun i => indicator_of_notMem
      (fun hi => h ⟨mem_iUnion.mpr ⟨i,hi.1⟩,hi.2⟩) _

theorem area : SurfaceAreaSpec.area := by
  intro m n q hm hn hq S U f hs hr _ hu hsu hf T D hc
  obtain ⟨s,h,hd,he⟩ := atlas hm hn hs hr
  have a := fun i => pieceArea hm hn hq hu hsu hf hc (h i).1 (h i).2
  have r := Measure.restrict_congr_set he
  refine ⟨r ▸ aemeasurable_iUnion_iff.mpr (fun i => (a i).1),?_⟩
  intro g hg
  have b := fun i => (a i).2 (hg.mono_set (h i).1)
  have hz := nullImage (m := m) hf (sdiff_subset.trans hsu) (ae_eq_set.mp he).2
  have ew : (fun y => ∑' i, weightedMultiplicity (s i) f g y) =ᵐ[H m]
      weightedMultiplicity S f g := by
    filter_upwards [show ∀ᵐ y ∂H m, y ∉ f '' (S \ ⋃ i, s i) from
      ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using hz)] with y hy
    rw [← sumPieces s hd,Area.weighted_tsum,Area.weighted_tsum]
    have ef : fiber (⋃ i, s i) f y = fiber S f y := by
      ext x
      exact ⟨fun hx => ⟨iUnion_subset (fun i => (h i).1) hx.1,hx.2⟩,
        fun hx => ⟨Classical.byContradiction fun hn => hy ⟨x,⟨hx.1,hn⟩,hx.2⟩,hx.2⟩⟩
    rw [ef]
  have ai := fun i => (b i).1
  refine ⟨(AEMeasurable.ennreal_tsum ai).congr ew,?_⟩
  rw [← r,lintegral_iUnion (fun i => (h i).2.1) hd,← lintegral_congr_ae ew,lintegral_tsum ai]
  exact tsum_congr fun i => (b i).2

lemma imageFinite {L M : ℝ≥0} (hf : LipschitzOnWith L f R)
    (hb : ∀ x ∈ R, ∀ y ∈ R, dist x y ≤ M * dist (f x) (f y))
    (hs : R ⊆ S) [IsLocallyFiniteMeasure ((H m).restrict S)] :
    IsLocallyFiniteMeasure ((H m).restrict (f '' R)) := by
  constructor
  intro y
  refine ⟨ball y 1,ball_mem_nhds _ one_pos,?_⟩
  rw [Measure.restrict_apply measurableSet_ball]
  let B := f ⁻¹' ball y 1
  have bd : Bornology.IsBounded (B ∩ R) := by
    obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp (isBounded_ball (x := y) (r := 1))
    exact Metric.isBounded_iff.mpr ⟨M*C,fun _ hx _ hz => (hb _ hx.2 _ hz.2).trans
      (mul_le_mul_of_nonneg_left (hC hx.1 hz.1) M.coe_nonneg)⟩
  have fin : (H m).restrict S (closure (B ∩ R)) < ∞ := bd.closure.measure_lt_top
  rw [Measure.restrict_apply isClosed_closure.measurableSet] at fin
  have fin' : H m (B ∩ R) < ∞ :=
    (measure_mono (subset_inter subset_closure (inter_subset_right.trans hs))).trans_lt fin
  have he : ball y 1 ∩ f '' R ⊆ f '' (B ∩ R) := by
    rintro _ ⟨hy,x,hx,rfl⟩
    exact ⟨x,⟨hy,hx⟩,rfl⟩
  apply (measure_mono he).trans_lt
  apply (H_image_le_lipschitz (hf.mono inter_subset_right) (Nat.cast_nonneg m)).trans_lt
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg m)
    ENNReal.coe_ne_top) fin'

lemma imageRect {L : ℝ≥0} (hf : LipschitzOnWith L f R) (hs : R ⊆ S)
    (hr : CountablyRectifiable m S) : CountablyRectifiable m (f '' R) := by
  obtain ⟨A,p,hp,hz⟩ := hr
  refine ⟨fun i => A i ∩ p i ⁻¹' R,fun i => f ∘ p i,fun i => ?_,?_⟩
  · obtain ⟨K,hK⟩ := hp i
    exact ⟨L*K,hf.comp (hK.mono inter_subset_left) (fun _ h => h.2)⟩
  have h0 : H m (R \ ⋃ i, p i '' A i) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left hs) hz
  apply measure_mono_null _ (nullImage (fun _ _ => ⟨L,R,self_mem_nhdsWithin,hf⟩) sdiff_subset h0)
  rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
  refine ⟨x,⟨hx,?_⟩,rfl⟩
  intro h
  obtain ⟨i,a,ha,rfl⟩ := mem_iUnion.mp h
  exact hy (mem_iUnion.mpr ⟨i,a,⟨ha,hx⟩,rfl⟩)

lemma imageMeas {L M : ℝ≥0} (hf : LipschitzOnWith L f R)
    (hb : ∀ x ∈ R, ∀ y ∈ R, dist x y ≤ M * dist (f x) (f y))
    (hr : NullMeasurableSet R (H m)) : NullMeasurableSet (f '' R) (H m) := by
  obtain ⟨B,hs,hB,he⟩ := hr.exists_measurable_subset_ae_eq
  have hi : InjOn f R := fun x hx y hy e =>
    dist_le_zero.mp (by simpa [e] using hb x hx y hy)
  have h0 := nullImage (m := m) (fun _ _ => ⟨L,R,self_mem_nhdsWithin,hf⟩)
    sdiff_subset (ae_eq_set.mp he).2
  rw [← union_sdiff_cancel hs,image_union]
  exact (hB.image_of_continuousOn_injOn (hf.continuousOn.mono hs)
    (hi.mono hs)).nullMeasurableSet.union_null h0

theorem imageTangent : SurfaceAreaSpec.imageTangent := by
  intro m n q hm hn hq S R f hr hfin T D hc hs hR L M hf hb
  have hI := imageMeas hf hb hR
  have hF := imageFinite hf hb hs (m := m)
  have hl : LocallyLipschitzOn univ (id : E q → E q) :=
    fun _ _ => ⟨1,univ,self_mem_nhdsWithin,LipschitzWith.id.lipschitzOnWith⟩
  obtain ⟨Q,_,_,_,ht,hc'⟩ := chartDifferential hm hq hI (imageRect hf hs hr) hF
    isOpen_univ (subset_univ _) hl
  have ht' : ∀ᵐ y ∂H m, y ∈ f '' R → HasApproxTangent (f '' R) y (Q y) :=
    (ae_restrict_iff'₀ hI).mp (ht.mono fun _ h => h.1)
  have hr' : CountablyRectifiable m R := by
    obtain ⟨A,p,hp,hz⟩ := hr
    exact ⟨A,p,hp,measure_mono_null (sdiff_subset_sdiff_left hs) hz⟩
  obtain ⟨s,h,_,he⟩ := atlas hm hn hR hr'
  rw [← Measure.restrict_congr_set he,ae_restrict_iUnion_iff]
  intro i
  obtain ⟨hi,hm',A,p,K,N,ha,hp,ei,hd,hn'⟩ := h i
  rw [ei] at hi hm' ⊢
  have hpR : MapsTo p A R := fun a h => hi ⟨a,h,rfl⟩
  have hmap : MapsTo (f ∘ p) A (f '' R) := fun a h => ⟨p a,hpR h,rfl⟩
  have low : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ (↑(N*M) : ℝ) * dist ((f ∘ p) x) ((f ∘ p) y) := by
    intro x hx y hy
    rw [NNReal.coe_mul,mul_assoc]
    exact (hn' x hx y hy).trans (mul_le_mul_of_nonneg_left
      (hb _ (hpR hx) _ (hpR hy)) N.coe_nonneg)
  have key : ∀ᵐ a ∂volume, a ∈ A → HasApproxTangent (f '' R) (f (p a)) (Q (f (p a))) ∧
      planeSubspace (Q (f (p a))) = (planeSubspace (T (p a))).map (D (p a)).toLinearMap := by
    filter_upwards [hc (fun _ h => hs (hpR h)) hp.lipschitzOnWith hn',
      hc' hmap (hf.comp hp.lipschitzOnWith hpR) low,pull low ht'] with a h1 h2 h3 hA
    have d := (h1 hA).2.1.hasFDerivWithinAt
    obtain ⟨_,e,c⟩ := (h1 hA).2.2 _ _ (hd a hA).1.hasFDerivAt.hasFDerivWithinAt d
    have e' := ((h2 hA).2.2 _ _ d d).2.1
    refine ⟨h3 hA (hmap hA),?_⟩
    change _ = planeSubspace (Q (f (p a))) at e'
    rw [← e',← e,← c]
    exact LinearMap.range_comp _ _
  apply (ae_restrict_iff' hm').mpr
  filter_upwards [push hp key] with x hx hmem
  obtain ⟨a,ha,rfl⟩ := hmem
  exact ⟨Q _,hx a rfl ha⟩

end A056.SurfaceArea
