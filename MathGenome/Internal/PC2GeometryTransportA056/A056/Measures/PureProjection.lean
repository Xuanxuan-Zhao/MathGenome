import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.InfiniteConeProjection
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HaarGeometry
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_CONICAL_ESTIMATE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_CONE_TRICHOTOMY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_SLICING_BOUND
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal InnerProductSpace
namespace A056
open ConeEvents
variable {n m : ℕ} {A : Set (E n)}

open private mass_lsc plane_iff from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ConeEvents

private lemma pure_sub {B : Set (E n)} (hp : PurelyUnrectifiable m A) (hs : B ⊆ A) :
    PurelyUnrectifiable m B :=
  fun T ht => measure_mono_null (t := A ∩ T) (fun _ h => ⟨hs h.1,h.2⟩) (hp T ht)

private lemma image_null (P : E n →L[ℝ] E n) (h : H m A = 0) :
    H m (P '' A) = 0 := by
  apply nonpos_iff_eq_zero.mp
  exact (H_image_le_lipschitz (P.lipschitzWith.lipschitzOnWith (s := A))
    (Nat.cast_nonneg m)).trans (by rw [h, mul_zero])

private lemma zero_cone (hm : 0 < m) (hmn : m < n) (ha : IsCompact A)
    (hf : H m A < ∞) (hp : PurelyUnrectifiable m A) {δ : ℝ} (hd : 0 < δ)
    (V : G n (n-m)) :
    H m {x ∈ A | coneUpper m ((H m).restrict A) δ x (X x V) = 0} = 0 := by
  let μ := (H m).restrict A
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hf⟩
  obtain ⟨b,hb,hbound⟩ := conicalEstimate_null m
  let ε := b/2
  have he : 0 < ε := half_pos hb
  let F := fun (s : ℝ) (x : E n) => ⨆ r ∈ Set.Ioo (0 : ℝ) δ,
    μ (ball x r ∩ X x V s) / ENNReal.ofReal (r*s) ^ m
  let B := fun s => A ∩ {x | F s x ≤ ENNReal.ofReal ε}
  have hn (s : ℝ) (hs : 0 < s) (hs' : s < 1) : H m (B s) = 0 := by
    have hl : LowerSemicontinuous (F s) := by
      apply lowerSemicontinuous_biSup
      intro r hr
      have hv : Continuous (fun p : E n × E n => p.2 - p.1) := continuous_snd.sub continuous_fst
      have ho : IsOpen {p : E n × E n | p.2 ∈ ball p.1 r ∩ X p.1 V s} :=
        (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).inter
          ((isOpen_ne_fun continuous_snd continuous_fst).inter
            (isOpen_lt ((perpProj V).continuous.comp hv).norm (continuous_const.mul hv.norm)))
      exact mass_lsc μ _ ho _ (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (mul_pos hr.1 hs)).ne')
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    have hc : IsClosed (B s) := ha.isClosed.inter (hl.isClosed_preimage _)
    have sub : B s ⊆ A := Set.inter_subset_left
    refine hbound V (s := s) hm hmn ?_ (pure_sub hp sub) ((measure_mono sub).trans_lt hf)
      hs hs' hd he.le ?_ (half_lt_self hb)
    · apply H_borel_le_caratheodory (Nat.cast_nonneg m)
      rw [← BorelSpace.measurable_eq]
      exact hc.measurableSet
    intro x hx r hr hrd
    have h := (le_iSup₂ (f := fun r (_ : r ∈ Set.Ioo (0 : ℝ) δ) =>
      μ (ball x r ∩ X x V s) / ENNReal.ofReal (r*s) ^ m) r ⟨hr,hrd⟩).trans hx.2
    rw [ENNReal.ofReal_mul he.le, ENNReal.ofReal_pow (mul_pos hr hs).le]
    refine le_trans ?_ ((ENNReal.div_le_iff (pow_ne_zero _
      (ENNReal.ofReal_pos.mpr (mul_pos hr hs)).ne')
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp h)
    rw [show μ = (H m).restrict A from rfl, Measure.restrict_apply' ha.measurableSet]
    exact measure_mono fun y hy => ⟨⟨hy.1.2,hy.2⟩,hy.1.1.1⟩
  let s := fun j : ℕ => 1 / ((j : ℝ)+1)
  refine measure_mono_null (t := ⋃ j : ℕ, ⋃ (_ : s j < 1), B (s j)) ?_
    (measure_iUnion_null fun j => measure_iUnion_null fun hj => hn _ (by unfold s; positivity) hj)
  rintro x ⟨hx,hz⟩
  have ht : Tendsto (fun s => F s x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le bot_le hz.le
  have ht' : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      (Eventually.of_forall fun j => show 0 < s j by unfold s; positivity)⟩
  obtain ⟨j,hj,hj'⟩ := (((tendsto_nhdsWithin_iff.mp ht').1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
    ((ht.comp ht').eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he)))).exists
  exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj,hx,hj'.le⟩⟩


private lemma finite_fibers (hm : 0 < m) (hf : H m A < ∞) (p : E n →L[ℝ] E m) :
    lebesgueVolume m {y | (fiber A p y).Infinite} = 0 := by
  have hi := slicing_bound hm 0 (p.lipschitzWith.lipschitzOnWith (s := A))
  have hlt := hi.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.div_lt_top (ENNReal.mul_ne_top (ω_lt_top _).ne
      (ω_lt_top _).ne) (ω_pos _).ne') (ENNReal.pow_lt_top (by simp))) hf)
  unfold upperIntegral at hlt
  obtain ⟨g,hg⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hmg,hg⟩ := iInf_lt_iff.mp hg
  obtain ⟨hdom,hg⟩ := iInf_lt_iff.mp hg
  refine measure_mono_null ?_ (ae_iff.mp (ae_lt_top hmg hg.ne))
  intro y hy
  change ¬ g y < ∞
  have h := hdom y
  rw [Nat.cast_zero, H_zero] at h
  exact (le_trans (Measure.count_apply_infinite hy).ge h).not_gt

private def cutoff (j : ℕ) : ℝ := 1 / ((j : ℝ)+1)

private lemma second_null (hm : 0 < m) (hf : H m A < ∞) (Q : G n m)
    (V : G n (n-m)) (hq : Q.val = perpProj V) :
    H m (Q.val '' {x : E n | ∀ j, secondPoint A (cutoff j) x V}) = 0 := by
  let U := planeSubspace Q
  obtain ⟨b⟩ := plane_frame Q
  let e : U ≃ₗᵢ[ℝ] E m := b.repr
  let p : E n →L[ℝ] E m := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    U.orthogonalProjectionOnto
  let f := (U.subtypeₗᵢ.comp e.symm.toLinearIsometry).toAffineIsometry
  have he (x : E n) : f (p x) = Q.val x := by
    rw [plane_projection, Submodule.starProjection_apply]
    exact congrArg (fun z : U => z.val) (e.symm_apply_apply (U.orthogonalProjectionOnto x))
  refine measure_mono_null (t := f '' {y | (fiber A p y).Infinite}) ?_
    (by rw [H_affineIsometry_image]; exact finite_fibers hm hf p)
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨p x, ?_, he x⟩
  intro hfin
  have ho := (hfin.sdiff (t := {x})).isClosed.isOpen_compl
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x (fun h => h.2 rfl)
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hr
  obtain ⟨z,hz,hne,hball,hv⟩ := hx j
  apply hs (ball_subset_ball hj.le hball)
  refine ⟨⟨hz, f.isometry.injective ?_⟩, hne⟩
  rw [he, he, hq, ← sub_eq_zero, ← map_sub]
  change z - x - V.val (z - x) = 0
  rw [(plane_iff V _).mp hv, sub_self]


private lemma compact_projection (hm : 0 < m) (hmn : m < n) (ha : IsCompact A)
    (hf : H m A < ∞) (hp : PurelyUnrectifiable m A) (Q₀ : G n m) :
    ∀ᵐ Q ∂planeLaw Q₀, H m (Q.val '' A) = 0 := by
  obtain ⟨c,hc,he⟩ := plane_complement n m
  let μ := (H m).restrict A
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hf⟩
  let u := fun (j : ℕ) (x : E n) (V : G n (n-m)) => coneUpper m μ (cutoff j) x (X x V)
  let P := fun j x V => u j x V = 0 ∨ u j x V = ∞ ∨ secondPoint A (cutoff j) x V
  have hd (j : ℕ) : 0 < cutoff j := by unfold cutoff; positivity
  have hall : ∀ᵐ V ∂planeLaw (c Q₀), ∀ j, ∀ᵐ x ∂μ, P j x V := by
    refine ae_all_iff.mpr fun j => (Measure.ae_ae_comm (p := P j)
      (ConeEvents.full hm hmn ha hf (hd j)).2.2).mp ?_
    exact Eventually.of_forall fun x => coneTrichotomy hm hmn ha hf x (hd j) (c Q₀)
  rw [← (complement_law Q₀ c he).2] at hall
  filter_upwards [ae_of_ae_map hc.measurable.aemeasurable hall] with Q hQ
  let V := c Q
  have hq : Q.val = perpProj V := by
    change Q.val = 1 - (c Q).val
    rw [he, perpProj, sub_sub_cancel]
  let D := fun j => {x ∈ A | ¬ secondPoint A (cutoff j) x V}
  have bad (j : ℕ) : H m (Q.val '' D j) = 0 := by
    have hn : H m ({x | ¬ P j x V} ∩ A) = 0 := by
      rw [← Measure.restrict_apply' ha.measurableSet]
      exact ae_iff.mp (hQ j)
    rw [hq]
    refine measure_mono_null ?_ (measure_union_null (image_null (perpProj V) hn)
      (measure_union_null (image_null (perpProj V) (zero_cone hm hmn ha hf hp (hd j) V))
        (infiniteConeProjection hm hmn ha hf (hd j) V)))
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    by_cases h : P j x V
    · rcases h with h|h|h
      · exact Or.inr (Or.inl ⟨x,⟨hx,h⟩,rfl⟩)
      · exact Or.inr (Or.inr ⟨x,h,rfl⟩)
      · exact (hx' h).elim
    · exact Or.inl ⟨x,⟨h,hx⟩,rfl⟩
  refine measure_mono_null ?_ (measure_union_null (measure_iUnion_null bad)
    (second_null hm hf Q V hq))
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : ∀ j, secondPoint A (cutoff j) x V
  · exact Or.inr ⟨x,h,rfl⟩
  · obtain ⟨j,hj⟩ := not_forall.mp h
    exact Or.inl (Set.mem_iUnion.mpr ⟨j,x,⟨hx,hj⟩,rfl⟩)


theorem pureProjection {n m : ℕ} (hm : 0 < m) (hmn : m < n) {A : Set (E n)}
    (ha : MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] A)
    (hf : H m A < ∞) (hp : PurelyUnrectifiable m A) (Q₀ : G n m) :
    ∀ᵐ Q ∂planeLaw Q₀, H m (Q.val '' A) = 0 := by
  have : IsFiniteMeasure ((H m).restrict A) := ⟨by simpa using hf⟩
  obtain ⟨B,hs,hB,hz,hr⟩ := RadonRestriction.representative ha inferInstance
  have hpb : PurelyUnrectifiable m B := by
    intro T ht
    refine measure_mono_null ?_ (measure_union_null hz (hp T ht))
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inr ⟨h,hx.2⟩
    · exact Or.inl ⟨hx.1,h⟩
  let μ := (H m).restrict B
  have hb : H m B < ∞ := by
    rw [← Measure.restrict_apply_univ, hr, Measure.restrict_apply_univ]
    exact hf
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hb⟩
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  choose K hsub hc hk using fun j => hB.exists_isCompact_sdiff_lt
    (measure_lt_top μ B).ne (hu j).1.ne'
  have hn : H m (B \ ⋃ j, K j) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto ht
    refine Eventually.of_forall fun j => le_trans ?_ (hk j).le
    rw [show μ = (H m).restrict B from rfl, Measure.restrict_apply' hB]
    exact measure_mono fun x hx => ⟨⟨hx.1,fun h => hx.2 (Set.mem_iUnion.mpr ⟨j,h⟩)⟩,hx.1⟩
  have hall : ∀ᵐ Q ∂planeLaw Q₀, ∀ j, H m (Q.val '' K j) = 0 :=
    ae_all_iff.mpr fun j => compact_projection hm hmn (hc j)
      ((measure_mono (hsub j)).trans_lt hb) (pure_sub hpb (hsub j)) Q₀
  filter_upwards [hall] with Q hQ
  refine measure_mono_null ?_ (measure_union_null (image_null Q.val hn)
    (measure_iUnion_null hQ))
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : x ∈ ⋃ j, K j
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    exact Or.inr (Set.mem_iUnion.mpr ⟨j,x,hj,rfl⟩)
  · exact Or.inl ⟨x,⟨hs hx,h⟩,rfl⟩

end A056
