import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.LocalizedGoodCenters
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_RADIAL
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RelativeMaximal

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace A056.Varifold

variable {N m : ℕ} {U : Set (E N)} (V : Varifold U m)

private lemma negativeRep {ν : Measure U} (h : V.HasFirstVariationNorm ν) :
    ∃ lam : LocalVectorMeasure U (E N), V.HasNegativeFirstVariation lam ∧ lam.variation = ν := by
  obtain ⟨p,hp,rfl⟩ := h
  let q : LocalVectorMeasure U (E N) := ⟨fun W => -p.val W, by
    constructor
    · intro W
      rw [VectorMeasure.variation_neg]
      exact p.property.1 W
    · intro W Z hW
      rw [VectorMeasure.restrict_neg, p.property.2 W Z hW]⟩
  refine ⟨q, ?_, ?_⟩
  · intro X W hX
    simp only [q, VectorMeasure.integral_neg_vectorMeasure, neg_neg]
    exact hp X W hX
  · ext s hs
    rw [LocalVectorMeasure.variation_iSup q s hs, LocalVectorMeasure.variation_iSup p s hs]
    simp only [q, VectorMeasure.variation_neg]

private lemma localFiniteWeight {W : Set (E N)} (hc : IsCompact (closure W))
    (hu : closure W ⊆ U) : IsFiniteMeasure (V.ambientWeight.restrict W) := by
  have : CompactSpace (G N m) := compactPlanes N m
  have : IsLocallyFiniteMeasure V.val := V.property.2.2.2.1
  have hk : IsCompact ((Subtype.val : U → E N) ⁻¹' closure W) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hc
    · rw [Subtype.range_val]; exact hu
  constructor
  rw [Measure.restrict_apply_univ]
  apply lt_of_le_of_lt (measure_mono (μ := V.ambientWeight) (subset_closure (s := W)))
  rw [ambientWeight, weight, Measure.map_apply measurable_subtype_coe isClosed_closure.measurableSet,
    Measure.map_apply measurable_fst (measurable_subtype_coe isClosed_closure.measurableSet)]
  exact lt_of_le_of_lt (measure_mono fun z hz => show z ∈
    (Subtype.val ⁻¹' closure W : Set U) ×ˢ (univ : Set (G N m)) from ⟨hz,trivial⟩)
      (hk.prod isCompact_univ).measure_lt_top

private lemma massBound {x : E N} {R A b s : ℝ} (hr : V.admissibleRadius x R)
    (ha : 0 < A) (hd : ENNReal.ofReal b ≤ V.lowerTheta x) (hs : s ∈ Ioo 0 R)
    (hm : MonotoneOn (fun t => Real.exp (A*t) * (V.massRatio x t).toReal) (Ioo 0 R)) :
    ENNReal.ofReal b * ENNReal.ofReal (Real.exp (-(A*s))) *
      ω m * ENNReal.ofReal s ^ m ≤ V.ballMass x s := by
  have hf (t : ℝ) (ht : t ∈ Ioo 0 R) : V.massRatio x t ≠ ∞ :=
    ENNReal.div_ne_top (V.ballMass_finite x
      ⟨hr.1,hr.2.1,ht.1,(closedBall_subset_closedBall ht.2.le).trans hr.2.2.2⟩)
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht.1).ne')
  have hw : ω m ≠ ∞ := measure_ball_lt_top.ne
  have hp : ω m ≠ 0 := (measure_ball_pos (euclideanVolume m) (0 : E m) one_pos).ne'
  have h : ENNReal.ofReal b ≤
      (ENNReal.ofReal (Real.exp (A*s)) * V.massRatio x s) / ω m := by
    apply hd.trans
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.1)]
      with t ht hts
    have ht' : t ∈ Ioo 0 R := ⟨ht,lt_trans hts hs.2⟩
    have hi : (V.massRatio x t).toReal ≤ Real.exp (A*s) * (V.massRatio x s).toReal :=
      (le_mul_of_one_le_left ENNReal.toReal_nonneg
        (Real.one_le_exp (mul_nonneg ha.le ht'.1.le))).trans (hm ht' hs (le_of_lt hts))
    have he := ENNReal.ofReal_le_ofReal hi
    rw [ENNReal.ofReal_toReal (hf t ht'), ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_toReal (hf s hs)] at he
    refine le_trans (b := V.massRatio x t / ω m) ?_ (ENNReal.div_le_div_right he _)
    change V.ballMass x t / (ω m * ENNReal.ofReal t ^ m) ≤
      (V.ballMass x t / ENNReal.ofReal t ^ m) / ω m
    simp only [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl hp) (.inl hw), mul_assoc]
    exact le_rfl
  rw [ENNReal.le_div_iff_mul_le (.inl hp) (.inl hw)] at h
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), mul_right_comm (ENNReal.ofReal b),
    ← ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hs.1).ne'))
      (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
  refine (mul_le_mul_left h _).trans ?_
  rw [mul_right_comm, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top, one_mul]
  exact le_rfl

theorem localizedGoodCenters : LocalizedGoodCentersSpec.localizedGoodCenters := by
  intro N
  obtain ⟨C,hC⟩ := relativeMaximal_weak N
  refine ⟨C, ?_⟩
  intro m U V hm ν hν O W ho _ how hw hc hu R A b hr hr1 hball ha _
  obtain ⟨lam,hl,rfl⟩ := negativeRep V hν
  let μ := V.ambientWeight.restrict W
  let σ := (lam.variation.map Subtype.val).restrict W
  have : IsFiniteMeasure μ := localFiniteWeight V hc hu
  have : LocallyCompactSpace U := V.property.1.locallyCompactSpace
  have : IsLocallyFiniteMeasure lam.variation :=
    (LocalVectorMeasure.variation_radon lam).2.1
  have hk : IsCompact ((Subtype.val : U → E N) ⁻¹' closure W) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hc
    · rw [Subtype.range_val]; exact hu
  have he : σ univ = lam.variation (Subtype.val ⁻¹' W) := by
    rw [show σ = (lam.variation.map Subtype.val).restrict W from rfl, Measure.restrict_apply_univ,
      Measure.map_apply measurable_subtype_coe hw.measurableSet]
  have : IsFiniteMeasure σ := ⟨he.trans_lt
    ((measure_mono (preimage_mono subset_closure)).trans_lt hk.measure_lt_top)⟩
  -- The measurable maximal test uses RelativeMaximal.lt_iff_rat.
  let B := {x | ENNReal.ofReal A < relativeMaximal μ σ x}
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (measurable_relativeMaximal μ σ)
  let D := O ∩ (B ∪ μ.supportᶜ)
  have hD : MeasurableSet D := ho.measurableSet.inter
    (hB.union Measure.isClosed_support.measurableSet.compl)
  refine ⟨D,hD,inter_subset_left,?_,?_⟩
  · have hsub : D ⊆ W := fun _ hx => how (subset_closure hx.1)
    have hd : μ D = V.ambientWeight D := by
      rw [show μ = V.ambientWeight.restrict W from rfl, Measure.restrict_apply hD,
        inter_eq_left.mpr hsub]
    rw [← hd, ← he]
    refine (measure_mono inter_subset_right).trans ((measure_union_le _ _).trans ?_)
    rw [Measure.measure_compl_support, add_zero]
    exact hC μ σ A ha
  intro x hx hd s hs
  have hx' : x ∈ closure O := subset_closure hx.1
  have hg : x ∉ B ∪ μ.supportᶜ := fun h => hx.2 ⟨hx.1,h⟩
  have hsup : x ∈ μ.support := by
    by_contra hn
    exact hg (.inr hn)
  have had : V.admissibleRadius x R := by
    refine ⟨hm, hu (subset_closure (how hx')),hr,?_⟩
    rw [← closure_ball x hr.ne']
    exact (closure_mono (hball x hx')).trans hu
  apply massBound V had ha hd hs
  apply radial_exponential V x R had lam hl A
  intro t ht
  have htW : ball x t ⊆ W := (ball_subset_ball ht.2.le).trans (hball x hx')
  have hi : σ (ball x t) ≤ ENNReal.ofReal A * μ (ball x t) := by
    by_contra! hn
    exact hg (.inl ((RelativeMaximal.lt_iff μ σ x _).mpr
      ⟨t, ⟨ht.1,ht.2.le.trans hr1,
        (Measure.mem_support_iff_forall x).mp hsup _ (ball_mem_nhds x ht.1)⟩,hn⟩))
  have hj := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ (ball x t))) hi
  simp only [σ, μ, Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.mpr htW,
    Measure.map_apply measurable_subtype_coe isOpen_ball.measurableSet,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] at hj
  simpa only [ballMass, preimage, mem_ball, dist_eq_norm] using hj

end A056.Varifold
