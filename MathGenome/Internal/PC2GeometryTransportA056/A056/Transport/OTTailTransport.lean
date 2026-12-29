import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTailTransport
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPowerOptimum
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCellMatching
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTContinuityCells

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace A056.OT

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
  [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}

private lemma tailZero (μ : Pp X p hp) (o : X) :
    Tendsto (fun R : ℝ => ∫ x in {x | R < dist o x}, dist o x ^ p ∂(μ.law : Measure X))
      atTop (𝓝 0) := by
  let s := fun R : ℝ => {x | R < dist o x}
  have hs : (⋂ R, s R) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun x hx => lt_irrefl (dist o x) (mem_iInter.mp hx (dist o x))
  have h := tendsto_measure_iInter_atTop (μ := (μ.law : Measure X)) (s := s)
    (fun R => (measurableSet_lt measurable_const (measurable_const.dist measurable_id)).nullMeasurableSet)
    (fun _ _ h _ hx => lt_of_le_of_lt h hx) ⟨0, measure_ne_top _ _⟩
  rw [hs, measure_empty] at h
  exact ((momentAtIff hp μ.law o).mp μ.2).tendsto_setIntegral_nhds_zero h

private lemma projected (μ : Pp X p hp) (o : X) {R η : ℝ} (hR : 0 < R)
    (ht : (∫ x in {x | R < dist o x}, dist o x ^ p ∂(μ.law : Measure X)) ≤ η)
    (ρ : Measure (X × X)) [IsFiniteMeasure ρ] (hm : ρ.real univ * R ^ p ≤ η)
    (f : X × X → X) (hf : Measurable f) (hle : ρ.map f ≤ (μ.law : Measure X)) :
    Integrable (fun z => dist o (f z) ^ p) ρ ∧
    (∫ z, dist o (f z) ^ p ∂ρ) ≤ η + η := by
  let g := fun x => dist o x ^ p
  let S := {x | R < dist o x}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (measurable_const.dist measurable_id)
  have hi : Integrable g (μ.law : Measure X) := (momentAtIff hp μ.law o).mp μ.2
  have hj := hi.mono_measure hle
  refine ⟨hj.comp_measurable hf, ?_⟩
  change (∫ z, g (f z) ∂ρ) ≤ _
  rw [← MeasureTheory.integral_map hf.aemeasurable hj.aestronglyMeasurable]
  have hc := integrable_const (μ := ρ.map f) (R ^ p)
  have hb : 0 ≤ R ^ p := Real.rpow_nonneg hR.le _
  calc
    _ ≤ ∫ x, R ^ p + S.indicator g x ∂(ρ.map f) := by
      apply integral_mono hj (hc.add (hj.indicator hs))
      intro x
      change g x ≤ R ^ p + S.indicator g x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact le_add_of_nonneg_left hb
      · rw [indicator_of_notMem hx, add_zero]
        exact Real.rpow_le_rpow dist_nonneg (le_of_not_gt hx) (zero_le_one.trans hp)
    _ ≤ _ := by
      rw [MeasureTheory.integral_add hc (hj.indicator hs)]
      apply add_le_add
      · simpa [integral_const, Measure.real, Measure.map_apply hf] using hm
      · refine (integral_mono_measure hle ?_ (hi.indicator hs)).trans ?_
        · exact Eventually.of_forall fun x => indicator_nonneg
            (fun _ _ => Real.rpow_nonneg dist_nonneg _) x
        · rw [integral_indicator hs]
          exact ht

private lemma costBound (ν μ : Pp X p hp) (o : X) {R η δ : ℝ} (hR : 0 < R) (hd : 0 < δ)
    (ht : (∫ x in {x | R < dist o x}, dist o x ^ p ∂(ν.law : Measure X)) ≤ η)
    (hu : (∫ x in {x | R < dist o x}, dist o x ^ p ∂(μ.law : Measure X)) ≤ η)
    {n : ℕ} (A : Fin n → Set X) (ha : ∀ i, MeasurableSet (A i))
    (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hdiam : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ δ)
    (hm : (1 - ∑ i, min ((ν.law : Measure X) (A i))
      ((μ.law : Measure X) (A i))).toReal * R ^ p ≤ η) :
    Wp ν μ ^ p ≤ δ ^ p + 2 ^ (p+1) * η := by
  obtain ⟨π,C,ρ,hπ,he,hC,hr,hf,hg,_⟩ := cellMatching ν.law μ.law A ha hdis
  have hcost : Wp ν μ ^ p ≤ ∫ z, dist z.1 z.2 ^ p ∂(π : Measure (X × X)) := by
    apply EReal.coe_le_coe_iff.mp
    rw [wp_rpow, ← planCost_power (μ := ν) (ν := μ) hπ]
    exact iInf₂_le π hπ
  have hi := couplingMoment hp ν.2 μ.2 hπ
  rw [he, integrable_add_measure] at hi
  rw [he, integral_add_measure hi.1 hi.2, add_comm] at hcost
  have hρ : ρ ≤ (π : Measure (X × X)) := by rw [he]; intro s; rw [Measure.add_apply]; exact le_self_add
  have hS : Measure.sum C ≤ (π : Measure (X × X)) := by rw [he]; intro s; rw [Measure.add_apply]; exact le_add_self
  letI := isFiniteMeasure_of_le _ hρ
  letI := isFiniteMeasure_of_le _ hS
  apply hcost.trans
  apply add_le_add
  · have hae : ∀ᵐ z ∂Measure.sum C, dist z.1 z.2 ≤ δ := by
      rw [ae_iff, Measure.sum_apply_of_countable]
      apply ENNReal.tsum_eq_zero.mpr
      intro i
      apply measure_mono_null _ (hC i).2.2.1
      exact fun z hz hz' => hz (hdiam i _ hz'.1 _ hz'.2)
    refine (MeasureTheory.integral_mono_ae hi.2 (integrable_const (δ ^ p))
      (hae.mono fun z hz => Real.rpow_le_rpow dist_nonneg hz (zero_le_one.trans hp))).trans ?_
    simpa using integral_mono_measure hS (f := fun _ => δ ^ p)
      (Eventually.of_forall fun _ => Real.rpow_nonneg hd.le _) (integrable_const _)
  · have hm' : ρ.real univ * R ^ p ≤ η := by rw [Measure.real, hr]; exact hm
    obtain ⟨i₁,b₁⟩ := projected ν o hR ht ρ hm' Prod.fst measurable_fst hf
    obtain ⟨i₂,b₂⟩ := projected μ o hR hu ρ hm' Prod.snd measurable_snd hg
    refine (integral_mono hi.1 ((i₁.add i₂).const_mul ((2 : ℝ) ^ (p-1))) ?_).trans ?_
    · intro z
      exact (Real.rpow_le_rpow dist_nonneg (dist_triangle_left z.1 z.2 o)
        (zero_le_one.trans hp)).trans (momentPowerBound hp dist_nonneg dist_nonneg)
    · simp only [Pi.add_apply]
      rw [integral_const_mul, MeasureTheory.integral_add i₁ i₂]
      refine (mul_le_mul_of_nonneg_left (add_le_add b₁ b₂) (by positivity : 0 ≤ (2 : ℝ) ^ (p-1))).trans ?_
      rw [show p + 1 = (p - 1) + 2 by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2),
        Real.rpow_two]
      exact le_of_eq (by ring)

private lemma eventualCost (o : X) (ν : ℕ → Pp X p hp) (μ : Pp X p hp)
    (hn : Tendsto (fun j => (ν j).law) atTop (𝓝 μ.law))
    (ht : ∀ η : ℝ, 0 < η → ∀ᶠ R : ℝ in atTop, ∀ j,
      (∫ x in {x | R < dist o x}, dist o x ^ p ∂((ν j).law : Measure X)) ≤ η)
    {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) :
    ∀ᶠ j in atTop, Wp (ν j) μ ^ p ≤ δ ^ p + 2 ^ (p+1) * η := by
  obtain ⟨R,hR,hν,hμ⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((ht η he).and ((tailZero μ o).eventually (gt_mem_nhds he)))).exists
  have hR' := zero_lt_one.trans_le hR
  have hpow := Real.rpow_pos_of_pos hR' p
  let v := (μ.law : Measure X)
  obtain ⟨K,_,hc,hK⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top v univ) (ENNReal.ofReal_pos.mpr (div_pos he hpow)).ne'
  rw [sdiff_eq, univ_inter] at hK
  obtain ⟨n,A,hcov,hdis,hA⟩ := A056.Transport.continuityCells μ.law hc hd
  have ha := fun i => (hA i).1
  let m := fun (i : Fin n) j => min (((ν j).law : Measure X) (A i)) (v (A i))
  have hsum : Tendsto (fun j => ∑ i, m i j) atTop (𝓝 (∑ i, v (A i))) := by
    apply tendsto_finsetSum
    intro i _
    have hi : Tendsto (fun j => ((ν j).law : Measure X) (A i)) atTop (𝓝 (v (A i))) := by
      simpa only [v, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
        ENNReal.tendsto_coe.mpr ((hA i).2.2.2 _ hn)
    simpa only [m, min_self] using hi.min (tendsto_const_nhds (x := v (A i)))
  have hl := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hsum
    (Or.inl ENNReal.one_ne_top)
  have hsmall : 1 - ∑ i, v (A i) < ENNReal.ofReal (η / R ^ p) := by
    have hc' := measure_mono (μ := v) (compl_subset_compl.mpr hcov)
    rw [measure_compl (MeasurableSet.iUnion ha) (measure_ne_top _ _), measure_univ,
      measure_iUnion hdis ha, tsum_fintype] at hc'
    exact hc'.trans_lt hK
  filter_upwards [hl.eventually (gt_mem_nhds hsmall)] with j hj
  exact costBound (ν j) μ o hR' hd (hν j) hμ.le A ha hdis (fun i => (hA i).2.1)
    ((lt_div_iff₀ hpow).mp (ENNReal.toReal_lt_of_lt_ofReal hj)).le

theorem tailTransport : Spec.tailTransport := by
  intro X _ _ _ _ _ _ p hp o ν μ hn ht
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun j => ha.trans_le (wp_nonneg (ν j) μ)
  intro b hb
  have hp' := zero_lt_one.trans_le hp
  have hd := half_pos hb
  have hgap := Real.rpow_lt_rpow hd.le (half_lt_self hb) hp'
  let c := (2 : ℝ) ^ (p + 1)
  have hc : 0 < c := by unfold c; positivity
  have he := half_pos (div_pos (sub_pos.mpr hgap) hc)
  filter_upwards [eventualCost o ν μ hn ht hd he] with j hj
  apply (Real.rpow_lt_rpow_iff (wp_nonneg (ν j) μ) hb.le hp').mp
  apply hj.trans_lt
  rw [← lt_sub_iff_add_lt', mul_comm c]
  exact (lt_div_iff₀ hc).mp (half_lt_self (div_pos (sub_pos.mpr hgap) hc))

end A056.OT
