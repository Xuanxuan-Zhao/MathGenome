import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C04_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCauchyTight
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRationalLaws
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWpLSC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCostLSC

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace A056.OT

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
  [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}

private lemma bound_liminf {f : ℕ → EReal} {b : EReal}
    (h : ∀ᶠ n in atTop, f n ≤ b) : liminf f atTop ≤ b :=
  (liminf_le_limsup).trans (limsup_le_of_le (h := h))

private lemma finiteMoment_limit {u : ℕ → Pp X p hp} (hu : CauchySeq u)
    {a : ProbabilityMeasure X} (ha : Tendsto (fun n => (u n).law) atTop (𝓝 a)) :
    HasFiniteMoment p a := by
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  obtain ⟨δ, hd, -⟩ := wp_dirac (u N) o
  let f := fun x => dist o x ^ p
  have hpos : 0 ≤ p := zero_le_one.trans hp
  have hf : Continuous f :=
    (continuous_const.dist continuous_id).rpow_const fun _ => Or.inr hpos
  have hn : ∀ x, 0 ≤ f x := fun _ => Real.rpow_nonneg dist_nonneg _
  have hl := integral_le_liminf (b := 0) ha
    (continuous_coe_real_ereal.comp hf).lowerSemicontinuous
    (fun x => EReal.coe_le_coe_iff.mpr (hn x))
  have hb : integral a.toMeasure (fun x => (f x : EReal)) ≤
      (((1 + Wp (u N) δ) ^ p : ℝ) : EReal) := by
    refine hl.trans (bound_liminf ?_)
    filter_upwards [eventually_ge_atTop N] with n hn'
    obtain ⟨δ', hd', he⟩ := wp_dirac (u n) o
    have e : δ' = δ := Subtype.ext (ProbabilityMeasure.toMeasure_injective (hd'.trans hd.symm))
    subst δ'
    have hi : Integrable f (u n).law.toMeasure := (momentAtIff hp _ o).mp (u n).2
    change integral (u n).law.toMeasure (fun x => (f x : EReal)) ≤ _
    rw [integral_real hi]
    apply EReal.coe_le_coe_iff.mpr
    refine he.symm.le.trans (Real.rpow_le_rpow (wp_nonneg _ _) ?_ hpos)
    exact (wp_triangle (u n) (u N) δ).trans
      (add_le_add_left (hN n hn' N le_rfl).le _)
  rw [integral_nonneg_part (Eventually.of_forall fun x =>
    EReal.coe_nonneg.mpr (hn x))] at hb
  have hfin := EReal.toENNReal_le_toENNReal hb
  rw [EReal.toENNReal_coe, EReal.real_coe_toENNReal] at hfin
  exact ⟨o, hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr
      (hfin.trans_lt ENNReal.ofReal_lt_top)⟩

instance Pp.completeSpace : CompleteSpace (Pp X p hp) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hc := Metric.cauchySeq_iff.mp hu
  have ht := wpCauchyTight u hc
  let v := fun n => (u n).law
  have hk : IsCompact (closure (range v)) := by
    apply isCompact_closure_of_isTightMeasureSet
    change IsTightMeasureSet (ProbabilityMeasure.toMeasure '' range v)
    rw [← range_comp]
    exact ht
  obtain ⟨a, -, φ, hφ, ha⟩ := hk.tendsto_subseq (x := v)
    (fun n => subset_closure (mem_range_self n))
  let b : Pp X p hp := ⟨a, finiteMoment_limit (hu.comp_tendsto hφ.tendsto_atTop) ha⟩
  refine ⟨b, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro n hn
  have hl := wp_le_liminf (μ := fun _ => u n) (ν := u ∘ φ) (a := u n) (b := b)
    tendsto_const_nhds ha
  refine lt_of_le_of_lt (EReal.coe_le_coe_iff.mp (hl.trans (bound_liminf ?_))) (half_lt_self hε)
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop N)] with k hk'
  exact EReal.coe_le_coe_iff.mpr (hN n hn (φ k) hk').le

theorem wpPolish : Spec.wpPolish := by
  intro X _ _ _ _ _ _ p hp
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense X
  obtain ⟨o, ho⟩ := hd.nonempty
  obtain ⟨hc, ha⟩ := rationalLawsDense p hp o D hD hd ho
  have hr : Dense (rationalLaws p hp D) := by
    apply Metric.dense_iff.mpr
    intro μ ε hε
    obtain ⟨ν, hν, h⟩ := ha μ ε hε
    exact ⟨ν, Metric.mem_ball.mpr ((dist_comm ν μ).trans_lt h), hν⟩
  exact ⟨Pp.metricSpace, rfl, inferInstance, ⟨⟨_, hc, hr⟩⟩, D, hD, hd, hc, hr⟩

end A056.OT
