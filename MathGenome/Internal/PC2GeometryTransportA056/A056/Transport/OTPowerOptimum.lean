import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPowerOptimum
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMoments
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_01

open MeasureTheory Filter
noncomputable section
namespace A056.OT

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
  [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}
  {μ ν : Pp X p hp} {π : ProbabilityMeasure (X × X)}

private def massP (p : ℝ) (π : ProbabilityMeasure (X × X)) :=
  ∫ z, dist z.1 z.2 ^ p ∂(π : Measure (X × X))

private theorem mass_nn (p : ℝ) (π : ProbabilityMeasure (X × X)) : 0 ≤ massP p π :=
  integral_nonneg fun _ => Real.rpow_nonneg dist_nonneg _

theorem planCost_power (h : π ∈ couplings μ.law ν.law) :
    planCost (powerCost p) π =
      ((∫ z, dist z.1 z.2 ^ p ∂(π : Measure (X × X))) : ℝ) :=
  integral_real (couplingMoment hp μ.2 ν.2 h)

theorem exists_powerOptimal (μ ν : Pp X p hp) : ∃ π, IsPowerOptimal μ ν π := by
  apply exists_optimalPlan μ.law ν.law (b := 0)
  · exact (continuous_coe_real_ereal.comp
      ((continuous_fst.dist continuous_snd).rpow_const
        (p := p) fun _ => Or.inr (zero_le_one.trans hp))).lowerSemicontinuous
  · exact fun _ => EReal.coe_le_coe_iff.mpr (Real.rpow_nonneg dist_nonneg _)

private theorem optimal_iff_le {c : X × X → EReal} {a b : ProbabilityMeasure X} :
    IsOptimalPlan c a b π ↔ π ∈ couplings a b ∧
      ∀ ρ ∈ couplings a b, planCost c π ≤ planCost c ρ := by
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h, fun ρ k => e.le.trans (iInf₂_le ρ k)⟩
  · rintro ⟨h,l⟩
    exact ⟨h, le_antisymm (le_iInf₂ l) (iInf₂_le π h)⟩

private theorem mass_min (h : IsPowerOptimal μ ν π)
    {ρ} (k : ρ ∈ couplings μ.law ν.law) : massP p π ≤ massP p ρ := by
  have e := (optimal_iff_le.mp h).2 ρ k
  rw [planCost_power h.1, planCost_power k] at e
  exact EReal.coe_le_coe_iff.mp e

private theorem root_eq (h : IsPowerOptimal μ ν π) :
    massP p π ^ (1 / p) = Wp μ ν := by
  let : Nonempty ↥(couplings μ.law ν.law) := ⟨⟨π,h.1⟩⟩
  change _ = ⨅ ρ : ↥(couplings μ.law ν.law), massP p ρ.val ^ (1 / p)
  have l : ∀ ρ : ↥(couplings μ.law ν.law), massP p π ^ (1 / p) ≤
      massP p ρ.val ^ (1 / p) := fun ρ => Real.rpow_le_rpow (mass_nn p π)
        (mass_min h ρ.property) (div_nonneg zero_le_one (zero_le_one.trans hp))
  refine le_antisymm (le_ciInf l) (ciInf_le (f := fun ρ : ↥(couplings μ.law ν.law) => massP p ρ.val ^ (1 / p)) ?_ ⟨π,h.1⟩)
  exact ⟨_, by rintro _ ⟨ρ,rfl⟩; exact l ρ⟩

private theorem pow_eq (h : IsPowerOptimal μ ν π) :
    Wp μ ν ^ p = massP p π := by
  rw [← root_eq h, one_div, Real.rpow_inv_rpow (mass_nn p π) (zero_lt_one.trans_le hp).ne']

theorem wp_nonneg : Spec.wp_nonneg := by
  intro X _ _ _ _ _ _ p hp μ ν
  obtain ⟨π,h⟩ := exists_powerOptimal μ ν
  rw [← root_eq h]
  exact Real.rpow_nonneg (mass_nn p π) _

theorem wp_attained : Spec.wp_attained := by
  intro X _ _ _ _ _ _ p hp μ ν
  obtain ⟨π,h⟩ := exists_powerOptimal μ ν
  exact ⟨π,h.1,root_eq h⟩

theorem wp_rpow : Spec.wp_rpow := by
  intro X _ _ _ _ _ _ p hp μ ν
  obtain ⟨π,h⟩ := exists_powerOptimal μ ν
  rw [pow_eq h, ← h.2, planCost_power h.1]
  rfl

theorem isPowerOptimal_iff : Spec.isPowerOptimal_iff := by
  intro X _ _ _ _ _ _ p hp μ ν π
  constructor
  · exact fun h => ⟨h.1, root_eq h⟩
  · rintro ⟨k,e⟩
    refine ⟨k, ?_⟩
    change massP p π ^ (1 / p) = _ at e
    rw [planCost_power k, ← wp_rpow μ ν, ← e, one_div,
      Real.rpow_inv_rpow (mass_nn p π) (zero_lt_one.trans_le hp).ne']
    rfl

private theorem mass_le (h : π ∈ couplings μ.law ν.law) :
    Wp μ ν ^ p ≤ massP p π := by
  obtain ⟨ρ,k⟩ := exists_powerOptimal μ ν
  rw [pow_eq k]
  exact mass_min k h

private theorem wp_swap_le (μ ν : Pp X p hp) : Wp ν μ ≤ Wp μ ν := by
  obtain ⟨π,k⟩ := exists_powerOptimal μ ν
  obtain ⟨a,b⟩ := mem_couplings_iff.mp k.1
  have h : π.map Prod.swap ∈ couplings ν.law μ.law := by
    apply mem_couplings_iff.mpr
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst measurable_swap,
      Measure.map_map measurable_snd measurable_swap]
    exact ⟨b,a⟩
  apply (Real.rpow_le_rpow_iff (wp_nonneg ν μ) (wp_nonneg μ ν) (zero_lt_one.trans_le hp)).mp
  rw [pow_eq k]
  refine (mass_le h).trans_eq ?_
  unfold massP
  rw [ProbabilityMeasure.toMeasure_map, MeasureTheory.integral_map measurable_swap.aemeasurable
    (couplingMoment hp ν.2 μ.2 h).aestronglyMeasurable]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun z => congrArg (· ^ p) (dist_comm z.2 z.1))

theorem wp_symm : Spec.wp_symm := by
  intro X _ _ _ _ _ _ p hp μ ν
  exact le_antisymm (wp_swap_le ν μ) (wp_swap_le μ ν)

theorem wp_eq_zero_iff : Spec.wp_eq_zero_iff := by
  intro X _ _ _ _ _ _ p hp μ ν
  have hn := (zero_lt_one.trans_le hp).ne'
  rw [← Real.rpow_eq_zero (wp_nonneg μ ν) hn]
  constructor
  · intro e
    obtain ⟨π,k⟩ := exists_powerOptimal μ ν
    rw [pow_eq k] at e
    have hz := (integral_eq_zero_iff_of_nonneg
      (fun _ => Real.rpow_nonneg dist_nonneg _) (couplingMoment hp μ.2 ν.2 k.1)).mp e
    obtain ⟨a,b⟩ := mem_couplings_iff.mp k.1
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.law : Measure X) = (ν.law : Measure X)
    rw [← a, ← b]
    apply Measure.map_congr
    filter_upwards [hz] with z he
    exact dist_eq_zero.mp ((Real.rpow_eq_zero dist_nonneg hn).mp he)
  · rintro rfl
    let d : X → X × X := fun x => (x,x)
    have hd : Measurable d := measurable_id.prodMk measurable_id
    have h : μ.law.map d ∈ couplings μ.law μ.law := by
      apply mem_couplings_iff.mpr
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hd,
        Measure.map_map measurable_snd hd]
      exact ⟨Measure.map_id,Measure.map_id⟩
    refine le_antisymm ((mass_le h).trans_eq ?_) (Real.rpow_nonneg (wp_nonneg μ μ) _)
    unfold massP
    rw [ProbabilityMeasure.toMeasure_map, MeasureTheory.integral_map hd.aemeasurable
      (couplingMoment hp μ.2 μ.2 h).aestronglyMeasurable]
    simp [d, Real.zero_rpow hn]

theorem wp_dirac : Spec.wp_dirac := by
  intro X _ _ _ _ _ _ p hp μ o
  let δ : Pp X p hp := ⟨⟨Measure.dirac o, inferInstance⟩, o, integrable_dirac (enorm_lt_top)⟩
  refine ⟨δ,rfl,?_⟩
  obtain ⟨π,k⟩ := exists_powerOptimal μ δ
  obtain ⟨a,b⟩ := mem_couplings_iff.mp k.1
  have ho : ∀ᵐ z ∂(π : Measure (X × X)), z.2 = o := by
    apply ae_of_ae_map (p := fun y => y = o) measurable_snd.aemeasurable
    rw [b]
    exact (ae_dirac_iff (measurableSet_singleton o)).mpr rfl
  rw [pow_eq k, ← a]
  have hi := (momentAtIff hp μ.law o).mp μ.2
  rw [← a] at hi
  rw [MeasureTheory.integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ho] with z he
  simp [he, dist_comm]

theorem isPowerOptimal_two_iff_half : Spec.isPowerOptimal_two_iff_half := by
  intro X _ _ _ _ _ μ ν π
  let c : X × X → EReal := fun z => ((‖z.1 - z.2‖ ^ 2 / 2 : ℝ) : EReal)
  have half : ∀ ρ ∈ couplings μ.law ν.law,
      planCost c ρ = ((massP 2 ρ / 2 : ℝ) : EReal) := by
    intro ρ h
    unfold planCost c
    simp_rw [← dist_eq_norm, ← Real.rpow_two]
    rw [integral_real ((couplingMoment (by norm_num : (1 : ℝ) ≤ 2) μ.2 ν.2 h).div_const 2),
      integral_div]
    rfl
  change IsOptimalPlan (powerCost 2) μ.law ν.law π ↔ IsOptimalPlan c μ.law ν.law π
  rw [optimal_iff_le, optimal_iff_le]
  apply and_congr_right
  intro h
  refine forall_congr' fun ρ => forall_congr' fun k => ?_
  rw [half π h, half ρ k, planCost_power h, planCost_power k,
    EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
  rfl

end A056.OT
