import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C05_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C05_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPathPolish

open MeasureTheory
open scoped unitInterval
noncomputable section
namespace A056.Transport
open OT

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
  [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}

section
variable [MeasurableSpace (Geo X)] [BorelSpace (Geo X)]

theorem liftEndpoints (hX : IsGeodesicSpace X) (π : ProbabilityMeasure (X × X)) :
    ∃ ρ : ProbabilityMeasure (Geo X), ρ.map Geo.endpoints = π := by
  let _ := geoComplete X
  let x := Classical.arbitrary X
  let _ : Nonempty (Geo X) := ⟨(hX x x).choose⟩
  let F : Set ((X × X) × Geo X) := {z | Geo.endpoints z.2 = z.1}
  have hF : IsClosed F := isClosed_eq (continuousEndpoints.comp continuous_snd) continuous_fst
  obtain ⟨b,hb,he⟩ := exists_selector F hF (fun a => hX a.1 a.2) π.toMeasure
  have hm := hb.aemeasurable
  refine ⟨π.map (hm.mk b), Subtype.ext ?_⟩
  change (π.toMeasure.map (hm.mk b)).map Geo.endpoints = π.toMeasure
  rw [Measure.map_map continuousEndpoints.measurable hm.measurable_mk]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [hm.ae_eq_mk,he] with a ha h
  rw [Function.comp_apply, ← ha]
  exact h

omit [CompleteSpace X] [Nonempty X] in
private theorem pairLaw (ρ : ProbabilityMeasure (Geo X)) (s t : I) :
    ρ.map (fun γ => (Geo.eval s γ, Geo.eval t γ)) ∈
      couplings (ρ.map (Geo.eval s)) (ρ.map (Geo.eval t)) := by
  have hm := ((continuousGeoEval (X := X) s).prodMk (continuousGeoEval t)).measurable
  apply mem_couplings_iff.mpr
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hm,
    Measure.map_map measurable_snd hm]
  exact ⟨rfl,rfl⟩

omit [CompleteSpace X] [Nonempty X] in
theorem evaluationMoment (ρ : ProbabilityMeasure (Geo X))
    (h₀ : HasFiniteMoment p (ρ.map (Geo.eval 0)))
    (h₁ : HasFiniteMoment p (ρ.map (Geo.eval 1))) (hp : 1 ≤ p) (t : I) :
    HasFiniteMoment p (ρ.map (Geo.eval t)) := by
  have hd := couplingMoment hp h₀ h₁ (pairLaw ρ 0 1)
  rw [ProbabilityMeasure.toMeasure_map] at hd
  have hd' := hd.comp_measurable
    ((continuousGeoEval 0).prodMk (continuousGeoEval 1)).measurable
  obtain ⟨o,ho⟩ := h₀
  rw [ProbabilityMeasure.toMeasure_map] at ho
  have ho' := ho.comp_measurable (continuousGeoEval 0).measurable
  have hp0 := zero_le_one.trans hp
  refine ⟨o, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map]
  apply (integrable_map_measure
    (((continuous_const.dist continuous_id).rpow_const fun _ => Or.inr hp0).aestronglyMeasurable)
    (continuousGeoEval t).measurable.aemeasurable).mpr
  refine ((ho'.add hd').const_mul ((2 : ℝ) ^ (p - 1))).mono_nonneg
    (((continuous_const.dist (continuousGeoEval t)).rpow_const fun _ => Or.inr hp0).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg dist_nonneg _) ?_
  apply Filter.Eventually.of_forall
  intro γ
  have h : dist (Geo.eval 0 γ) (Geo.eval t γ) ≤ dist (Geo.eval 0 γ) (Geo.eval 1 γ) := by
    unfold Geo.eval
    rw [γ.property 0 t, show ((0 : I) : ℝ) = 0 from rfl, zero_sub, abs_neg, abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_left dist_nonneg t.property.2
  exact (Real.rpow_le_rpow dist_nonneg
    ((dist_triangle o (Geo.eval 0 γ) (Geo.eval t γ)).trans (add_le_add le_rfl h)) hp0).trans
      (momentPowerBound hp dist_nonneg dist_nonneg)

omit [CompleteSpace X] [Nonempty X] in
private theorem pairCost (ρ : ProbabilityMeasure (Geo X)) (hp : 1 ≤ p) (s t : I) :
    (∫ z, dist z.1 z.2 ^ p ∂(ρ.map (fun γ => (Geo.eval s γ, Geo.eval t γ))).toMeasure) ^
      (1 / p) = |(s : ℝ) - t| *
      (∫ z, dist z.1 z.2 ^ p ∂(ρ.map Geo.endpoints).toMeasure) ^ (1 / p) := by
  have hc : Continuous (fun z : X × X => dist z.1 z.2 ^ p) :=
    (continuous_fst.dist continuous_snd).rpow_const fun _ => Or.inr (zero_le_one.trans hp)
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map ((continuousGeoEval s).prodMk (continuousGeoEval t)).measurable.aemeasurable
      hc.aestronglyMeasurable,
    integral_map continuousEndpoints.measurable.aemeasurable hc.aestronglyMeasurable]
  have e (γ : Geo X) : dist (Geo.eval s γ) (Geo.eval t γ) ^ p =
      |(s : ℝ) - t| ^ p * dist (Geo.endpoints γ).1 (Geo.endpoints γ).2 ^ p := by
    unfold Geo.endpoints Geo.eval
    rw [γ.property s t, Real.mul_rpow (abs_nonneg _) dist_nonneg]
  simp_rw [e]
  rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
    (integral_nonneg fun _ => Real.rpow_nonneg dist_nonneg _), one_div,
    Real.rpow_rpow_inv (abs_nonneg _) (zero_lt_one.trans_le hp).ne']

end

private theorem exactSpeed (c : I → Pp X p hp)
    (h : ∀ s t : I, Wp (c s) (c t) ≤ |(s : ℝ) - t| * Wp (c 0) (c 1)) :
    ∀ s t : I, Wp (c s) (c t) = |(s : ℝ) - t| * Wp (c 0) (c 1) := by
  have ordered (s t : I) (hst : s ≤ t) :
      Wp (c s) (c t) = |(s : ℝ) - t| * Wp (c 0) (c 1) := by
    refine le_antisymm (h s t) ?_
    have a := h 0 s
    have b := h t 1
    rw [show ((0 : I) : ℝ) = 0 from rfl, zero_sub, abs_neg, abs_of_nonneg s.property.1] at a
    rw [show ((1 : I) : ℝ) = 1 from rfl, abs_of_nonpos (sub_nonpos.mpr t.property.2)] at b
    rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ t from hst))]
    linarith only [a,b,wp_triangle (c 0) (c s) (c 1),wp_triangle (c s) (c t) (c 1)]
  intro s t
  rcases le_total s t with hst | hts
  · exact ordered s t hst
  · rw [wp_symm (c s), abs_sub_comm]
    exact ordered t s hts

theorem dynamical : Spec.dynamical := by
  intro X _ _ _ _ _ _ hX p hp μ ν π hπ
  letI := borel (Geo X)
  haveI : BorelSpace (Geo X) := ⟨rfl⟩
  obtain ⟨ρ,he⟩ := liftEndpoints hX π
  obtain ⟨hc,hcost⟩ := (isPowerOptimal_iff μ ν π).mp hπ
  have ha := pairLaw ρ 0 1
  change ρ.map Geo.endpoints ∈ _ at ha
  rw [he] at ha
  have a := ha.1.symm.trans hc.1
  have b := ha.2.symm.trans hc.2
  have hm := evaluationMoment ρ (a.symm ▸ μ.2 : HasFiniteMoment p (ρ.map (Geo.eval 0)))
    (b.symm ▸ ν.2 : HasFiniteMoment p (ρ.map (Geo.eval 1))) hp
  let c : I → Pp X p hp := fun t => ⟨ρ.map (Geo.eval t), hm t⟩
  have e₀ : c 0 = μ := Subtype.ext a
  have e₁ : c 1 = ν := Subtype.ext b
  refine ⟨ρ,c,he,fun _ => rfl,e₀,e₁,?_⟩
  have upper (s t : I) : Wp (c s) (c t) ≤ |(s : ℝ) - t| * Wp μ ν := by
    refine (wp_le_coupling (μ := c s) (ν := c t) (pairLaw ρ s t)).trans ?_
    rw [pairCost ρ hp s t, he, hcost]
  have h := exactSpeed c (by rw [e₀,e₁]; exact upper)
  rw [e₀,e₁] at h
  exact h

theorem geodesicPp : Spec.geodesicPp := by
  intro X _ _ _ _ _ _ hX p hp
  refine ⟨Pp.metricSpace,rfl,?_⟩
  intro μ ν
  obtain ⟨π,hπ⟩ := wp_attained μ ν
  obtain ⟨ρ,c,_,_,a,b,h⟩ := dynamical hX μ ν π ((isPowerOptimal_iff μ ν π).mpr hπ)
  have hl : LipschitzWith ⟨Wp μ ν, wp_nonneg μ ν⟩ c := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change Wp (c s) (c t) ≤ Wp μ ν * dist (s : ℝ) (t : ℝ)
    rw [Real.dist_eq, h, mul_comm]
  refine ⟨⟨⟨c,hl.continuous⟩,?_⟩,Prod.ext a b⟩
  intro s t
  change Wp (c s) (c t) = _ * Wp (c 0) (c 1)
  rw [a,b,h]

end A056.Transport
