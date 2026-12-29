import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_06
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRealLine

noncomputable section
open MeasureTheory
namespace A056.OT.RealLine
open OTPotential

theorem volume_map : Spec.volume_map := lineIsometry.measurePreserving

theorem subgradient_iff : Spec.subgradient_iff := by
  intro φ x y
  change (_ ∧ ∀ z, _ ≤ _) ↔ (_ ∧ ∀ z, _ ≤ _)
  apply and_congr Iff.rfl
  rw [lineIsometry.surjective.forall]
  simp only [Function.comp_apply, ← map_sub, lineIsometry.inner_map_map]

theorem gradient_map : Spec.gradient_map := by
  intro φ x hx
  have hi : lineIsometry x ∈ interior (finiteDomain (φ ∘ lineIsometry.symm)) := by
    apply mem_interior_iff_mem_nhds.mpr
    exact lineIsometry.symm.continuous.continuousAt.preimage_mem_nhds
      (show finiteDomain φ ∈ nhds (lineIsometry.symm (lineIsometry x)) by
        rw [lineIsometry.symm_apply_apply]
        exact mem_interior_iff_mem_nhds.mp hx.1)
  have hf := hx.2.hasGradientAt.hasFDerivAt
  have h' : _root_.HasGradientAt (OTPotential.realPart (φ ∘ lineIsometry.symm))
      (lineIsometry (OTPotential.gradient φ x)) (lineIsometry x) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd := lineIsometry.symm.toContinuousLinearEquiv.hasFDerivAt (x := lineIsometry x)
    have hf' : HasFDerivAt (OTPotential.realPart φ)
        (InnerProductSpace.toDual ℝ _ (OTPotential.gradient φ x)) (lineIsometry.symm (lineIsometry x)) := by
      rw [lineIsometry.symm_apply_apply]
      exact hf
    convert! hf'.comp (lineIsometry x) hd using 1
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := lineIsometry.surjective y
    simp [InnerProductSpace.toDual_apply_apply]
    simpa using lineIsometry.inner_map_map (OTPotential.gradient φ x) z
  exact ⟨⟨hi, h'.differentiableAt⟩, h'.gradient⟩

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem proper_comp (e : X ≃ₗᵢ[ℝ] Y) {φ : Y → EReal}
    (h : ProperConvex φ) : ProperConvex (φ ∘ e) := by
  obtain ⟨hn, ⟨x,hx⟩, hc⟩ := h
  refine ⟨fun z => hn _, ⟨e.symm x, ?_⟩, ?_⟩
  · change e (e.symm x) ∈ finiteDomain φ
    rwa [e.apply_symm_apply]
  · intro p hp q hq a b ha hb hab
    have H := hc (x := (e p.1,p.2)) hp (y := (e q.1,q.2)) hq ha hb hab
    simpa only [epigraph, Set.mem_ofPred_eq, Function.comp_apply, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul] using H

private theorem lsc_comp (e : X ≃ₗᵢ[ℝ] Y) {φ : Y → EReal}
    (h : LowerSemicontinuous φ) : LowerSemicontinuous (φ ∘ e) :=
  fun x b hb => (e.continuous.tendsto x).eventually (h (e x) b hb)

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

private theorem undo {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} {g : B → A} (hf : Measurable f) (hg : Measurable g)
    (h : Function.LeftInverse g f) (μ : ProbabilityMeasure A) :
    (μ.map f).map g = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hg hf, h.id, Measure.map_id]

private theorem pair_meas (e : X ≃ₗᵢ[ℝ] Y) : Measurable (Prod.map e e) :=
  (e.continuous.measurable.comp measurable_fst).prodMk
    (e.continuous.measurable.comp measurable_snd)

private theorem back (e : X ≃ₗᵢ[ℝ] Y) (μ : ProbabilityMeasure X) :
    (μ.map e).map e.symm = μ :=
  undo e.continuous.measurable e.symm.continuous.measurable e.symm_apply_apply μ

private theorem back₂ (e : X ≃ₗᵢ[ℝ] Y) (π : ProbabilityMeasure (X × X)) :
    (π.map (Prod.map e e)).map (Prod.map e.symm e.symm) = π :=
  undo (pair_meas e) (pair_meas e.symm) (by intro z; ext <;> simp [Prod.map]) π

theorem graph_map : Spec.graph_map := by
  intro μ T hT
  have hm := lineIsometry.continuous.measurable.comp (hT.comp lineIsometry.symm.continuous.measurable)
  refine ⟨hm, ProbabilityMeasure.toMeasure_injective ?_⟩
  have hg : Measurable (fun x => (x,T x)) := measurable_id.prodMk hT
  have hk : Measurable (fun x => (x,(lineIsometry ∘ T ∘ lineIsometry.symm) x)) := measurable_id.prodMk hm
  simp only [graphLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (pair_meas lineIsometry) hg, Measure.map_map hk lineIsometry.continuous.measurable]
  congr 1
  funext x
  simp

private def quad {V : Type} [NormedAddCommGroup V] (z : V × V) : EReal :=
  (‖z.1 - z.2‖ ^ 2 / 2 : ℝ)

omit [InnerProductSpace ℝ X] in
private theorem isCost_quad [SecondCountableTopology X] : IsCost (quad (V := X)) := by
  have hc : Continuous (quad (V := X)) := continuous_coe_real_ereal.comp
    (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2)
  exact ⟨hc.measurable, 0, fun z =>
    EReal.coe_le_coe_iff.mpr (div_nonneg (sq_nonneg _) (by norm_num))⟩

private theorem push_cost [SecondCountableTopology Y] (e : X ≃ₗᵢ[ℝ] Y) (π : ProbabilityMeasure (X × X)) :
    planCost quad (π.map (Prod.map e e)) = planCost quad π := by
  unfold planCost
  rw [ProbabilityMeasure.toMeasure_map, OT.integral_map (pair_meas e).aemeasurable
    isCost_quad.1.aemeasurable]
  congr 1
  funext z
  simp [quad, ← map_sub]

theorem cost_map : Spec.cost_map := push_cost lineIsometry

private theorem push_plan (e : X ≃ₗᵢ[ℝ] Y) {μ ν : ProbabilityMeasure X}
    {π : ProbabilityMeasure (X × X)} (hp : π ∈ couplings μ ν) :
    π.map (Prod.map e e) ∈ couplings (μ.map e) (ν.map e) := by
  obtain ⟨hx,hy⟩ := mem_couplings_iff.mp hp
  apply mem_couplings_iff.mpr
  simp only [ProbabilityMeasure.toMeasure_map, ← hx, ← hy,
    Measure.map_map measurable_fst (pair_meas e), Measure.map_map measurable_snd (pair_meas e),
    Measure.map_map e.continuous.measurable measurable_fst,
    Measure.map_map e.continuous.measurable measurable_snd]
  exact ⟨rfl,rfl⟩

private theorem push_opt [SecondCountableTopology X] [SecondCountableTopology Y] (e : X ≃ₗᵢ[ℝ] Y) {μ ν : ProbabilityMeasure X}
    {π : ProbabilityMeasure (X × X)} (hp : IsOptimalPlan quad μ ν π) :
    IsOptimalPlan quad (μ.map e) (ν.map e) (π.map (Prod.map e e)) := by
  refine ⟨push_plan e hp.1, le_antisymm ?_ (iInf₂_le _ (push_plan e hp.1))⟩
  rw [push_cost, hp.2]
  refine le_iInf₂ fun ρ hr => ?_
  have h := push_plan e.symm hr
  rw [back, back] at h
  rw [← push_cost e.symm ρ]
  exact iInf₂_le _ h

private theorem moment_push [SecondCountableTopology Y] (e : X ≃ₗᵢ[ℝ] Y) {μ : ProbabilityMeasure X}
    (h : HasFiniteMoment 2 μ) : HasFiniteMoment 2 (μ.map e) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨e x, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure
    (by fun_prop) e.continuous.measurable.aemeasurable]
  simpa [Function.comp_def] using hx

private theorem norm_push [SecondCountableTopology Y] (e : X ≃ₗᵢ[ℝ] Y) {μ : ProbabilityMeasure X}
    (h : Integrable (fun x => ‖x‖ ^ 2) (μ : Measure X)) :
    Integrable (fun x => ‖x‖ ^ 2) (μ.map e : Measure Y) := by
  rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure
    (by fun_prop) e.continuous.measurable.aemeasurable]
  simpa [Function.comp_def] using h

theorem optimal_of_contact : Spec.optimal_of_contact := by
  intro μ ν π hμ hν hp φ hc hl ha
  have H := OT.optimal_of_contact (norm_push lineIsometry.symm hμ) (norm_push lineIsometry.symm hν)
    (push_plan lineIsometry.symm hp) (proper_comp lineIsometry hc) (lsc_comp lineIsometry hl)
  have hopt : IsOptimalPlan quad (μ.map lineIsometry.symm) (ν.map lineIsometry.symm)
      (π.map (Prod.map lineIsometry.symm lineIsometry.symm)) := by
    apply H
    have ha' : ∀ᵐ z ∂((π.map (Prod.map lineIsometry.symm lineIsometry.symm)).map
        (Prod.map lineIsometry lineIsometry) : Measure (ℝ × ℝ)), z.2 ∈ subdifferential φ z.1 := by
      exact (congrArg (fun ρ : ProbabilityMeasure (ℝ × ℝ) => ∀ᵐ z ∂(ρ : Measure (ℝ × ℝ)),
        z.2 ∈ subdifferential φ z.1) (back₂ lineIsometry.symm π)).mpr ha
    rw [ProbabilityMeasure.toMeasure_map] at ha'
    filter_upwards [ae_of_ae_map (pair_meas lineIsometry).aemeasurable ha'] with z hz
    exact (subgradient_iff φ z.1 z.2).mpr hz
  have h := push_opt lineIsometry hopt
  erw [back lineIsometry.symm, back lineIsometry.symm, back₂ lineIsometry.symm] at h
  exact h

theorem brenier : Spec.brenier := by
  intro μ ν hμ hν hac c
  let e := lineIsometry.symm
  have hac' : (μ.map e : Measure (E 1)) ≪ euclideanVolume 1 := by
    have h := hac.map e.continuous.measurable
    rw [e.measurePreserving.map_eq] at h
    exact h
  obtain ⟨hu, _, T, hT, ht, _, φ, hc, hl, hd⟩ :=
    OT.brenier (moment_push e hμ) (moment_push e hν) hac'
  let S := lineIsometry ∘ T ∘ e
  obtain ⟨hs, he⟩ := graph_map (μ.map e) T hT.1.1
  have hp := push_opt e.symm ht
  rw [back, back] at hp
  change (graphLaw (μ.map e) T hT.1.1).map (Prod.map e.symm e.symm) =
    graphLaw ((μ.map e).map e.symm) S hs at he
  rw [back] at he
  rw [he] at hp
  have uniq : ∀ ρ, IsOptimalPlan c μ ν ρ → ρ = graphLaw μ S hs := by
    intro ρ hr
    have h := hu.unique (push_opt e hr) ht
    rw [← he, ← h, back₂]
  have hs' : IsTransportMap μ ν S := by
    refine ⟨hs, ProbabilityMeasure.toMeasure_injective ?_⟩
    have hm := (mem_couplings_iff.mp hp.1).2
    have hg : Measurable (fun x => (x,S x)) := measurable_id.prodMk hs
    rw [graphLaw, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd hg] at hm
    exact hm
  have hcost : mapCost c μ S = kantorovich c μ ν :=
    (planCost_graphLaw isCost_quad μ hs).symm.trans hp.2
  have hmk : monge c μ ν = kantorovich c μ ν :=
    le_antisymm ((iInf₂_le S hs').trans hcost.le) (kantorovich_le_monge isCost_quad μ ν)
  refine ⟨⟨_, hp, uniq⟩, hmk, S, ⟨hs', hcost.trans hmk.symm⟩, hp, ?_,
    φ ∘ e, proper_comp e hc, lsc_comp e hl, ?_⟩
  · intro R hr
    apply ae_eq_of_graphLaw_eq hr.1.1 hs
    exact uniq _ ⟨graphLaw_mem_couplings hr.1,
      (planCost_graphLaw isCost_quad μ hr.1.1).trans (hr.2.trans hmk)⟩
  · rw [ProbabilityMeasure.toMeasure_map] at hd
    filter_upwards [ae_of_ae_map e.continuous.measurable.aemeasurable hd] with x hx
    have g := gradient_map φ (e x) hx.1
    rw [show lineIsometry (e x) = x from lineIsometry.apply_symm_apply x] at g
    exact ⟨g.1, (congrArg lineIsometry hx.2).trans g.2.symm⟩

end A056.OT.RealLine
