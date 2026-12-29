import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTClosedEmbedding
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import Mathlib.MeasureTheory.Measure.Portmanteau

open MeasureTheory Filter
noncomputable section
namespace A056.OT

private theorem map_back {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {i : X → Z} {g : Z → X} (hi : Measurable i) (hg : Measurable g)
    (μ : ProbabilityMeasure X) (h : ∀ᵐ x ∂μ.toMeasure, g (i x) = x) :
    (μ.map i).map g = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, Measure.map_map hg hi,
    Measure.map_congr (show g ∘ i =ᵐ[μ.toMeasure] id from h), Measure.map_id]

private theorem map_plan {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {i : X → Z} (hi : Measurable i) {μ ν : ProbabilityMeasure X}
    {π : ProbabilityMeasure (X × X)} (h : π ∈ couplings μ ν) :
    π.map (Prod.map i i) ∈ couplings (μ.map i) (ν.map i) := by
  obtain ⟨a,b⟩ := mem_couplings_iff.mp h
  apply mem_couplings_iff.mpr
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst (hi.prodMap hi),
    Measure.map_map measurable_snd (hi.prodMap hi), ← a, ← b,
    Measure.map_map hi measurable_fst, Measure.map_map hi measurable_snd]
  exact ⟨rfl,rfl⟩

theorem isClosed_mass_one {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {s : Set Z} (hs : IsClosed s) :
    IsClosed {ρ : ProbabilityMeasure Z | ρ.toMeasure s = 1} := by
  let S := {ρ : ProbabilityMeasure Z | ρ.toMeasure s = 1}
  apply isClosed_of_closure_subset
  intro μ h
  have : (nhdsWithin μ S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h
  have ht : Tendsto id (nhdsWithin μ S) (nhds μ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hs
  have he : ∀ᶠ ρ in nhdsWithin μ S, (id ρ).toMeasure s = 1 := self_mem_nhdsWithin
  rw [limsup_congr he, limsup_const] at hl
  exact le_antisymm prob_le_one hl

variable {X Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

theorem moment_map_isometry [Nonempty X] {i : X → Z} (hi : Isometry i)
    {p : ℝ} (hp : 1 ≤ p) (μ : ProbabilityMeasure X) :
    HasFiniteMoment p (μ.map i) ↔ HasFiniteMoment p μ := by
  let o := Classical.arbitrary X
  rw [momentAtIff hp _ (i o), momentAtIff hp μ o, ProbabilityMeasure.toMeasure_map,
    integrable_map_measure (by fun_prop) hi.continuous.measurable.aemeasurable]
  simp only [Function.comp_def, hi.dist_eq]

variable [TopologicalSpace.SeparableSpace Z]

private theorem cost_map_iso {i : X → Z} (hi : Isometry i) {p : ℝ} (hp : 1 ≤ p)
    (π : ProbabilityMeasure (X × X)) :
    (∫ z, dist z.1 z.2 ^ p ∂(π.map (Prod.map i i)).toMeasure) =
    ∫ z, dist z.1 z.2 ^ p ∂π.toMeasure := by
  have m := hi.continuous.measurable
  rw [ProbabilityMeasure.toMeasure_map, MeasureTheory.integral_map
    (m.prodMap m).aemeasurable (by fun_prop)]
  simp only [Prod.map, hi.dist_eq]

theorem wpEmbedding : Spec.wpEmbedding := by
  intro X Z _ _ _ _ _ _ _ _ _ _ _ _ i hi p hp
  have hs := hi.isClosedEmbedding.isClosed_range
  have mi := hi.continuous.measurable
  obtain ⟨g,mg,hg⟩ := hi.isClosedEmbedding.measurableEmbedding.exists_measurable_extend
    (measurable_id : Measurable (id : X → X)) (fun _ => inferInstance)
  have left : Function.LeftInverse g i := fun x => congrFun hg x
  let F : Pp X p hp → Pp Z p hp := fun μ =>
    ⟨μ.law.map i, (moment_map_isometry hi hp μ.law).mpr μ.2⟩
  have back (μ : Pp X p hp) : (F μ).law.map g = μ.law :=
    map_back mi mg μ.law (Eventually.of_forall left)
  have full (μ : Pp X p hp) : (F μ).law.toMeasure (Set.range i) = 1 := by
    change (μ.law.map i).toMeasure _ = _
    rw [ProbabilityMeasure.map_apply' _ mi.aemeasurable hs.measurableSet]
    simp
  have fixed (ρ : ProbabilityMeasure Z) (h : ρ.toMeasure (Set.range i) = 1) :
      ∀ᵐ z ∂ρ.toMeasure, i (g z) = z := by
    have hm : ∀ᵐ z ∂ρ.toMeasure, z ∈ Set.range i :=
      (mem_ae_iff_prob_eq_one hs.measurableSet).mpr h
    filter_upwards [hm] with z hz
    obtain ⟨x,rfl⟩ := hz
    rw [left x]
  have liftPlan (μ ν : Pp X p hp) (γ : ProbabilityMeasure (Z × Z))
      (h : γ ∈ couplings (F μ).law (F ν).law) :
      γ.map (Prod.map g g) ∈ couplings μ.law ν.law ∧
      (γ.map (Prod.map g g)).map (Prod.map i i) = γ := by
    constructor
    · simpa only [back] using map_plan mg h
    · apply map_back (mg.prodMap mg) (mi.prodMap mi)
      obtain ⟨a,b⟩ := mem_couplings_iff.mp h
      have h₁ := fixed _ (full μ)
      have h₂ := fixed _ (full ν)
      rw [← a] at h₁
      rw [← b] at h₂
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h₁,
        ae_of_ae_map measurable_snd.aemeasurable h₂] with z hz hw
      exact Prod.ext hz hw
  refine ⟨hs, isClosed_mass_one hs, F, fun _ => rfl, ?_, ?_, ?_, g, mg, left, ?_⟩
  · intro μ ν e
    apply Subtype.ext
    change μ.law = ν.law
    rw [← back μ, ← back ν, e]
  · ext ρ
    constructor
    · rintro ⟨μ,rfl⟩
      exact full μ
    · intro h
      have e := map_back mg mi ρ.law (fixed ρ.law h)
      have hm : HasFiniteMoment p (ρ.law.map g) := by
        rw [← moment_map_isometry hi hp, e]
        exact ρ.2
      exact ⟨⟨ρ.law.map g,hm⟩, Subtype.ext e⟩
  · intro μ ν
    apply le_antisymm
    · obtain ⟨π,h,e⟩ := wp_attained μ ν
      refine (wp_le_coupling (μ := F μ) (ν := F ν) (map_plan mi h)).trans_eq ?_
      rw [cost_map_iso hi hp, e]
    · obtain ⟨γ,h,e⟩ := wp_attained (F μ) (F ν)
      obtain ⟨a,b⟩ := liftPlan μ ν γ h
      refine (wp_le_coupling (μ := μ) (ν := ν) a).trans_eq ?_
      rw [← cost_map_iso hi hp, b, e]
  · intro μ ν
    refine ⟨?_, liftPlan μ ν⟩
    intro π h
    refine ⟨map_plan mi h, ?_⟩
    intro c hc
    exact integral_map (mi.prodMap mi).aemeasurable hc.aemeasurable

theorem wpClosedSubset : Spec.wpClosedSubset := by
  intro Z _ _ _ _ _ s hs hn p hp
  have : Nonempty s := hn.to_subtype
  have : Nonempty Z := hn.to_type
  have : CompleteSpace s := hs.completeSpace_coe
  have hi : Isometry (Subtype.val : s → Z) := fun _ _ => rfl
  simpa only [Subtype.range_coe] using (wpEmbedding hi p hp).2

theorem wpInterval : Spec.wpInterval := by
  intro a b hab
  refine ⟨?_, wpClosedSubset _ isClosed_Icc (Set.nonempty_Icc.mpr hab) _ _⟩
  intro μ
  refine ⟨⟨a, le_rfl, hab⟩, Continuous.integrable_of_hasCompactSupport ?_
    (HasCompactSupport.of_compactSpace _)⟩
  fun_prop

end A056.OT
