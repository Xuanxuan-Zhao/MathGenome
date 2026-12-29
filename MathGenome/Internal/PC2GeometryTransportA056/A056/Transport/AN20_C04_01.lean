import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPowerOptimum
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open MeasureTheory
noncomputable section
namespace A056.OT

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
  [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}

omit [CompleteSpace X] [Nonempty X] in
private theorem projected_dist {μ ν : Pp X p hp} {π : ProbabilityMeasure (X × X)}
    (h : π ∈ couplings μ.law ν.law) {γ : ProbabilityMeasure (X × X × X)}
    (f : X × X × X → X × X) (hf : Measurable f) (he : γ.map f = π) :
    MemLp (fun t => dist (f t).1 (f t).2) (ENNReal.ofReal p) γ.toMeasure ∧
    lpNorm (fun t => dist (f t).1 (f t).2) (ENNReal.ofReal p) γ.toMeasure =
      (∫ z, dist z.1 z.2 ^ p ∂π.toMeasure) ^ (1 / p) := by
  have hm : MeasurePreserving f γ.toMeasure π.toMeasure :=
    ⟨hf, by rw [← he, ProbabilityMeasure.toMeasure_map]⟩
  let d : X × X → ℝ := fun z => dist z.1 z.2
  have hd : AEStronglyMeasurable d π.toMeasure :=
    (continuous_fst.dist continuous_snd).aestronglyMeasurable
  have hp0 := zero_lt_one.trans_le hp
  have hn := (ENNReal.ofReal_pos.mpr hp0).ne'
  constructor
  · have hi : MemLp d (ENNReal.ofReal p) π.toMeasure := by
      rw [← integrable_norm_rpow_iff hd hn ENNReal.ofReal_ne_top]
      simpa only [d, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
        ENNReal.toReal_ofReal hp0.le] using couplingMoment hp μ.2 ν.2 h
    exact hi.comp_measurePreserving hm
  · change lpNorm (d ∘ f) _ _ = _
    rw [← toReal_eLpNorm, eLpNorm_comp_measurePreserving hd hm, toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hn ENNReal.ofReal_ne_top hd]
    simp only [d, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
      ENNReal.toReal_ofReal hp0.le, one_div]

omit [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X] [BorelSpace X] in
theorem wp_le_coupling {μ ν : Pp X p hp} {π : ProbabilityMeasure (X × X)}
    (h : π ∈ couplings μ.law ν.law) :
    Wp μ ν ≤ (∫ z, dist z.1 z.2 ^ p ∂π.toMeasure) ^ (1 / p) := by
  unfold Wp
  refine ciInf_le (f := fun ρ : ↥(couplings μ.law ν.law) =>
    (∫ z, dist z.1 z.2 ^ p ∂ρ.val.toMeasure) ^ (1 / p)) ?_ ⟨π,h⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨ρ,rfl⟩
  exact Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg dist_nonneg _) _

theorem wp_triangle : Spec.wp_triangle := by
  intro X _ _ _ _ _ _ p hp μ ν η
  obtain ⟨π,hπ,eπ⟩ := wp_attained μ ν
  obtain ⟨ρ,hρ,eρ⟩ := wp_attained ν η
  obtain ⟨γ,a,b,_⟩ := exists_glued_triple hπ hρ
  let xy : X × X × X → X × X := fun t => (t.1,t.2.1)
  let xz : X × X × X → X × X := fun t => (t.1,t.2.2)
  have mxy : Measurable xy := measurable_fst.prodMk measurable_snd.fst
  have mxz : Measurable xz := measurable_fst.prodMk measurable_snd.snd
  have hc : γ.map xz ∈ couplings μ.law η.law := by
    have l := (mem_couplings_iff.mp hπ).1
    have r := (mem_couplings_iff.mp hρ).2
    change γ.map xy = π at a
    rw [← a, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst mxy] at l
    rw [← b, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd measurable_snd] at r
    apply mem_couplings_iff.mpr
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst mxz,
      Measure.map_map measurable_snd mxz]
    exact ⟨l,r⟩
  obtain ⟨h₁,n₁⟩ := projected_dist (γ := γ) hπ xy mxy a
  obtain ⟨h₂,n₂⟩ := projected_dist (γ := γ) hρ Prod.snd measurable_snd b
  have n₃ := (projected_dist (γ := γ) hc xz mxz rfl).2
  rw [← eπ, ← eρ, ← n₁, ← n₂]
  refine (wp_le_coupling hc).trans ?_
  rw [← n₃]
  refine (lpNorm_mono_real (h₁.add h₂) ?_).trans (lpNorm_add_le h₁ (ENNReal.one_le_ofReal.mpr hp))
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  exact dist_triangle t.1 t.2.1 t.2.2

instance Pp.metricSpace : MetricSpace (Pp X p hp) where
  dist := Wp
  dist_self μ := (wp_eq_zero_iff μ μ).mpr rfl
  dist_comm := wp_symm
  dist_triangle := wp_triangle
  eq_of_dist_eq_zero := fun {μ ν} => (wp_eq_zero_iff μ ν).mp

theorem wp_metric : Spec.wp_metric := by
  intro X _ _ _ _ _ _ p hp
  exact ⟨Pp.metricSpace, rfl⟩

theorem wassersteinMetric : Spec.wassersteinMetric :=
  ⟨momentAtIff, couplingMoment, wp_attained, wp_rpow, wp_nonneg, wp_eq_zero_iff,
    wp_symm, wp_triangle, wp_metric, wp_dirac⟩

end A056.OT
