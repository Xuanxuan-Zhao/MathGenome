import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDyadicLaw
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPathExtension
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWpNarrow
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C05_03
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology A056.Transport
namespace A056.OT

variable {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [TopologicalSpace.SeparableSpace X] in
private theorem evalMeas (t : unitInterval) :
    Measurable (Geo.eval (X := X) t) :=
  (continuous_eval_const t : Continuous (fun f : C(unitInterval, X) => f t)).measurable.comp
    measurable_subtype_coe

private theorem marginalLimit (π : ProbabilityMeasure (Geo X))
    {q : ℕ → unitInterval} {t : unitInterval} (ht : Tendsto q atTop (𝓝 t)) :
    Tendsto (fun n => π.map (Geo.eval (q n))) atTop (𝓝 (π.map (Geo.eval t))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have changeVar (s : unitInterval) :
      (∫ x, f x ∂(π.map (Geo.eval s)).toMeasure) =
      ∫ γ, f (Geo.eval s γ) ∂π.toMeasure :=
    MeasureTheory.integral_map (evalMeas s).aemeasurable f.continuous.aestronglyMeasurable
  simp only [changeVar]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (evalMeas (q n))).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun γ => f.norm_coe_le_norm _) ?_
  exact Eventually.of_forall fun γ =>
    (f.continuous.tendsto _).comp ((γ.val.continuous.tendsto t).comp ht)

theorem representation : Spec.representation := by
  classical
  intro X _ _ _ _ _ _ p hp h μ geo
  let : Countable DyadicTime := OTPathExtension.countableTimes
  obtain ⟨ρ, marg, opt, good⟩ := dyadicLaw h μ geo Transport.dyadicTimes
    (0 : DyadicTime).property (1 : DyadicTime).property
  change ∀ᵐ x ∂ρ.toMeasure, x ∈ dyadicPaths X at good
  obtain ⟨F, hF, agree⟩ := OTPathExtension.extension X
  obtain ⟨x₀, hx₀⟩ := good.exists
  -- Fill in the exceptional set with one fixed path.
  let G (x : DyadicTime → X) : Geo X :=
    if hx : x ∈ dyadicPaths X then F ⟨x, hx⟩ else F ⟨x₀, hx₀⟩
  have hG : Measurable G :=
    hF.dite (g := fun _ => F ⟨x₀, hx₀⟩) measurable_const (OTPathExtension.measurablePaths X)
  have ev : ∀ᵐ x ∂ρ.toMeasure, ∀ i : DyadicTime, Geo.eval i.val (G x) = x i := by
    filter_upwards [good] with x hx
    rw [show G x = F ⟨x,hx⟩ from dite_eq_left hx]
    exact (agree ⟨x,hx⟩).1
  let π := ρ.map G
  have dyad (i : DyadicTime) : π.map (Geo.eval i.val) = (μ i.val).law := by
    rw [← marg i]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [π, ProbabilityMeasure.toMeasure_map, Measure.map_map (evalMeas _) hG]
    exact Measure.map_congr (ev.mono fun x hx => hx i)
  refine ⟨π, ?_, ?_⟩
  · intro t
    obtain ⟨q, hq, ht⟩ := mem_closure_iff_seq_limit.mp (OTPathExtension.denseTimes t)
    have hw : Tendsto (fun n => Wp (μ (q n)) (μ t)) atTop (𝓝 0) := by
      simp only [geo _ t]
      have hc : Continuous (fun s : unitInterval =>
          |(s : ℝ) - (t : ℝ)| * Wp (μ 0) (μ 1)) := by fun_prop
      simpa only [Function.comp_def, sub_self, abs_zero, zero_mul] using
        (hc.tendsto t).comp ht
    have hn := (wpNarrow (fun n => μ (q n)) (μ t) (x₀ 0) hw).1
    exact tendsto_nhds_unique ((marginalLimit π ht).congr fun n => dyad ⟨q n,hq n⟩) hn
  · have he : π.map Geo.endpoints = ρ.map (fun x => (x 0, x 1)) := by
      have hm : Measurable (Geo.endpoints (X := X)) :=
        (evalMeas 0).prodMk (evalMeas 1)
      apply ProbabilityMeasure.toMeasure_injective
      simp only [π, ProbabilityMeasure.toMeasure_map, Measure.map_map hm hG]
      exact Measure.map_congr (ev.mono fun x hx => Prod.ext (hx 0) (hx 1))
    rw [he]
    exact opt

end A056.OT
