import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MBorelNet
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCloseLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCompactLawLift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov

open Filter MeasureTheory
open scoped NNReal Topology

namespace Geo05

/-- A finite-valued measurable map lifts measurably along any surjection. -/
private theorem exists_measurable_lift_of_finite_range
    {S R A : Type*} [MeasurableSpace S] [MeasurableSpace R] [MeasurableSpace A]
    [MeasurableSingletonClass R] {G : A → R} (hG : Function.Surjective G)
    {f : S → R} (hf : Measurable f) (hfin : (Set.range f).Finite) :
    ∃ k : S → A, Measurable k ∧ G ∘ k = f := by
  let : Finite (Set.range f) := hfin.to_subtype
  let preimage (y : Set.range f) : A := (hG y.val).choose
  refine ⟨preimage ∘ Set.rangeFactorization f,
    (measurable_of_countable preimage).comp (hf.subtype_mk), ?_⟩
  funext x
  exact (hG (f x)).choose_spec

/-- A probability carried by the image of a continuous map of compact metric
spaces admits a probability lift. -/
theorem exists_probabilityMeasure_map_eq_of_concentrated
    {A : Type u} {B : Type v} [MetricSpace A] [MetricSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    [CompactSpace A] [CompactSpace B] {F : A → B} (hF : Continuous F)
    (q : ProbabilityMeasure B) (hq : q.toMeasure (Set.range F)ᶜ = 0) :
    ∃ P : ProbabilityMeasure A, P.map F = q := by
  classical
  let R := Set.range F
  have hR : IsCompact R := isCompact_range hF
  let : CompactSpace R := isCompact_iff_compactSpace.mp hR
  have hRne : R.Nonempty := by
    by_contra h
    have hempty := Set.not_nonempty_iff_eq_empty.mp h
    simp [show Set.range F = ∅ from hempty] at hq
  let : Nonempty R := hRne.to_subtype
  let i : R → B := Subtype.val
  have hi : Continuous i := continuous_subtype_val
  -- Restrict the given law to the compact image.
  have hqae : ∀ᵐ y ∂q.toMeasure, y ∈ R := by
    rw [ae_iff]
    exact hq
  let qR : ProbabilityMeasure R :=
    ⟨q.toMeasure.comap i,
      (MeasurableEmbedding.subtype_coe hR.isClosed.measurableSet).isProbabilityMeasure_comap
        (by simpa only [i, Subtype.range_val] using hqae)⟩
  have hqR : qR.map i = q := by
    apply ProbabilityMeasure.toMeasure_injective
    change (q.toMeasure.comap i).map i = q.toMeasure
    rw [map_comap_subtype_coe hR.isClosed.measurableSet, Measure.restrict_eq_self_of_ae_mem hqae]
  let δ (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  obtain ⟨f, hf⟩ := Classical.skolem.mp
    (fun n : ℕ => exists_borel_finite_approximation_id (Z := R) (hδ n))
  let G : A → R := Set.rangeFactorization F
  have hG : Function.Surjective G := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := Classical.skolem.mp
    (fun n => exists_measurable_lift_of_finite_range hG (hf n).1 (hf n).2.1)
  have hid : qR.map id = qR := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  have hlim : Tendsto (fun n => qR.map (f n)) atTop (𝓝 qR) := by
    apply (tendsto_iff_of_close_maps (fun _ => qR) f (fun _ => id)
      (fun n => (δ n : ℝ)) (fun n => (hf n).1) (fun _ => measurable_id) ?_ ?_ qR).2
    · simpa only [hid] using (tendsto_const_nhds (x := qR))
    · simpa [δ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · intro n x
      exact (dist_comm (f n x) x).trans_le ((hf n).2.2 x)
  have hmap (n : ℕ) : (qR.map (f n)).map i = (qR.map (k n)).map F := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hi.measurable (hf n).1,
      Measure.map_map hF.measurable (hk n).1]
    have heq : i ∘ f n = F ∘ k n := by
      rw [← (hk n).2]
      rfl
    rw [heq]
  have hclosed : IsClosed (Set.range (fun P : ProbabilityMeasure A => P.map F)) :=
    (isCompact_range (ProbabilityMeasure.continuous_map hF)).isClosed
  have hlimB : Tendsto (fun n => (qR.map (f n)).map i) atTop (𝓝 q) := by
    rw [← hqR]
    exact (ProbabilityMeasure.continuous_map hi).continuousAt.tendsto.comp hlim
  exact hclosed.mem_of_tendsto hlimB
    (Eventually.of_forall fun n => ⟨qR.map (k n), (hmap n).symm⟩)

end Geo05
