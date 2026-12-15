import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCouplings
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Gluing along a Borel map and gluing of adjacent couplings. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

universe u v w

namespace Geo05

/-- Glue a probability law to a joint law whose first coordinate is its image under a Borel map. -/
theorem exists_glued_law {A : Type u} {B : Type v} {C : Type w}
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
    [MetricSpace C] [MeasurableSpace C] [BorelSpace C] [CompactSpace C]
    (P : ProbabilityMeasure A) (e : A → B) (q : ProbabilityMeasure (B × C))
    (he : Measurable e) (hq : q.map Prod.fst = P.map e) :
    ∃ r : ProbabilityMeasure (A × C),
      r.map Prod.fst = P ∧ r.map (fun z ↦ (e z.1, z.2)) = q := by
  have : Nonempty C := q.nonempty.elim fun z ↦ ⟨z.2⟩
  let K : Kernel B C := q.toMeasure.condKernel
  let K' : Kernel A C := K.comap e he
  let r : ProbabilityMeasure (A × C) := ⟨P.toMeasure ⊗ₘ K', inferInstance⟩
  have hfst : q.toMeasure.fst = P.toMeasure.map e :=
    congrArg ProbabilityMeasure.toMeasure hq
  have hdis : q.toMeasure.fst ⊗ₘ K = q.toMeasure :=
    q.toMeasure.disintegrate K
  refine ⟨r, ProbabilityMeasure.toMeasure_injective ?_, ProbabilityMeasure.toMeasure_injective ?_⟩
  · exact Measure.fst_compProd P.toMeasure K'
  · change (P.toMeasure ⊗ₘ K').map (fun z ↦ (e z.1, z.2)) = q.toMeasure
    have hf : Measurable (fun z : A × C ↦ (e z.1, z.2)) :=
      (he.comp measurable_fst).prodMk measurable_snd
    rw [← hdis, hfst]
    -- A section over a of the preimage is exactly the section over e a.
    ext s hs
    rw [Measure.map_apply hf hs, Measure.compProd_apply (hf hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) he]
    rfl

private theorem map_probability_map {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (p : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (p.map f).map g = p.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hg hf)

/-- Glue laws on the two adjacent pairs with a common middle marginal. -/
theorem exists_glued_triple {A : Type u} {B : Type v} {C : Type w}
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
    [MetricSpace C] [MeasurableSpace C] [BorelSpace C] [CompactSpace C]
    (p : ProbabilityMeasure (A × B)) (q : ProbabilityMeasure (B × C))
    (hpq : p.map Prod.snd = q.map Prod.fst) :
    ∃ r : ProbabilityMeasure (A × B × C),
      r.map (fun z ↦ (z.1, z.2.1)) = p ∧ r.map Prod.snd = q := by
  obtain ⟨r, h₁, h₂⟩ := exists_glued_law p Prod.snd q measurable_snd hpq.symm
  let assoc : (A × B) × C ≃ᵐ A × B × C := MeasurableEquiv.prodAssoc
  refine ⟨r.map assoc, ?_, ?_⟩
  · rw [map_probability_map r (g := fun z ↦ (z.1, z.2.1)) assoc.measurable
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))]
    exact h₁
  · rw [map_probability_map r assoc.measurable measurable_snd]
    exact h₂

/-- Compose two couplings into a law with the prescribed adjacent coordinate pairs. -/
theorem exists_glued_couplings {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ₀ μ₁ μ₂ : ProbabilityMeasure X} {p q : ProbabilityMeasure (X × X)}
    (hp : p ∈ couplings μ₀ μ₁) (hq : q ∈ couplings μ₁ μ₂) :
    ∃ r : ProbabilityMeasure (X × X × X),
      r.map (fun z ↦ (z.1, z.2.1)) = p ∧ r.map Prod.snd = q := by
  change p.map Prod.fst = μ₀ ∧ p.map Prod.snd = μ₁ at hp
  change q.map Prod.fst = μ₁ ∧ q.map Prod.snd = μ₂ at hq
  exact exists_glued_triple p q (hp.2.trans hq.1.symm)

end Geo05
