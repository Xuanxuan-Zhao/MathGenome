import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MeasureExtraction
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open MeasureTheory Filter Topology
open scoped NNReal
namespace FourVolumeAnalysis.AN17

variable {E : Type} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E]

omit [MetricSpace E] [SecondCountableTopology E] [BorelSpace E] in
private lemma empty_zero [IsEmpty E] (μ : FiniteMeasure E) : μ = 0 := by
  ext S
  simp [Set.eq_empty_of_isEmpty S]

private lemma compactSubsequence [CompactSpace E] (u : ℕ → FiniteMeasure E)
    (B : ℝ≥0) (h : ∀ i, (u i).mass ≤ B) :
    ∃ (φ : ℕ → ℕ) (μ : FiniteMeasure E), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 μ) := by
  cases isEmpty_or_nonempty E with
  | inl hE =>
    refine ⟨id, 0, strictMono_id, ?_⟩
    simpa only [Function.comp_def, empty_zero] using
      (tendsto_const_nhds (α := ℕ) (x := (0 : FiniteMeasure E)) (f := atTop))
  | inr hE =>
    let x := fun i => ((u i).mass, (u i).normalize)
    obtain ⟨⟨m, p⟩, _, φ, hφ, ht⟩ :=
      (isCompact_Icc.prod isCompact_univ).tendsto_subseq
        (x := x) (fun i => ⟨Set.mem_Icc.mpr ⟨zero_le, h i⟩, Set.mem_univ _⟩)
    refine ⟨φ, m • p.toFiniteMeasure, hφ, ?_⟩
    have hp := (ProbabilityMeasure.toFiniteMeasure_isEmbedding E).continuous.continuousAt.tendsto.comp
      ht.snd_nhds
    exact (ht.fst_nhds.smul hp).congr fun i => (u (φ i)).self_eq_mass_smul_normalize.symm

omit [SecondCountableTopology E] in
private lemma continuitySet {u : ℕ → FiniteMeasure E} {μ : FiniteMeasure E}
    (ht : Tendsto u atTop (𝓝 μ)) (S : Set E) (hs : μ (frontier S) = 0) :
    Tendsto (fun j => u j S) atTop (𝓝 (μ S)) := by
  by_cases h : μ = 0
  · subst μ
    have hm := ht.mass
    change Tendsto (fun j => (u j).mass) atTop (𝓝 0) at hm
    change Tendsto _ _ (𝓝 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => zero_le) (fun j => (u j).apply_le_mass _)
  have : Nonempty E := by
    cases isEmpty_or_nonempty E with
    | inl he => exact (h (empty_zero μ)).elim
    | inr he => exact he
  have hn : μ.normalize (frontier S) = 0 := by
    rw [μ.normalize_eq_of_nonzero h, hs, mul_zero]
  have ha := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    (FiniteMeasure.tendsto_normalize_of_tendsto ht h) hn
  rw [μ.self_eq_mass_mul_normalize S]
  exact (ht.mass.mul ha).congr fun j => ((u j).self_eq_mass_mul_normalize S).symm

private lemma extractOne {K : Set E} (hK : IsCompact K)
    (u : ℕ → FiniteMeasure E) (B : ℝ≥0) (h : ∀ i, (u i).mass ≤ B ∧ u i Kᶜ = 0) :
    ∃ (φ : ℕ → ℕ) (μ : FiniteMeasure E), StrictMono φ ∧ CompactMeasureLimit K (u ∘ φ) μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → E := Subtype.val
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe hK.measurableSet
  let w := fun i => (u i).comap f
  obtain ⟨φ, ρ, hφ, ht⟩ := compactSubsequence w B fun i =>
    (FiniteMeasure.mass_comap_le f (u i)).trans (h i).1
  have eq : ∀ i, (w i).map f = u i := by
    intro i
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_map, show w i = (u i).comap f from rfl, FiniteMeasure.toMeasure_comap,
      hf.map_comap, Subtype.range_val, Measure.restrict_eq_self_of_ae_mem]
    exact ((u i).null_iff_toMeasure_null _).mp (h i).2
  have hm : Tendsto (u ∘ φ) atTop (𝓝 (ρ.map f)) :=
    ((FiniteMeasure.continuous_map (f := f) continuous_subtype_val).continuousAt.tendsto.comp ht).congr
      fun i => eq (φ i)
  refine ⟨φ, ρ.map f, hφ, ?_, ?_, hm.mass, continuitySet hm⟩
  · rw [FiniteMeasure.null_iff_toMeasure_null, FiniteMeasure.toMeasure_map,
      Measure.map_apply hf.measurable hK.measurableSet.compl]
    simp [f]
  · intro g
    have he : (ρ.map f).comap f = ρ := by
      apply FiniteMeasure.toMeasure_injective
      rw [FiniteMeasure.toMeasure_comap, FiniteMeasure.toMeasure_map, hf.comap_map]
    rw [he]
    exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht
      (BoundedContinuousFunction.mkOfCompact g)

/-- Extract once for each sequence, retaining the first limit on the refinement. -/
theorem extractMeasures : MeasureExtractionSpec := by
  intro X _ _ _ _ K hK u v B hu hv
  obtain ⟨φ, μ, hφ, hs, hg, hm, hc⟩ := extractOne hK u B hu
  obtain ⟨ψ, ν, hψ, hn⟩ := extractOne hK (v ∘ φ) B (fun i => hv (φ i))
  exact ⟨φ ∘ ψ, μ, ν, hφ.comp hψ,
    ⟨hs, fun g => (hg g).comp hψ.tendsto_atTop, hm.comp hψ.tendsto_atTop,
      fun S hS => (hc S hS).comp hψ.tendsto_atTop⟩, hn⟩

end FourVolumeAnalysis.AN17
