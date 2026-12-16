import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.OrbitEntropy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ShiftLimits

open OrbitEntropySpec
open scoped OrbitEntropySpec

noncomputable section

private theorem continuous_rotateLaw (ν : ProbabilityMeasure Circle) :
    Continuous (fun v : Circle => rotateLaw v ν) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  have hc : Continuous (Function.uncurry (fun (v z : Circle) => f (v * z))) := by
    change Continuous (fun p : Circle × Circle => f (p.1 * p.2))
    exact f.continuous.comp (continuous_fst.mul continuous_snd)
  have he := continuous_parametric_integral_of_continuous
    (μ := (ν : Measure Circle)) hc (s := Set.univ) isCompact_univ
  simp only [Measure.restrict_univ] at he
  convert he using 1
  funext v
  exact integral_map (continuous_const.mul continuous_id).measurable.aemeasurable
    f.continuous.aestronglyMeasurable

private theorem continuous_orbitRotation (ν : ProbabilityMeasure Circle) :
    Continuous (orbitRotation ν) :=
  (continuous_rotateLaw ν).subtype_mk _

local instance (ν : ProbabilityMeasure Circle) : CompactSpace (RotationOrbit ν) :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_rotateLaw ν))

open private probabilityMap_comp finiteRate_le_processEntropy entropyRate_nonneg
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy

private theorem entropy_zero_of_symbol_limit
    {E B K : Type*} [MeasurableSpace E] [MeasurableSpace B]
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : ProcessLaw E) (hμ : Stationary μ) {k : E → K} (hk : Measurable k)
    {y : ℕ → E → B} (hy : ∀ j, Measurable (y j)) {r : B → K} (hr : Measurable r)
    (hentropy : Tendsto (fun j => processEntropy (μ.map (symbolCoding (y j)))) atTop (𝓝 0))
    (hprob : TendstoInMeasure (μ : Measure (Path E))
      (fun j x => r (y j (x 0))) atTop (fun x => k (x 0))) :
    processEntropy (μ.map (symbolCoding k)) = 0 := by
  let κ := μ.map (symbolCoding k)
  have hκ : Stationary κ := stationary_symbolCoding hμ hk
  refine processEntropyFinePartitionsZero κ hκ fun ε hε => ?_
  obtain ⟨n, q, hq, hnull, hmesh⟩ := fineNullPartition (marginal 0 κ) hε
  refine ⟨n, q, hq, hnull, hmesh, ?_⟩
  let a : E → Fin n := q ∘ k
  let b (j : ℕ) : E → Fin n := q ∘ r ∘ y j
  have ha : Measurable a := hq.comp hk
  have hb (j : ℕ) : Measurable (b j) := hq.comp (hr.comp (hy j))
  have hka : κ.map (symbolCoding q) = μ.map (symbolCoding a) :=
    probabilityMap_comp μ (measurable_symbolCoding hk) (measurable_symbolCoding hq)
  have hkb (j : ℕ) : (μ.map (symbolCoding (y j))).map (symbolCoding (q ∘ r)) =
      μ.map (symbolCoding (b j)) :=
    probabilityMap_comp μ (measurable_symbolCoding (hy j)) (measurable_symbolCoding (hq.comp hr))
  have hnull' (i : Fin n) :
      Measure.map (fun x : Path E => k (x 0)) (μ : Measure (Path E))
        (frontier (q ⁻¹' {i})) = 0 := by
    have he : marginal 0 κ = μ.map (fun x : Path E => k (x 0)) :=
      probabilityMap_comp μ (measurable_symbolCoding hk) (measurable_pi_apply 0)
    rw [he] at hnull
    exact hnull i
  have hdis := partitionAgreement μ q hq (fun j x => r (y j (x 0))) (fun x => k (x 0))
    (fun j => (hr.comp (hy j)).comp (measurable_pi_apply 0))
    (hk.comp (measurable_pi_apply 0)) hnull' hprob
  let err (j : ℕ) := (μ : Measure (Path E)) {x | a (x 0) ≠ b j (x 0)}
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, a, b, Function.comp_apply, ne_comm] using hdis
  have herrReal : Tendsto (fun j => (err j).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp herr
  have hboundRate (j : ℕ) :
      ENNReal.ofReal (entropyRate (μ.map (symbolCoding (b j)))) ≤
        processEntropy (μ.map (symbolCoding (y j))) := by
    rw [← hkb j]
    exact finiteRate_le_processEntropy _ (hq.comp hr)
  have hrate : Tendsto (fun j => entropyRate (μ.map (symbolCoding (b j)))) atTop (𝓝 0) := by
    have he : Tendsto (fun j => ENNReal.ofReal (entropyRate (μ.map (symbolCoding (b j)))))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hentropy
        (fun _ => zero_le) hboundRate
    simpa only [ENNReal.toReal_zero, Function.comp_def, ENNReal.toReal_ofReal (entropyRate_nonneg _)]
      using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  let cost (t : ℝ) := binaryEntropy t + t * (Real.log (Nat.card (Fin n)) / Real.log 2)
  have hcost : Continuous cost := by
    unfold cost binaryEntropy EntropySpec.binaryEntropy
    fun_prop
  have hcost0 : cost 0 = 0 := by simp [cost, binaryEntropy, EntropySpec.binaryEntropy]
  have hcostLimit : Tendsto (fun j => cost (err j).toReal) atTop (𝓝 0) := by
    rw [← hcost0]
    exact hcost.continuousAt.tendsto.comp herrReal
  rw [hka]
  refine le_antisymm (ge_of_tendsto (by simpa using hrate.add hcostLimit) ?_) (entropyRate_nonneg _)
  filter_upwards with j
  let p : E → Fin n × Fin n := fun x => (a x, b j x)
  have hp : Measurable p := ha.prodMk (hb j)
  let joint := μ.map (symbolCoding p)
  have hf : firstProcessMarginal joint = μ.map (symbolCoding a) :=
    probabilityMap_comp μ (measurable_symbolCoding hp) (measurable_symbolCoding measurable_fst)
  have hs : secondProcessMarginal joint = μ.map (symbolCoding (b j)) :=
    probabilityMap_comp μ (measurable_symbolCoding hp) (measurable_symbolCoding measurable_snd)
  have hδ : CodingErrorSpec.disagreementProbability (joint : Measure (Path (Fin n × Fin n)))
      (fun x => (x 0).1) (fun x => (x 0).2) = (err j).toReal := by
    unfold CodingErrorSpec.disagreementProbability
    have hm : MeasurableSet {x : Path (Fin n × Fin n) | (x 0).1 ≠ (x 0).2} :=
      (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply (0 : ℤ)))
        (measurable_snd.comp (measurable_pi_apply (0 : ℤ)))).compl
    change (((μ.map (symbolCoding p)) : Measure (Path (Fin n × Fin n))) _).toReal = _
    rw [ProbabilityMeasure.map_apply' μ (measurable_symbolCoding hp).aemeasurable hm]
    rfl
  have herror := (show CodingErrorSpec.RateBound (A := Fin n) cost from rateCodingError)
    joint (stationary_symbolCoding hμ hp)
  rw [show ProcessSpec.firstProcessMarginal joint = _ from hf,
      show ProcessSpec.secondProcessMarginal joint = _ from hs, hδ] at herror
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans herror)

theorem rotationOrbitEntropyZero : rotationOrbitEntropyZeroStatement := by
  intro ν μ hμ hentropy hprob
  let metric := TopologicalSpace.metrizableSpaceMetric (RotationOrbit ν)
  exact entropy_zero_of_symbol_limit μ hμ measurable_fst
    (fun j => (measurable_pi_apply j).comp measurable_snd)
    (continuous_orbitRotation ν).measurable hentropy hprob

end

end ShiftLimits
