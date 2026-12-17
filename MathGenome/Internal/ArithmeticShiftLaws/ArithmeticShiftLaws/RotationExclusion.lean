import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RotationExclusion
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.NecessityD
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.IrrationalComponents
open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.RotationExclusion

open ShiftLawSpec IrrationalComponentsSpec ModelSpec
open ComplexShiftLimits.EntropySpec (finiteKernelProduct)
open private pushConditionalLaw from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.NecessityD
open private measurableBlockProduct from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterMoments

noncomputable section

private theorem prob_map_map {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hg hf

/-- A measurable sitewise recoding preserves the conditional products and
leaves the background marginal unchanged. -/
private theorem recode_model {E F : Type} [MeasurableSpace E] [StandardBorelSpace E]
    [MeasurableSpace F] [StandardBorelSpace F] {f : E → F} (hf : Measurable f)
    {ν : ProcessLaw E} (hν : isModelLaw.{0,0} ν) :
    isModelLaw.{0,0} (ν.map (fun x h => f (x h))) := by
  obtain ⟨I, hI, μ, κ, joint, ⟨hμ, hκ, hbase, hprod⟩, hobs⟩ := hν
  let q : Path E → Path F := fun x h => f (x h)
  let p : BackgroundSpec.Point I × Path E → BackgroundSpec.Point I × Path F :=
    fun x => (x.1, q x.2)
  let k : BackgroundSpec.Site I → ProbabilityMeasure F := fun s => (κ s).map f
  have hq : Measurable q :=
    Measurable.of_eval fun h => hf.comp (measurable_pi_apply h)
  have hp : Measurable p := measurable_fst.prodMk (hq.comp measurable_snd)
  have hk : Measurable k :=
    ((Measure.measurable_map f hf).comp (measurable_subtype_coe.comp hκ)).subtype_mk
  refine ⟨I, hI, μ, k, joint.map p, ⟨hμ, hk, ?_, ?_⟩, ?_⟩
  · exact (prob_map_map joint hp measurable_fst).trans hbase
  · intro J
    let g : (J → E) → (J → F) := fun x h => f (x h)
    have hg : Measurable g :=
      Measurable.of_eval fun h => hf.comp (measurable_pi_apply h)
    let K := fun b : BackgroundSpec.Point I => finiteKernelProduct (siteLaws κ) J b
    let K' := fun b : BackgroundSpec.Point I => finiteKernelProduct (siteLaws k) J b
    have hK : Measurable K := measurableBlockProduct fun h =>
      hκ.comp ((measurable_pi_apply h.val).comp measurableExpandBackground)
    have hK' : Measurable K' := measurableBlockProduct fun h =>
      hk.comp ((measurable_pi_apply h.val).comp measurableExpandBackground)
    have hmap (b : BackgroundSpec.Point I) : (K b).map g = K' b := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.pi_map_pi fun _ => hf.aemeasurable
    exact pushConditionalLaw joint p hp
      (fun x (h : J) => x.2 h) (Measurable.of_eval fun h =>
        (measurable_pi_apply h.val).comp measurable_snd)
      (fun x (h : J) => x.2 h) (Measurable.of_eval fun h =>
        (measurable_pi_apply h.val).comp measurable_snd)
      (fun _ => g) (hg.comp measurable_snd) K hK K' hK'
      hmap (Filter.Eventually.of_forall fun _ => rfl) (hprod J)
  · unfold observationLaw at hobs ⊢
    rw [prob_map_map joint hp measurable_snd, ← hobs,
      prob_map_map joint measurable_snd hq]
    rfl

private theorem necessity_model (hI : APhaseEstimatesSpec.PhaseInverseEstimate)
    (hL : APhaseEstimatesSpec.PhaseResidualFactorization)
    {r : ℕ} {d : Fin r → ℂ} {X : ℕ → ℕ → Fin r → ℂ} {N : ℕ → ℕ+}
    {hN : Tendsto (fun j => (N j : ℕ)) atTop atTop} {ν : ProcessLaw (Fin r → ℂ)}
    (hphase : PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ))
      ⟨fun j => (N j).pos, hN⟩ X)
    (hlim : IsOrdinaryShiftLimit d X N ν) : isModelLaw.{0,0} ν := by
  obtain ⟨ν', hproj, I, hCount, φ, t, κ, joint, hφ, ht, hconv, heq, hmodel, _⟩ :=
    ArithmeticShiftLaws.ordinaryNecessity hI hL r d X N hN ν hphase hlim
  refine ⟨I, hCount, joint.map Prod.fst, κ, joint, hmodel, ?_⟩
  rw [← hproj, ← heq]
  unfold observationLaw
  rw [prob_map_map joint (measurable_fst.fst.prodMk
    (measurable_fst.snd.fst.prodMk measurable_snd)) measurable_snd.snd]
  rfl

private theorem circle_retraction :
    ∃ R : ℂ → Circle, Measurable R ∧ Function.LeftInverse R ((↑) : Circle → ℂ) := by
  have hc : MeasurableEmbedding ((↑) : Circle → ℂ) :=
    MeasurableEmbedding.subtype_coe
      (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := (1 : ℝ))).measurableSet
  obtain ⟨R, hR, he⟩ := hc.exists_measurable_extend
    (measurable_id : Measurable (id : Circle → Circle)) (fun _ => ⟨1⟩)
  exact ⟨R, hR, fun x => congrFun he x⟩

theorem exclusion_conditional (outside : outsideModelStatement.{0}) :
    RotationExclusionSpec.exclusionStatement := by
  intro hI hL a ha d X N hN hphase hlim
  let e : ℂ → Fin 1 → ℂ := fun z _ => z
  have he : Continuous e := continuous_pi fun _ => continuous_id
  let Q : Path ℂ → Path (Fin 1 → ℂ) := fun x h => e (x h)
  have hQ : Continuous Q := continuous_pi fun h => he.comp (continuous_apply h)
  let ν : ProcessLaw ℂ := (rotationLaw a).map (fun x h => (x h : ℂ))
  have hp : PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ))
      ⟨fun j => (N j).pos, hN⟩ (fun j n => e (X j n)) := by
    refine ⟨?_, fun ψ => hphase.2 (ψ.compContinuous ⟨e, he⟩)⟩
    intro ε hε
    obtain ⟨K, hK⟩ := hphase.1 ε hε
    refine ⟨K, fun j => ?_⟩
    simpa [e, pi_norm_const'] using hK j
  have hmap (j : ℕ) :
      (ordinaryEmpiricalLaw d (X j) (N j)).map Q =
        ordinaryEmpiricalLaw (e d) (fun n => e (X j n)) (N j) := by
    change (((ShiftLimits.ProcessSpec.uniformPrefix (N j)).map
      (ShiftLimits.ProcessSpec.shiftedRow (CoreSpec.signedExtension d (X j)))).map Q) =
      (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map
        (ShiftLimits.ProcessSpec.shiftedRow (CoreSpec.signedExtension (e d) (fun n => e (X j n))))
    rw [prob_map_map _ (measurable_of_countable _) hQ.measurable]
    congr 1
    funext n h
    simp only [Function.comp_apply, Q, ShiftLimits.ProcessSpec.shiftedRow, CoreSpec.signedExtension]
    split_ifs <;> rfl
  have hl : IsOrdinaryShiftLimit (e d) (fun j n => e (X j n)) N (ν.map Q) := by
    obtain ⟨φ, hφ, hNφ, hconv⟩ := hlim
    refine ⟨φ, hφ, hNφ, ?_⟩
    change Tendsto (fun i => ordinaryEmpiricalLaw (e d) (fun n => e (X (φ i) n))
      (N (φ i))) atTop (𝓝 (ν.map Q))
    simpa only [Function.comp_apply, hmap] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ ν hconv hQ
  obtain ⟨R, hR, hRc⟩ := circle_retraction
  let f : (Fin 1 → ℂ) → Circle := fun y => R (y 0)
  have hf : Measurable f := hR.comp (measurable_pi_apply 0)
  let : PolishSpace Circle :=
    (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  have hm : isModelLaw.{0,0} ((ν.map Q).map (fun x h => f (x h))) :=
    recode_model hf (necessity_model (hN := hN) hI hL hp hl)
  have hrec : (ν.map Q).map (fun x h => f (x h)) = rotationLaw a := by
    have hc : Measurable (fun x : Path Circle => fun h : ℤ => (x h : ℂ)) :=
      Measurable.of_eval fun h => Circle.measurable_coe.comp
        (measurable_pi_apply h)
    have hF : Measurable (fun x : Path (Fin 1 → ℂ) => fun h : ℤ => f (x h)) :=
      Measurable.of_eval fun h => hf.comp (measurable_pi_apply h)
    rw [prob_map_map ν hQ.measurable hF, show ν =
      (rotationLaw a).map (fun x h => (x h : ℂ)) from rfl,
      prob_map_map _ hc (hF.comp hQ.measurable)]
    have hid : (fun (x : Path (Fin 1 → ℂ)) h => f (x h)) ∘ Q ∘
        (fun (x : Path Circle) h => (x h : ℂ)) = id := by
      funext x h
      exact hRc (x h)
    exact (congrArg (fun g : Path Circle → Path Circle => (rotationLaw a).map g) hid).trans
      (ProbabilityMeasure.toMeasure_injective Measure.map_id)
  exact outside a ha (hrec ▸ hm)

end

end ArithmeticShiftLaws.RotationExclusion

theorem _root_.«ArithmeticShiftLaws».«RotationExclusion».«exclusion» : _root_.«ArithmeticShiftLaws».«RotationExclusionSpec».«exclusionStatement» :=
  @_root_.«ArithmeticShiftLaws».«RotationExclusion».«exclusion_conditional» (@_root_.«ArithmeticShiftLaws».«IrrationalComponents».«outsideModel».{0})
