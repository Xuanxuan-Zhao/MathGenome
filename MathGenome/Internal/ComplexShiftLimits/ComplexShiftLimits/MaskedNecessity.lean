import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskedNecessity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointMasked
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralRadius
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointNecessity
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace ComplexShiftLimits.MaskedNecessity

open ShiftSpec ResidueSpec NoiseSpec PowerCorrectionSpec GeneralModulusSpec
open JointMaskedSpec JointModelSpec MaskedNecessitySpec
open ShiftLimits.ProcessSpec (shiftedRow)
open private probability_map_comp prefix_initial_tendsto from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private canonical_phase_apply residueObservation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus

noncomputable section

set_option synthInstance.maxSize 512

private theorem componentLimit {s : ℕ} (f : Fin s → Positive → ℂ)
    {N : ℕ → Positive} {X : ProcessLaw (Fin s → ℂ)}
    (h : IsOrdinaryShiftLimitAlong (fun n j => f j n) N X) (j : Fin s) :
    IsOrdinaryShiftLimitAlong (f j) N (processMarginal j X) := by
  have hc : Continuous (componentPath j : Path (Fin s → ℂ) → Path ℂ) :=
    continuous_pi fun i => (continuous_apply j).comp (continuous_apply i)
  refine ⟨h.1, ?_⟩
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 hc
  have heq (n : ℕ) :
      componentPath j (shiftedRow (extend (fun m i => f i m)) n) =
        shiftedRow (extend (f j)) n := by
    funext i
    simp only [ShiftLimits.ProcessSpec.componentPath, shiftedRow, ShiftSpec.extend]
    split <;> rfl
  change Tendsto (fun i => (uniformPrefix (N i)).map (shiftedRow (extend (f j))))
    atTop (𝓝 (X.map (componentPath j)))
  simpa only [ShiftLimits.ProcessSpec.empiricalLaw, probability_map_comp _
    (measurable_of_countable _) hc.measurable, Function.comp_def, heq] using hmap

private theorem tendstoCutoffs {N : ℕ → Positive}
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop) : Tendsto N atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  exact (tendsto_atTop.mp hN (b : ℕ)).mono fun _ hi => hi

private theorem canonicalAgrees (f : Positive → ℂ) : PhaseAgrees f (canonicalPhase f) :=
  fun p _ => canonical_phase_apply f p

private theorem completeCorrection (f : Positive → ℂ) (hf : f 1 = 1)
    (hm : IsCompletelyMultiplicative f) : IsCompletePowerCorrection (canonicalCorrection f) := by
  have hpow (m : Positive) (n : ℕ) : f (m ^ n) = f m ^ n := by
    induction n with
    | zero => simpa using hf
    | succ n ih => rw [pow_succ, hm, ih, pow_succ]
  intro p ν
  let q : Positive := ⟨p.val, p.property.pos⟩
  let a := canonicalLogWeight f p
  let g : ℂ := canonicalPhase f p.val
  change f (q ^ ν) / ((Real.exp ((ν : ℝ) * a) : ℂ) * g ^ ν) =
    (f (q ^ (1 : ℕ)) / ((Real.exp (((1 : ℕ) : ℝ) * a) : ℂ) * g ^ (1 : ℕ))) ^ ν
  rw [hpow, pow_one q, Nat.cast_one, one_mul, pow_one g, Real.exp_nat_mul, Complex.ofReal_pow,
    ← mul_pow, ← div_pow]

private theorem coordinateData (f : Positive → ℂ) (N : ℕ → Positive) (μ : ProcessLaw ℂ)
    (hm : IsMultiplicative f) (h : IsOrdinaryShiftLimitAlong f N μ)
    (hnz : μ ≠ BadPrimesSpec.zeroLaw) :
    ∃ a : JointMaskCoordinate,
      (f 1 = 1 ∧ admissibleModulus f) ∧ IsAdmissibleJointMaskCoordinate a ∧
      a.bad = badPrimes f ∧ a.logWeight = canonicalLogWeight f ∧
      a.correction = canonicalCorrection f ∧
      Tendsto (fun i => correctionCentre (canonicalLogWeight f) (N i))
        atTop (𝓝 a.drift) ∧
      (IsCompletelyMultiplicative f → IsCompletePowerCorrection a.correction) ∧
      Tendsto (fun i => (uniformPrefix (N i)).map fun n : ℕ =>
        ((n : ProfiniteInt), integerObservation f a.correction a.logWeight (N i) n))
        atTop (𝓝 (ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ :
          ProbabilityMeasure ProfiniteInt) fun z =>
            (z, residueObservation a.correction a.logWeight z))) := by
  obtain ⟨hf, hr⟩ := GeneralRadius.admissibility f N μ hm h hnz
  obtain ⟨ell, hell, _⟩ := GeneralRadius.finiteDrift f N μ hm h hnz
  refine ⟨⟨badPrimes f, canonicalLogWeight f, canonicalCorrection f, ell⟩, ⟨hf, hr⟩,
    ⟨hr.1, ?_, canonicalLogWeightBad f, canonicalCorrectionConditions f hf⟩,
    rfl, rfl, rfl, hell, completeCorrection f hf, ?_⟩
  · have hgood (p : {p : Nat.Primes // p ∉ badPrimes f}) :
        canonicalLogWeight f p.val = Real.log ‖f ⟨p.val.val, p.val.property.pos⟩‖ :=
      ite_eq_right p.property
    simpa only [hgood] using hr.2
  · exact (GeneralRadius.fullLimit f (canonicalPhase f) hf hm hr
      (canonicalAgrees f)).comp (tendstoCutoffs h.1)

private theorem jointCentreLimit {k b l : ℕ} (d : JointMaskedModelData k b l)
    {N : ℕ → Positive}
    (hr : ∀ j, Tendsto (fun i => correctionCentre (d.coordinate j).logWeight (N i))
      atTop (𝓝 (d.coordinate j).drift))
    (hp : Tendsto (fun i => jointFixedCentre d.phase (N i)) atTop (𝓝 d.phase.η)) :
    Tendsto (fun i => jointMaskedCentre d (N i)) atTop
      (𝓝 ((fun j => (d.coordinate j).drift), d.phase.η)) :=
  (tendsto_pi_nhds.mpr hr).prodMk_nhds hp

private theorem restoreContinuous {s k : ℕ} {X : ProcessLaw (Fin s → ℂ)}
    (e : Fin k ≃ Retained X) : Continuous (restoreMaskedWord e) := by
  refine continuous_pi fun h => continuous_pi fun j => ?_
  classical
  by_cases hj : processMarginal j X ≠ BadPrimesSpec.zeroLaw
  · simpa only [restoreMaskedWord, Set.mem_ofPred_eq, dite_eq_left hj, Function.comp_def] using
      (continuous_apply (e.symm ⟨j, hj⟩)).comp
        (continuous_apply h : Continuous (fun w : Path (Fin k → ℂ) => w h))
  · simpa only [restoreMaskedWord, Set.mem_ofPred_eq, dite_eq_right hj] using
      (continuous_const : Continuous (fun _ : Path (Fin k → ℂ) => (0 : ℂ)))

private theorem weakMapOfAEContinuous {A B : Type} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] [HasOuterApproxClosed A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [PseudoMetrizableSpace B]
    {μ : ProbabilityMeasure A} {μs : ℕ → ProbabilityMeasure A}
    (h : Tendsto μs atTop (𝓝 μ)) {F : A → B} (hF : Measurable F)
    (hc : ∀ᵐ x ∂(μ : Measure A), ContinuousAt F x) :
    Tendsto (fun i => (μs i).map F) atTop (𝓝 (μ.map F)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro S hS
  simp only [ProbabilityMeasure.map_apply' _ hF.aemeasurable hS.measurableSet]
  have hle : ∀ᵐ x ∂(μ : Measure A), x ∈ closure (F ⁻¹' S) → x ∈ F ⁻¹' S := by
    filter_upwards [hc] with x hx hm
    let T : Set A := F ⁻¹' S
    have : NeBot (𝓝[T] x) := mem_closure_iff_nhdsWithin_neBot.mp hm
    have ht : Tendsto F (𝓝[T] x) (𝓝 (F x)) := hx.tendsto.mono_left nhdsWithin_le_nhds
    have he : ∀ᶠ a in 𝓝[T] x, F a ∈ S := self_mem_nhdsWithin
    exact hS.mem_of_tendsto ht he
  calc
    _ ≤ limsup (fun i => (μs i : Measure A) (closure (F ⁻¹' S))) atTop :=
      limsup_le_limsup (Eventually.of_forall fun _ => measure_mono subset_closure)
        (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ (μ : Measure A) (closure (F ⁻¹' S)) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure
    _ ≤ _ := measure_mono_ae hle

private theorem adjoinObservationVector (k : ℕ) :
    ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (f : Fin k → Positive → ℂ),
    (∀ j, f j 1 = 1 ∧ IsMultiplicative (f j) ∧ admissibleModulus (f j)) →
    Tendsto (fun i => (N i : ℕ)) atTop atTop →
    Tendsto (fun i => (uniformPrefix (N i)).map fun n : ℕ => (x i n, (n : ProfiniteInt)))
      atTop (𝓝 μ) →
    Tendsto (fun i => (uniformPrefix (N i)).map fun n : ℕ =>
      ((x i n, (n : ProfiniteInt)), fun j =>
        integerObservation (f j) (canonicalCorrection (f j)) (canonicalLogWeight (f j)) (N i) n))
      atTop (𝓝 (μ.map fun y => (y, fun j =>
        residueObservation (canonicalCorrection (f j)) (canonicalLogWeight (f j)) y.2))) := by
  induction k with
  | zero =>
    intro A _ _ _ _ N x μ f hf hN hx
    let F (y : A × ProfiniteInt) : (A × ProfiniteInt) × (Fin 0 → Path Alphabet) :=
      (y, fun j => j.elim0)
    have hF : Continuous F := continuous_id.prodMk continuous_const
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx hF
    simp_rw [probability_map_comp _ (measurable_of_countable _) hF.measurable] at hh
    have hrow (i n : ℕ) : F (x i n, (n : ProfiniteInt)) =
        ((x i n, (n : ProfiniteInt)), fun j : Fin 0 =>
          integerObservation (f j) (canonicalCorrection (f j)) (canonicalLogWeight (f j))
            (N i) n) := Prod.ext rfl (Subsingleton.elim _ _)
    have hlim (y : A × ProfiniteInt) : F y = (y, fun j : Fin 0 =>
        residueObservation (canonicalCorrection (f j)) (canonicalLogWeight (f j)) y.2) :=
      Prod.ext rfl (Subsingleton.elim _ _)
    rw [← show F = _ from funext hlim]
    simpa only [Function.comp_def, hrow] using hh
  | succ k ih =>
    intro A _ _ _ _ N x μ f hf hN hx
    let P := A × ProfiniteInt
    let Q := Fin k → Path Alphabet
    let I (i n : ℕ) (j : Fin (k + 1)) :=
      integerObservation (f j) (canonicalCorrection (f j)) (canonicalLogWeight (f j)) (N i) n
    let R (z : ProfiniteInt) (j : Fin (k + 1)) :=
      residueObservation (canonicalCorrection (f j)) (canonicalLogWeight (f j)) z
    let base (y : P) : (A × Q) × ProfiniteInt := ((y.1, fun j => R y.2 j.succ), y.2)
    let reorder (y : P × Q) : (A × Q) × ProfiniteInt := ((y.1.1, y.2), y.1.2)
    have hR (j) : Measurable (fun z => R z j) := residueObservation_measurable _ _
    have hbase : Measurable (fun y : P => (y, fun j : Fin k => R y.2 j.succ)) :=
      measurable_id.prodMk (Measurable.of_eval fun j => (hR j.succ).comp measurable_snd)
    have hflip : Continuous reorder :=
      (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
    have ht := ih N x μ (fun j => f j.succ) (fun j => hf j.succ) hN hx
    have hstep := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hflip
    simp_rw [probability_map_comp _ (measurable_of_countable _) hflip.measurable] at hstep
    rw [probability_map_comp _ hbase hflip.measurable] at hstep
    change Tendsto (fun i => (uniformPrefix (N i)).map fun n : ℕ =>
      ((x i n, fun j : Fin k => I i n j.succ), (n : ProfiniteInt)))
      atTop (𝓝 (μ.map base)) at hstep
    obtain ⟨hf₁, hmul, ha⟩ := hf 0
    have hhead := GeneralRadius.adjoin N (fun i n => (x i n, fun j : Fin k => I i n j.succ))
      (μ.map base) (f 0) (canonicalPhase (f 0)) hf₁ hmul ha (canonicalAgrees _) hN hstep
    change Tendsto (fun i => (uniformPrefix (N i)).map fun n : ℕ =>
      (((x i n, fun j : Fin k => I i n j.succ), (n : ProfiniteInt)), I i n 0))
      atTop (𝓝 ((μ.map base).map fun y => (y, R y.2 0))) at hhead
    let merge (y : ((A × Q) × ProfiniteInt) × Path Alphabet) :
        P × (Fin (k + 1) → Path Alphabet) := ((y.1.1.1, y.1.2), Fin.cons y.2 y.1.1.2)
    have hmerge : Continuous merge := by
      refine (continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk (continuous_pi fun j => ?_)
      refine Fin.cases ?_ (fun i => ?_) j
      · exact continuous_snd
      · exact (continuous_apply i).comp continuous_fst.fst.snd
    have hall := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hhead hmerge
    simp_rw [probability_map_comp _ (measurable_of_countable _) hmerge.measurable] at hall
    have hadd : Measurable (fun y : (A × Q) × ProfiniteInt => (y, R y.2 0)) :=
      measurable_id.prodMk ((hR 0).comp measurable_snd)
    have hb : Measurable base := hflip.measurable.comp hbase
    rw [probability_map_comp _ hadd hmerge.measurable,
      probability_map_comp _ hb (hmerge.measurable.comp hadd)] at hall
    have hcons (v : Fin (k + 1) → Path Alphabet) : Fin.cons (v 0) (fun j => v j.succ) = v := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp
    simpa only [merge, base, Function.comp_def, hcons] using hall


/-- The frozen phase theorem supplies a joint marked limit for the canonical
phase extensions. The same subsequence supports all correction observations. -/
theorem phaseAndObservationExtraction
    (phaseNecessity : JointNecessitySpec.jointNecessityStatement)
    {k : ℕ} (f : Fin k → Positive → ℂ) (N : ℕ → Positive)
    (hf : ∀ j, f j 1 = 1 ∧ IsMultiplicative (f j) ∧ admissibleModulus (f j))
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop) :
    ∃ (σ : ℕ → ℕ) (b l : ℕ) (a : JointModelData k b l),
      StrictMono σ ∧ IsAdmissibleJointModel a ∧
      Tendsto (fun i => jointFixedCentre a (N (σ i))) atTop (𝓝 a.η) ∧
      IsMarkedShiftLimitAlong
        (fun _ => jointRow (fun j n => canonicalPhase (f j) (n : ℕ))) (N ∘ σ)
        (jointModelMarkedLaw a) ∧
      Tendsto (fun i => (uniformPrefix (N (σ i))).map fun n : ℕ =>
        (((n : ProfiniteInt), (n : ℝ) / ((N (σ i) : ℕ) : ℝ),
          shiftedRow (jointRow (fun j m => canonicalPhase (f j) (m : ℕ))) n),
          fun j => integerObservation (f j) (canonicalCorrection (f j))
            (canonicalLogWeight (f j)) (N (σ i)) n))
        atTop (𝓝 ((jointModelMarkedLaw a).map fun x =>
          (x, fun j => residueObservation (canonicalCorrection (f j))
            (canonicalLogWeight (f j)) x.1))) := by
  let g := fun j => canonicalPhase (f j)
  let row := jointRow (fun j n => g j (n : ℕ))
  obtain ⟨ν, τ, hτ, hν⟩ := CompactSpace.tendsto_subseq (fun i => empiricalLaw row (N i))
  have hg : IsOrdinaryShiftLimitAlong (fun n j => g j (n : ℕ)) (N ∘ τ) ν := by
    refine ⟨hN.comp hτ.tendsto_atTop, ?_⟩
    change Tendsto (fun i => empiricalLaw (extend (fun n j => g j (n : ℕ))) (N (τ i)))
      atTop (𝓝 ν)
    have hr : row = extend (fun n j => g j (n : ℕ)) := jointExtension _
    simpa only [Function.comp_def, hr] using hν
  obtain ⟨ψ, b, l, a, hψ, _, ha, _, _, hcentre, hphase⟩ := phaseNecessity g (N ∘ τ) ν hg
  let σ := τ ∘ ψ
  refine ⟨σ, b, l, a, hτ.comp hψ, ha, hcentre, hphase, ?_⟩
  let A := ℝ × Path (Torus k)
  let move (x : ProfiniteInt × A) : A × ProfiniteInt := x.swap
  have hmove : Continuous move := continuous_snd.prodMk continuous_fst
  let v (i n : ℕ) : A := ((n : ℝ) / ((N (σ i) : ℕ) : ℝ), shiftedRow row n)
  let μ := jointModelMarkedLaw a
  have hs := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hphase.2 hmove
  change Tendsto (fun i => ((uniformPrefix (N (σ i))).map fun n : ℕ =>
      ((n : ProfiniteInt), v i n)).map move) atTop (𝓝 (μ.map move)) at hs
  simp_rw [probability_map_comp _ (measurable_of_countable _) hmove.measurable] at hs
  change Tendsto (fun i => (uniformPrefix (N (σ i))).map fun n : ℕ =>
      (v i n, (n : ProfiniteInt))) atTop (𝓝 (μ.map move)) at hs
  have hx := adjoinObservationVector k (N ∘ σ) v (μ.map move) f hf hphase.1 hs
  let moveBack (x : (A × ProfiniteInt) × (Fin k → Path Alphabet)) :
      (ProfiniteInt × A) × (Fin k → Path Alphabet) := (x.1.swap, x.2)
  have hmoveBack : Continuous moveBack :=
    (continuous_fst.snd.prodMk continuous_fst.fst).prodMk continuous_snd
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx hmoveBack
  simp_rw [probability_map_comp _ (measurable_of_countable _) hmoveBack.measurable] at hh
  have hres : Measurable (fun y : A × ProfiniteInt =>
      (y, fun j => residueObservation (canonicalCorrection (f j))
        (canonicalLogWeight (f j)) y.2)) :=
    measurable_id.prodMk (Measurable.of_eval fun j =>
      (residueObservation_measurable _ _).comp measurable_snd)
  rw [probability_map_comp _ hres hmoveBack.measurable,
    probability_map_comp _ hmove.measurable (hmoveBack.measurable.comp hres)] at hh
  exact hh


private theorem discardedCoordinatesZero {s : ℕ} (X : ProcessLaw (Fin s → ℂ)) :
    ∀ᵐ w ∂(X : Measure (Path (Fin s → ℂ))), ∀ j : Fin s,
      processMarginal j X = BadPrimesSpec.zeroLaw → componentPath j w = (0 : Path ℂ) := by
  rw [ae_all_iff]
  intro j
  by_cases hj : processMarginal j X = BadPrimesSpec.zeroLaw
  · have hmeas : Measurable (componentPath j : Path (Fin s → ℂ) → Path ℂ) :=
      (continuous_pi fun h => (continuous_apply j).comp (continuous_apply h)).measurable
    have hsingleton : MeasurableSet {w : Path ℂ | w = 0} := measurableSet_singleton _
    have h := (ae_map_iff hmeas.aemeasurable hsingleton).mp (by
      change ∀ᵐ w ∂(processMarginal j X : Measure (Path ℂ)), w = 0
      rw [hj]
      simp [BadPrimesSpec.zeroLaw])
    exact h.mono fun _ hw _ => hw
  · exact Eventually.of_forall fun _ he => False.elim (hj he)

open private arithmeticRadius primeRadius arithmeticRadius_pos from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus

private theorem correctionFactorization (f : Positive → ℂ) (hf : f 1 = 1)
    (hm : IsMultiplicative f) (m : Positive) :
    f m = extendPrimePowers (canonicalCorrection f) m *
      (arithmeticRadius (canonicalLogWeight f) m : ℂ) * (canonicalPhase f m.val : ℂ) := by
  conv_lhs => rw [primePowerReconstruction f hf hm]
  have hphase : (canonicalPhase f m.val : ℂ) =
      (↑(m.val.factorization.prod (fun p v =>
        (if hp : 0 < p then canonicalPrimePhase f ⟨p, hp⟩ else (1 : Circle)) ^ v)) : ℂ) := rfl
  rw [hphase]
  simp only [ComplexShiftLimits.extendPrimePowers, PowerCorrectionSpec.extendPrimePowers,
    arithmeticRadius, Finsupp.prod, Complex.ofReal_prod]
  let v (p : ℕ) : Circle :=
    (if hp : 0 < p then canonicalPrimePhase f ⟨p, hp⟩ else 1) ^ m.val.factorization p
  have hcoe : (↑(∏ p ∈ m.val.factorization.support, v p) : ℂ) =
      ∏ p ∈ m.val.factorization.support, (v p : ℂ) :=
    map_prod Circle.coeHom _ _
  rw [hcoe, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  simp only [v, dite_eq_left hprime, primeRadius, Circle.coe_pow,
    PowerCorrectionSpec.radialPhasePower, dite_eq_left hprime.pos]
  have hpval : (PowerCorrectionSpec.canonicalPhase f p : ℂ) =
      (canonicalPrimePhase f ⟨p, hprime.pos⟩ : ℂ) :=
    congrArg (fun u : Circle => (u : ℂ)) (canonical_phase_apply f ⟨p, hprime⟩)
  rw [hpval]
  ring

private def restoreLetter (d : ℝ) (w : Alphabet) (y : Circle) : ℂ :=
  (Real.exp d : ℂ) * ((w.2.1 : ℂ) * (w.1 / (‖w.1‖ : ℂ))) * (y : ℂ)

private theorem restoreLetter_measurable :
    Measurable (fun x : ℝ × Alphabet × Circle => restoreLetter x.1 x.2.1 x.2.2) := by
  unfold restoreLetter
  fun_prop

private theorem restoreLetter_continuousAt (d : ℝ) (w : Alphabet) (y : Circle)
    (hz : w.1 = 0 → w.2.1 = 0) :
    ContinuousAt (fun x : ℝ × Alphabet × Circle => restoreLetter x.1 x.2.1 x.2.2)
      (d, w, y) := by
  by_cases h : w.1 = 0
  · have hw := hz h
    unfold restoreLetter
    refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) continuous_snd.snd.subtype_val.continuousAt
    · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).continuousAt
    · change Tendsto (fun x : ℝ × Alphabet × Circle =>
         (x.2.1.2.1 : ℂ) * (x.2.1.1 / (‖x.2.1.1‖ : ℂ))) (𝓝 (d, w, y))
         (𝓝 ((w.2.1 : ℂ) * (w.1 / (‖w.1‖ : ℂ))))
      rw [hw, Complex.ofReal_zero, zero_mul]
      refine squeeze_zero_norm (a := fun x => |x.2.1.2.1|) (fun x => ?_) ?_
      · rw [norm_mul, Complex.norm_real, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _)]
        by_cases hx : x.2.1.1 = 0
        · simp [hx]
        · simp [div_self (norm_ne_zero_iff.mpr hx)]
      · simpa [hw] using
          ((continuous_snd.fst.snd.fst :
            Continuous (fun x : ℝ × Alphabet × Circle => x.2.1.2.1)).abs.tendsto (d, w, y))
  · unfold restoreLetter
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)).continuousAt.mul
      ((Complex.continuous_ofReal.comp continuous_snd.fst.snd.fst).continuousAt.mul
        (continuous_snd.fst.fst.continuousAt.div
          (Complex.continuous_ofReal.comp continuous_snd.fst.fst.norm).continuousAt
          (by change (‖w.1‖ : ℂ) ≠ 0; exact_mod_cast (norm_ne_zero_iff.mpr h))))).mul
        continuous_snd.snd.subtype_val.continuousAt

private theorem restoreResidueLetter (a : Nat.Primes → ℝ) (J : PrimePowerTable)
    (d : ℝ) (z : ProfiniteInt) (h : ℤ) (y : Circle) :
    restoreLetter d (residueObservation J a z h) y =
      correctionMultiplier a J d (translate h z) * (y : ℂ) := by
  let c := residueCorrection J (translate h z)
  let r := RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights a) (translate h z)
  change (Real.exp d : ℂ) * ((↑(‖c‖ * r) : ℂ) * (c / (‖c‖ : ℂ))) * (y : ℂ) =
    (c * (Real.exp d : ℂ) * (r : ℂ)) * (y : ℂ)
  by_cases hc : c = 0
  · simp [hc]
  · rw [Complex.ofReal_mul]
    field_simp [show (‖c‖ : ℂ) ≠ 0 by exact_mod_cast (norm_ne_zero_iff.mpr hc)]


private theorem restoreArithmeticLetter (f : Positive → ℂ) (hf : f 1 = 1)
    (hm : IsMultiplicative f) (N : Positive) (n : ℕ) (h : ℤ) (hh : 0 < (n : ℤ) + h) :
    restoreLetter (correctionCentre (canonicalLogWeight f) N)
      (integerObservation f (canonicalCorrection f) (canonicalLogWeight f) N n h)
      (extend (fun m : Positive => canonicalPhase f m.val) ((n : ℤ) + h)) =
      extend f ((n : ℤ) + h) := by
  let m : Positive := ⟨((n : ℤ) + h).toNat, by omega⟩
  let c := extendPrimePowers (canonicalCorrection f) m
  let r := arithmeticRadius (canonicalLogWeight f) m
  let g : ℂ := canonicalPhase f m.val
  let d := correctionCentre (canonicalLogWeight f) N
  have hfac : f m = c * (r : ℂ) * g := correctionFactorization f hf hm m
  have hr : 0 < r := arithmeticRadius_pos _ _
  have hg : ‖g‖ = 1 := Circle.norm_coe _
  have hnorm : ‖f m‖ = ‖c‖ * r := by
    rw [hfac, norm_mul, norm_mul, hg, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  simp only [restoreLetter, integerObservation, CorrectionLimitSpec.shiftedCorrection,
    ShiftSpec.extend, dite_eq_left hh]
  change (Real.exp d : ℂ) * ((↑(Real.exp (-d) * ‖f m‖) : ℂ) * (c / (‖c‖ : ℂ))) * g = f m
  rw [hnorm, hfac, Complex.ofReal_mul, Complex.ofReal_mul]
  have hd : (Real.exp d : ℂ) * (Real.exp (-d) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  by_cases hc : c = 0
  · simp [hc]
  · have hc' : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hc)
    calc
      _ = ((Real.exp d : ℂ) * (Real.exp (-d) : ℂ)) *
          ((‖c‖ : ℂ) * (c / (‖c‖ : ℂ))) * (r : ℂ) * g := by ring
      _ = _ := by rw [hd, one_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hc']


private theorem admissibleOnCutoffs {k b l : ℕ} (d : JointMaskedModelData k b l)
    {N : ℕ → Positive} (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (ha : ∀ j, IsAdmissibleJointMaskCoordinate (d.coordinate j))
    (hphase : IsAdmissibleJointModel d.phase)
    (hr : ∀ j, Tendsto (fun i => correctionCentre (d.coordinate j).logWeight (N i))
      atTop (𝓝 (d.coordinate j).drift))
    (hc : Tendsto (fun i => jointFixedCentre d.phase (N i)) atTop (𝓝 d.phase.η)) :
    IsAdmissibleJointMaskedModel d :=
  ⟨ha, hphase, N, hN, jointCentreLimit d hr hc⟩

/-- Tightness of the two convergent marginals gives a subsequential joint limit. -/
private theorem jointSubsequence {A B : Type}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [PolishSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [PolishSpace B]
    (ν : ℕ → ProbabilityMeasure (A × B)) {a : ProbabilityMeasure A} {b : ProbabilityMeasure B}
    (ha : Tendsto (fun i => (ν i).map Prod.fst) atTop (𝓝 a))
    (hb : Tendsto (fun i => (ν i).map Prod.snd) atTop (𝓝 b)) :
    ∃ (τ : ℕ → ℕ) (μ : ProbabilityMeasure (A × B)),
      StrictMono τ ∧ Tendsto (ν ∘ τ) atTop (𝓝 μ) ∧
      μ.map Prod.fst = a ∧ μ.map Prod.snd = b := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  let := TopologicalSpace.upgradeIsCompletelyMetrizable B
  have hA := isTightMeasureSet_of_isCompact_closure ha.isCompact_insert_range.closure
  have hB := isTightMeasureSet_of_isCompact_closure hb.isCompact_insert_range.closure
  have ht : IsTightMeasureSet {((p : ProbabilityMeasure (A × B)) : Measure (A × B)) | p ∈ range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hKa⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hA
      (ε / 2) (ENNReal.div_pos_iff.mpr ⟨hε.ne', by simp⟩)
    obtain ⟨L, hL, hLb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hB
      (ε / 2) (ENNReal.div_pos_iff.mpr ⟨hε.ne', by simp⟩)
    refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hcompl : (K ×ˢ L)ᶜ = Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ := by
      ext x
      simp [imp_iff_not_or]
    rw [hcompl]
    refine (measure_union_le _ _).trans ?_
    rw [← Measure.map_apply continuous_fst.measurable hK.isClosed.measurableSet.compl,
      ← Measure.map_apply continuous_snd.measurable hL.isClosed.measurableSet.compl]
    exact (add_le_add
      (hKa _ ⟨_, mem_insert_of_mem _ (mem_range_self i), rfl⟩)
      (hLb _ ⟨_, mem_insert_of_mem _ (mem_range_self i), rfl⟩)).trans_eq (ENNReal.add_halves ε)
  obtain ⟨μ, _, τ, hτ, hμ⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
    (fun i => subset_closure (mem_range_self i))
  refine ⟨τ, μ, hτ, hμ, ?_, ?_⟩
  · exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_fst)
      (ha.comp hτ.tendsto_atTop)
  · exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_snd)
      (hb.comp hτ.tendsto_atTop)

private theorem adjoinDeterministic {A B : Type}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [PolishSpace A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [PolishSpace B]
    {q : ℕ → ProbabilityMeasure B} {μ : ProbabilityMeasure B} {u : ℕ → A} {a : A}
    (hq : Tendsto q atTop (𝓝 μ)) (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun i => (q i).map (Prod.mk (u i))) atTop (𝓝 (μ.map (Prod.mk a))) := by
  have hprod (x : A) (p : ProbabilityMeasure B) :
      (diracProba x).prod p = p.map (Prod.mk x) := Subtype.ext (Measure.dirac_prod x)
  have ht := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp hu).prodMk_nhds hq)
  change Tendsto (fun i => (diracProba (u i)).prod (q i)) atTop (𝓝 ((diracProba a).prod μ)) at ht
  simpa only [hprod] using ht


/-- A fixed initial segment of each prefix has vanishing mass. -/
private theorem aeEqOfPrefix {A E : Type}
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [PolishSpace A]
    [TopologicalSpace E] [T2Space E]
    {N : ℕ → Positive} {row : ℕ → ℕ → A} {μ : ProbabilityMeasure A}
    (hN : Tendsto (fun i => (N i : ℕ)) atTop atTop)
    (hμ : Tendsto (fun i => (uniformPrefix (N i)).map (row i)) atTop (𝓝 μ))
    {F G : A → E} (hF : Continuous F) (hG : Continuous G)
    (B : ℕ) (heq : ∀ i n, B < n → F (row i n) = G (row i n)) :
    F =ᵐ[(μ : Measure A)] G := by
  let U := {x | F x ≠ G x}
  have hU : IsOpen U := (isClosed_eq hF hG).isOpen_compl
  rw [EventuallyEq, ae_iff]
  change (μ : Measure A) U = 0
  apply le_antisymm _ bot_le
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hU).trans ?_
  have ht := prefix_initial_tendsto N hN B
  change _ ≤ (0 : ENNReal)
  rw [← ht.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
    (by isBoundedDefault) (by isBoundedDefault)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _) hU.measurableSet]
  apply measure_mono
  intro n hn
  exact le_of_not_gt (fun h => hn (heq i n h))

private abbrev PhaseObservation (k : ℕ) :=
  (ProfiniteInt × ℝ × Path (Torus k)) × (Fin k → Path Alphabet)

private def restorePhaseObservation {s k : ℕ}
    (x : (Fin k → ℝ) × PhaseObservation k × Path (Fin s → ℂ)) :
    (ProfiniteInt × ℝ × Path (Fin k → ℂ)) × Path (Fin s → ℂ) :=
  ((x.2.1.1.1, x.2.1.1.2.1, fun h j =>
    restoreLetter (x.1 j) (x.2.1.2 j h) (x.2.1.1.2.2 h j)), x.2.2)

private theorem restorePhaseObservation_measurable (s k : ℕ) :
    Measurable (restorePhaseObservation (s := s) (k := k)) := by
  refine (measurable_snd.fst.fst.fst.prodMk
    (measurable_snd.fst.fst.snd.fst.prodMk
      (Measurable.of_eval fun h => Measurable.of_eval fun j => ?_))).prodMk measurable_snd.snd
  refine restoreLetter_measurable.comp
    (f := fun x : (Fin k → ℝ) × PhaseObservation k × Path (Fin s → ℂ) =>
      (x.1 j, x.2.1.2 j h, x.2.1.1.2.2 h j)) ?_
  exact (measurable_pi_apply j |>.comp measurable_fst).prodMk
    (((measurable_pi_apply h).comp ((measurable_pi_apply j).comp measurable_snd.fst.snd)).prodMk
      ((measurable_pi_apply j).comp ((measurable_pi_apply h).comp measurable_snd.fst.fst.snd.snd)))

private theorem restorePhaseObservation_continuousAt {s k : ℕ}
    (x : (Fin k → ℝ) × PhaseObservation k × Path (Fin s → ℂ))
    (hx : ∀ h j, (x.2.1.2 j h).1 = 0 → (x.2.1.2 j h).2.1 = 0) :
    ContinuousAt restorePhaseObservation x := by
  refine (continuous_snd.fst.fst.fst.continuousAt.prodMk
    (continuous_snd.fst.fst.snd.fst.continuousAt.prodMk
      (continuousAt_pi.mpr fun h => continuousAt_pi.mpr fun j => ?_))).prodMk
    continuous_snd.snd.continuousAt
  let T (y : (Fin k → ℝ) × PhaseObservation k × Path (Fin s → ℂ)) : ℝ × Alphabet × Circle :=
    (y.1 j, y.2.1.2 j h, y.2.1.1.2.2 h j)
  have hT : Continuous T := by
    unfold T
    fun_prop
  exact (restoreLetter_continuousAt (x.1 j) _ (x.2.1.1.2.2 h j) (hx h j)).comp
    (f := T) hT.continuousAt

private theorem restoreMarkedExtraction {s k b l : ℕ}
    (f : Fin s → Positive → ℂ) {X : ProcessLaw (Fin s → ℂ)}
    (e : Fin k ≃ Retained X) (d : JointMaskedModelData k b l)
    (N : ℕ → Positive) (hX : IsOrdinaryShiftLimitAlong (fun n j => f j n) N X)
    (hf : ∀ j, f (e j).val 1 = 1 ∧ IsMultiplicative (f (e j).val))
    (hJ : ∀ j, (d.coordinate j).correction = canonicalCorrection (f (e j).val))
    (ha : ∀ j, (d.coordinate j).logWeight = canonicalLogWeight (f (e j).val))
    (hd : ∀ j, Tendsto (fun i => correctionCentre (d.coordinate j).logWeight (N i))
      atTop (𝓝 (d.coordinate j).drift))
    (hobs : Tendsto (fun i => (uniformPrefix (N i)).map fun n : ℕ =>
      (((n : ProfiniteInt), (n : ℝ) / ((N i : ℕ) : ℝ),
        shiftedRow (jointRow (fun j m => canonicalPhase (f (e j).val) (m : ℕ))) n),
        fun j => integerObservation (f (e j).val) (d.coordinate j).correction
          (d.coordinate j).logWeight (N i) n))
      atTop (𝓝 ((jointModelMarkedLaw d.phase).map fun x =>
        (x, fun j => residueObservation (d.coordinate j).correction
          (d.coordinate j).logWeight x.1)))) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      IsMarkedShiftLimitAlong (fun _ => jointRow f) (N ∘ τ)
        ((jointMaskedMarkedLaw d).map fun x => (x.1, x.2.1, restoreMaskedWord e x.2.2)) ∧
      (jointMaskedLaw d).map (restoreMaskedWord e) = X := by
  let P := ProfiniteInt × ℝ × Path (Torus k)
  let O := PhaseObservation k
  let V := Path (Fin s → ℂ)
  let W := ProfiniteInt × ℝ × Path (Fin k → ℂ)
  let g := fun j : Fin k => f (e j).val
  let row := jointRow (fun j n => canonicalPhase (g j) (n : ℕ))
  let obs (i n : ℕ) : O :=
    (((n : ProfiniteInt), (n : ℝ) / ((N i : ℕ) : ℝ), shiftedRow row n),
      fun j => integerObservation (g j) (d.coordinate j).correction (d.coordinate j).logWeight
        (N i) n)
  let orig (n : ℕ) : V := shiftedRow (jointRow f) n
  let liftObs (x : P) : O :=
    (x, fun j => residueObservation (d.coordinate j).correction (d.coordinate j).logWeight x.1)
  have hLift : Measurable liftObs := measurable_id.prodMk
    (Measurable.of_eval fun j => (residueObservation_measurable _ _).comp measurable_fst)
  let μ := jointModelMarkedLaw d.phase
  let q (i : ℕ) := (uniformPrefix (N i)).map (fun n => (obs i n, orig n))
  have hq₁ : Tendsto (fun i => (q i).map Prod.fst) atTop (𝓝 (μ.map liftObs)) := by
    simp only [q, probability_map_comp _ (measurable_of_countable _) measurable_fst]
    exact hobs
  have hq₂ : Tendsto (fun i => (q i).map Prod.snd) atTop (𝓝 X) := by
    simp only [q, probability_map_comp _ (measurable_of_countable _) measurable_snd]
    change Tendsto (fun i => empiricalLaw (jointRow f) (N i)) atTop (𝓝 X)
    have he : ShiftSpec.jointRow f = ShiftSpec.extend (fun n j => f j n) := jointExtension f
    simp only [he]
    exact hX.2
  -- Store the original path in the joint limit so its discarded coordinates are known.
  obtain ⟨τ, ν, hτ, hν, hν₁, hν₂⟩ := jointSubsequence q hq₁ hq₂
  let drift (i : ℕ) (j : Fin k) := correctionCentre (d.coordinate j).logWeight (N i)
  let ell (j : Fin k) := (d.coordinate j).drift
  have hDrift : Tendsto (drift ∘ τ) atTop (𝓝 ell) :=
    (tendsto_pi_nhds.mpr hd).comp hτ.tendsto_atTop
  have hWithDrift := adjoinDeterministic hν hDrift
  let F := restorePhaseObservation (s := s) (k := k)
  let pair (i n : ℕ) : W × V := F (drift (τ i), obs (τ i) n, orig n)
  let coupled := (ν.map (Prod.mk ell)).map F
  have hF : Measurable F := restorePhaseObservation_measurable s k
  let compatible (x : O) : Prop := ∀ (h : ℤ) (j : Fin k),
    (x.2 j h).1 = 0 → (x.2 j h).2.1 = 0
  have hCompatible : MeasurableSet {x | compatible x} := by
    unfold compatible
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun h => MeasurableSet.iInter fun j => ?_
    have hm : Measurable fun x : O => x.2 j h :=
      (measurable_pi_apply h).comp ((measurable_pi_apply j).comp measurable_snd)
    simpa only [imp_iff_not_or, Set.ofPred_or, Set.compl_def, Set.mem_ofPred_eq] using
      (measurableSet_eq_fun hm.fst (measurable_const (a := (0 : ℂ)))).compl.union
        (measurableSet_eq_fun hm.snd.fst (measurable_const (a := (0 : ℝ))))
  have good : ∀ᵐ y ∂(ν : Measure (O × V)), compatible y.1 := by
    refine (ae_map_iff measurable_fst.aemeasurable hCompatible).mp ?_
    change ∀ᵐ x ∂(ν.map Prod.fst : Measure O), compatible x
    rw [hν₁, ProbabilityMeasure.toMeasure_map]
    refine (ae_map_iff hLift.aemeasurable hCompatible).mpr (Eventually.of_forall fun x h j hz => ?_)
    change ‖residueCorrection (d.coordinate j).correction (translate h x.1)‖ *
      RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights (d.coordinate j).logWeight)
        (translate h x.1) = 0
    change residueCorrection (d.coordinate j).correction (translate h x.1) = 0 at hz
    rw [hz, norm_zero, zero_mul]
  have hCont : ∀ᵐ z ∂(ν.map (Prod.mk ell) : Measure _), ContinuousAt F z := by
    rw [ProbabilityMeasure.toMeasure_map]
    have hm : MeasurableSet {z : (Fin k → ℝ) × O × V | compatible z.2.1} :=
      measurable_snd.fst hCompatible
    exact ((ae_map_iff measurable_prodMk_left.aemeasurable hm).mpr good).mono
      fun z hz => restorePhaseObservation_continuousAt z hz
  have hPair : Tendsto (fun i => (uniformPrefix (N (τ i))).map (pair i)) atTop (𝓝 coupled) := by
    have ht := weakMapOfAEContinuous hWithDrift hF hCont
    simpa only [q, Function.comp_apply, probability_map_comp _ (measurable_of_countable _)
      measurable_prodMk_left, probability_map_comp _ (measurable_of_countable _) hF,
      Function.comp_def] using ht
  have hMasked : coupled.map Prod.fst = jointMaskedMarkedLaw d := by
    rw [probability_map_comp _ hF measurable_fst,
      probability_map_comp _ measurable_prodMk_left (measurable_fst.comp hF)]
    let G (y : O) : W := (F (ell, y, (0 : V))).1
    have hG : Measurable G :=
      (measurable_fst.comp hF).comp (measurable_const.prodMk
        (measurable_id.prodMk measurable_const))
    have hcomp : Prod.fst ∘ F ∘ Prod.mk ell = G ∘ (Prod.fst : O × V → O) := rfl
    change ν.map (Prod.fst ∘ F ∘ Prod.mk ell) = _
    rw [hcomp, ← probability_map_comp _ measurable_fst hG, hν₁,
      probability_map_comp _ hLift hG]
    refine congrArg (fun g => μ.map g) (funext fun x => ?_)
    refine Prod.ext rfl (Prod.ext rfl (funext fun h => funext fun j => ?_))
    exact restoreResidueLetter _ _ _ _ _ _
  have hOriginal : coupled.map Prod.snd = X := by
    rw [probability_map_comp _ hF measurable_snd,
      probability_map_comp _ measurable_prodMk_left (measurable_snd.comp hF)]
    exact hν₂
  -- For each fixed shift the arithmetic restoration holds off a fixed initial segment.
  have hRetained : ∀ᵐ x ∂(coupled : Measure (W × V)),
      ∀ (h : ℤ) (j : Fin k), x.1.2.2 h j = x.2 h (e j).val := by
    rw [ae_all_iff]
    intro h
    rw [ae_all_iff]
    intro j
    refine aeEqOfPrefix (hX.1.comp hτ.tendsto_atTop) hPair
      ((continuous_apply j).comp ((continuous_apply h).comp continuous_fst.snd.snd))
      ((continuous_apply (e j).val).comp ((continuous_apply h).comp continuous_snd))
      h.natAbs (fun i n hn => ?_)
    have hpos : 0 < (n : ℤ) + h := by omega
    change restoreLetter (drift (τ i) j) (obs (τ i) n |>.2 j h)
      (extend (fun m => canonicalPhase (g j) (m : ℕ)) ((n : ℤ) + h)) =
        extend (g j) ((n : ℤ) + h)
    simpa only [drift, obs, hJ j, ha j] using
      restoreArithmeticLetter (g j) (hf j).1 (hf j).2 (N (τ i)) n h hpos
  have hZero : ∀ᵐ x ∂(coupled : Measure (W × V)), ∀ j : Fin s,
      processMarginal j X = BadPrimesSpec.zeroLaw → componentPath j x.2 = 0 := by
    have hm : MeasurableSet {v : V | ∀ j : Fin s,
        processMarginal j X = BadPrimesSpec.zeroLaw → componentPath j v = 0} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun j => ?_
      by_cases hj : processMarginal j X = BadPrimesSpec.zeroLaw
      · simp only [hj, true_implies]
        exact measurableSet_eq_fun (Measurable.of_eval fun h =>
          (measurable_pi_apply j).comp (measurable_pi_apply h)) measurable_const
      · simp [hj]
    refine (ae_map_iff measurable_snd.aemeasurable hm).mp ?_
    change ∀ᵐ w ∂(coupled.map Prod.snd : Measure V), _
    rw [hOriginal]
    exact discardedCoordinatesZero X
  have hRestore : ∀ᵐ x ∂(coupled : Measure (W × V)), restoreMaskedWord e x.1.2.2 = x.2 := by
    filter_upwards [hRetained, hZero] with x hr hz
    funext h j
    by_cases hj : processMarginal j X ≠ BadPrimesSpec.zeroLaw
    · simpa only [restoreMaskedWord, Set.mem_ofPred_eq, dite_eq_left hj, e.apply_symm_apply] using
        hr h (e.symm ⟨j, hj⟩)
    · exact (dite_eq_right hj).trans (congrFun (hz j (not_not.mp hj)) h).symm
  let mark (x : W × V) := (x.1.1, x.1.2.1, x.2)
  let restore (x : W) := (x.1, x.2.1, restoreMaskedWord e x.2.2)
  have hmark : Continuous mark :=
    continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_snd)
  have hrestore : Continuous restore := continuous_fst.prodMk
    (continuous_snd.fst.prodMk ((restoreContinuous e).comp continuous_snd.snd))
  have heq : coupled.map mark = (jointMaskedMarkedLaw d).map restore := by
    rw [← hMasked, probability_map_comp _ measurable_fst hrestore.measurable]
    exact Subtype.ext (Measure.map_congr
      (hRestore.mono fun x hx => congrArg (fun w => (x.1.1, x.1.2.1, w)) hx.symm))
  refine ⟨τ, hτ, ⟨hX.1.comp hτ.tendsto_atTop, ?_⟩, ?_⟩
  · have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPair hmark
    simp only [probability_map_comp _ (measurable_of_countable _) hmark.measurable, heq] at ht
    exact ht
  · have hm := congrArg (fun (p : MarkedLaw (Fin s → ℂ)) => p.map (fun y => y.2.2)) heq
    change (coupled.map mark).map (fun y => y.2.2) =
      ((jointMaskedMarkedLaw d).map restore).map (fun y => y.2.2) at hm
    rw [probability_map_comp _ hmark.measurable measurable_snd.snd,
      probability_map_comp _ hrestore.measurable measurable_snd.snd] at hm
    change coupled.map Prod.snd =
      (jointMaskedMarkedLaw d).map (restoreMaskedWord e ∘ fun x => x.2.2) at hm
    rw [← probability_map_comp _ measurable_snd.snd (restoreContinuous e).measurable,
      hOriginal] at hm
    exact hm.symm


end
end ComplexShiftLimits.MaskedNecessity

namespace ComplexShiftLimits

open MaskedNecessity
open MaskedNecessitySpec ShiftSpec ResidueSpec NoiseSpec
open JointMaskedSpec JointModelSpec GeneralModulusSpec PowerCorrectionSpec
open Classical
open ShiftLimits.ProcessSpec (shiftedRow)

set_option synthInstance.maxSize 512 in
theorem maskedNecessity_conditional
    (phaseNecessity : JointNecessitySpec.jointNecessityStatement) :
    maskedNecessityStatement := by
  intro s f N X hm hX
  let k := Fintype.card (Retained X)
  let e : Fin k ≃ Retained X := (Fintype.equivFin (Retained X)).symm
  let g (j : Fin k) := f (e j).val
  have hv (j : Fin k) := componentLimit f hX (e j).val
  have hg (j : Fin k) := hm (e j).val
  have hnonzero (j : Fin k) := (e j).property
  have hdata (j : Fin k) := coordinateData (g j) N _ (hg j) (hv j) (hnonzero j)
  choose a hvalid had hbad hlog hcorr hdrift hcomplete hcoordinate using hdata
  have hf (j : Fin k) : g j 1 = 1 ∧ IsMultiplicative (g j) ∧ admissibleModulus (g j) :=
    ⟨(hvalid j).1, hg j, (hvalid j).2⟩
  obtain ⟨σ, b, l, p, hσ, hp, hcentre, hphase, hobs⟩ :=
    phaseAndObservationExtraction phaseNecessity g N hf hX.1
  let d : JointMaskedModelData k b l := ⟨p, a⟩
  have hr (j : Fin k) :
      Tendsto (fun i => correctionCentre (d.coordinate j).logWeight (N (σ i)))
        atTop (𝓝 (d.coordinate j).drift) := by
    simpa only [d, hlog j, Function.comp_def] using (hdrift j).comp hσ.tendsto_atTop
  have hAlong : IsOrdinaryShiftLimitAlong (fun n j => f j n) (N ∘ σ) X :=
    ⟨hX.1.comp hσ.tendsto_atTop, hX.2.comp hσ.tendsto_atTop⟩
  have hObs : Tendsto (fun i => (uniformPrefix (N (σ i))).map fun n : ℕ =>
      (((n : ProfiniteInt), (n : ℝ) / ((N (σ i) : ℕ) : ℝ),
        shiftedRow (jointRow (fun j m => canonicalPhase (g j) (m : ℕ))) n),
        fun j => integerObservation (g j) (d.coordinate j).correction
          (d.coordinate j).logWeight (N (σ i)) n))
      atTop (𝓝 ((jointModelMarkedLaw p).map fun x =>
        (x, fun j => residueObservation (d.coordinate j).correction
          (d.coordinate j).logWeight x.1))) := by
    simpa only [d, hcorr, hlog] using hobs
  obtain ⟨τ, hτ, hmarked, hMarginal⟩ :=
    restoreMarkedExtraction f e d (N ∘ σ) hAlong (fun j => ⟨(hf j).1, hg j⟩)
      hcorr hlog hr hObs
  have hAdmissible : IsAdmissibleJointMaskedModel d :=
    admissibleOnCutoffs d hphase.1 had hp hr hcentre
  have hCentre := jointCentreLimit d (N := N ∘ σ) hr hcentre
  refine ⟨k, b, l, e, σ ∘ τ, d, hσ.comp hτ, hAdmissible, ?_,
    hCentre.comp hτ.tendsto_atTop, ?_, hObs.comp hτ.tendsto_atTop, hmarked, hMarginal⟩
  · intro j
    exact ⟨hbad j, hlog j, hcorr j, hdrift j, hcomplete j, hcoordinate j⟩
  · exact ⟨hphase.1.comp hτ.tendsto_atTop, hphase.2.comp hτ.tendsto_atTop⟩

end ComplexShiftLimits

theorem _root_.«ComplexShiftLimits».«maskedNecessity» : _root_.«ComplexShiftLimits».«MaskedNecessitySpec».«maskedNecessityStatement» :=
  @_root_.«ComplexShiftLimits».«maskedNecessity_conditional» (@_root_.«ComplexShiftLimits».«jointNecessity»)
