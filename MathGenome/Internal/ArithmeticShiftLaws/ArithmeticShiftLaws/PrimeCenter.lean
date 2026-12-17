import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeCenter
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.PrimeCenter

open PrimeCenterSpec (centredInteger centredResidue)
open ComplexShiftLimits.ResidueSpec
open ComplexShiftLimits.ShiftSpec (Path)
open ArithmeticShiftLaws.Extract (weakLimitTight tightCountableProduct probabilitySubsequence)

noncomputable section

set_option synthInstance.maxSize 512

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

abbrev integerFactor := @PrimeCenterSpec.integerFactor
abbrev residueFactor := @PrimeCenterSpec.residueFactor

theorem angle : PrimeCenterSpec.angleStatement := ComplexShiftLimits.principalAngleSpec
theorem independentValuations : PrimeCenterSpec.independentValuationsStatement :=
  ComplexShiftLimits.ResidueBasics.valuationsIndependent
theorem blockVariance : PrimeCenterSpec.blockVarianceStatement :=
  ComplexShiftLimits.LocalSeries.centredBlockVariance
theorem seriesL2 : PrimeCenterSpec.seriesL2Statement :=
  ComplexShiftLimits.LocalSeries.centredSeriesL2
theorem seriesTail : PrimeCenterSpec.seriesTailStatement :=
  ComplexShiftLimits.LocalSeries.centredSeriesTail
theorem adjoinCentred : PrimeCenterSpec.adjoinCentredStatement :=
  ComplexShiftLimits.CentredLocal.adjoinCentred

open private probability_map_comp prefix_initial_tendsto weak_map_with_boundary
  residue_marginal from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private full_valuations phase_exp_sum measurable_centred_path
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
open private measurable_residueCharacter residueCharacter_continuousAt translate_nat
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits

private theorem phase_div_rotation (w : CoreSpec.CompletePhase) (N : ℕ) {m : ℤ}
    (hm : 0 < m) :
    w m.toNat / centreRotation w N =
      Circle.exp (centredInteger (principalAngle w) N m) := by
  simp only [centredInteger, ComplexShiftLimits.CentredLocalSpec.integerCentred,
    ComplexShiftLimits.ShiftSpec.extend, dite_eq_left hm]
  change w m.toNat / Circle.exp (∑ p ∈ primesThrough N, principalAngle w p * valuationMean p) =
    Circle.exp ((∑ p ∈ primesThrough m.toNat,
      principalAngle w p * (m.toNat.factorization p.val : ℝ)) -
      ∑ p ∈ primesThrough N, principalAngle w p * valuationMean p)
  rw [sub_eq_add_neg, Circle.exp_add, phase_exp_sum w m.toNat (by omega), div_eq_mul_inv]
  congr 1
  apply Eq.symm
  apply eq_inv_of_mul_eq_one_left
  rw [← Circle.exp_add, neg_add_cancel, Circle.exp_zero]

private theorem measurable_residueFactor {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (w : CoreSpec.CompletePhase) :
    Measurable (residueFactor χ w) := by
  apply Measurable.of_eval
  intro h
  have ht : Continuous (translate h) := continuous_id.add continuous_const
  exact ((measurable_residueCharacter χ).comp ht.measurable).mul
    (Circle.exp.continuous.measurable.comp
      ((measurable_pi_apply h).comp (measurable_centred_path (principalAngle w))))

theorem adjoinFactor : PrimeCenterSpec.adjoinFactorStatement := by
  intro A _ _ _ _ N x μ q _ χ w hw hN hx
  let a := principalAngle w
  let R (y : A × ProfiniteInt) := (y, centredResidue a y.2)
  have hR : Measurable R :=
    measurable_id.prodMk ((measurable_centred_path a).comp measurable_snd)
  have hsum := adjoinCentred N x μ a hw hN hx
  change Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (fun n : ℕ =>
    ((x j n, (n : ProfiniteInt)), fun h : ℤ => centredInteger a (N j) ((n : ℤ) + h))))
    atTop (𝓝 (μ.map R)) at hsum
  apply (ComplexShiftLimits.WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  let F (y : (A × ProfiniteInt) × Path ℝ) :
      (A × ProfiniteInt) × (H → ℝ × Circle) :=
    (y.1, fun h => (y.2 h.val, ResidueLimitsSpec.residueCharacter χ (translate h.val y.1.2) *
      Circle.exp (y.2 h.val)))
  let G : Set ((A × ProfiniteInt) × Path ℝ) :=
    {y | ∀ p : Nat.Primes, ∀ h : ℤ, extendedValuation p (translate h y.1.2) ≠ ⊤}
  have ht (h : ℤ) : Continuous (translate h) := continuous_id.add continuous_const
  have hF : Measurable F := by
    apply measurable_fst.prodMk (Measurable.of_eval fun h => ?_)
    have he := (measurable_pi_apply h.val).comp (measurable_snd :
      Measurable (Prod.snd : (A × ProfiniteInt) × Path ℝ → Path ℝ))
    exact he.prodMk (((measurable_residueCharacter χ).comp
      ((ht h.val).measurable.comp measurable_fst.snd)).mul
      (Circle.exp.continuous.measurable.comp he))
  have hG : MeasurableSet G := by
    simp only [G, ofPred_forall]
    exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun h => by
      let v (y : (A × ProfiniteInt) × Path ℝ) := translate h y.1.2 p
      have hv : Continuous v := (continuous_apply p).comp ((ht h).comp continuous_fst.snd)
      have hm : MeasurableSet {y | v y ≠ 0} :=
        (isClosed_singleton.preimage hv).isOpen_compl.measurableSet
      suffices {y : (A × ProfiniteInt) × Path ℝ | extendedValuation p (translate h y.1.2) ≠ ⊤} =
          {y | v y ≠ 0} by rw [this]; exact hm
      ext y
      exact ⟨fun hy he => hy (ComplexShiftLimits.extendedValuationAtZero p _ he),
        fun hy => (ComplexShiftLimits.extendedValuationOfNonzero p (translate h y.1.2)
          (show translate h y.1.2 p ≠ 0 from hy)).trans_ne
          WithTop.coe_ne_top⟩
  have hfull : ∀ᵐ y ∂(μ.map R : Measure _), y ∈ G := by
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hR.aemeasurable hG).mpr
    exact full_valuations μ (residue_marginal N x μ hN hx)
  have hcont (y : (A × ProfiniteInt) × Path ℝ) (hy : y ∈ G) : ContinuousAt F y := by
    apply continuous_fst.continuousAt.prodMk
    apply continuousAt_pi.mpr
    intro h
    have he := ((continuous_apply h.val).comp (continuous_snd :
      Continuous (Prod.snd : (A × ProfiniteInt) × Path ℝ → Path ℝ))).continuousAt (x := y)
    have hc : ContinuousAt (fun v : (A × ProfiniteInt) × Path ℝ =>
        ResidueLimitsSpec.residueCharacter χ (translate h.val v.1.2)) y :=
      (residueCharacter_continuousAt χ (translate h.val y.1.2) (fun p => hy _ h.val)).comp'
        (f := fun v : (A × ProfiniteInt) × Path ℝ => translate h.val v.1.2)
        (((ht h.val).comp continuous_fst.snd).continuousAt (x := y))
    exact he.prodMk (hc.mul (Circle.exp.continuous.continuousAt.comp he))
  let B := H.sup fun h => (-h).toNat
  have hproj : Continuous (fun y : (A × ProfiniteInt) × Path (ℝ × Circle) =>
      (y.1, ShiftLimits.ProcessSpec.finiteProjection H y.2)) :=
    continuous_fst.prodMk (continuous_pi fun h => (continuous_apply h.val).comp continuous_snd)
  have hgraph : Measurable (fun y : A × ProfiniteInt =>
      (y, fun h : ℤ => (centredResidue a y.2 h, residueFactor χ w y.2 h))) :=
    measurable_id.prodMk (Measurable.of_eval fun h =>
      (((measurable_pi_apply h).comp (measurable_centred_path a)).comp measurable_snd).prodMk
        (((measurable_pi_apply h).comp (measurable_residueFactor χ w)).comp measurable_snd))
  simp_rw [probability_map_comp _ (measurable_of_countable _) hproj.measurable]
  rw [probability_map_comp _ hgraph hproj.measurable]
  have hweak := weak_map_with_boundary _ _ _ _ F hF hcont hfull hsum B
    (prefix_initial_tendsto N hN B) (fun j n hn => show
      ((x j n, (n : ProfiniteInt)), fun h : H =>
        (centredInteger a (N j) ((n : ℤ) + h.val), integerFactor χ w (N j) ((n : ℤ) + h.val))) =
      F ((x j n, (n : ProfiniteInt)), fun h : ℤ => centredInteger a (N j) ((n : ℤ) + h)) from by
      congr 1
      funext h
      congr 1
      have hh : (-h.val).toNat ≤ B := Finset.le_sup (f := fun h : ℤ => (-h).toNat) h.property
      have hn' : 0 < (n : ℤ) + h.val := by omega
      have hm : 0 < ((n : ℤ) + h.val).toNat := by omega
      have hr := ResidueLimits.characterOnPositive χ hm
      change integerFactor χ w (N j) ((n : ℤ) + h.val) =
        ResidueLimitsSpec.residueCharacter χ (ResidueSpecs.translateValue h.val (n : ProfiniteInt)) *
          Circle.exp (centredInteger a (N j) ((n : ℤ) + h.val))
      rw [translate_nat _ _ hn', hr]
      simp only [integerFactor, PrimeCenterSpec.integerFactor, CoreSpec.signedExtension, ite_eq_left hn']
      rw [mul_div_assoc, phase_div_rotation w _ hn'])
  rw [probability_map_comp _ hR hF] at hweak
  exact hweak


open private tightPair from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract

/-- Joint limits of graph observations are determined by their separate laws
with the common retained coordinate. -/
private theorem tendsto_countable_graph {M E ι : Type} [Countable ι]
    [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (laws : ℕ → ProbabilityMeasure (M × (ι → E))) (μ : ProbabilityMeasure M)
    (g : M → ι → E) (hg : Measurable g)
    (hm : Tendsto (fun j => (laws j).map Prod.fst) atTop (𝓝 μ))
    (hi : ∀ i : ι, Tendsto (fun j => (laws j).map (fun y => (y.1, y.2 i))) atTop
      (𝓝 (μ.map fun m => (m, g m i)))) :
    Tendsto laws atTop (𝓝 (μ.map fun m => (m, g m))) := by
  let proj (i : ι) (y : M × (ι → E)) : M × E := (y.1, y.2 i)
  have hp (i : ι) : Continuous (proj i) :=
    continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
  have ht : ExtractSpec.TightLaws laws := by
    apply tightPair laws (weakLimitTight _ μ hm)
    apply tightCountableProduct
    intro i
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (hi i) (continuous_snd : Continuous (Prod.snd : M × E → E))
    change Tendsto (fun j => ((laws j).map (proj i)).map Prod.snd) atTop _ at h
    simp_rw [probability_map_comp _ (hp i).measurable measurable_snd] at h
    have hcomp (j : ℕ) : ((laws j).map Prod.snd).map (fun y => y i) =
        (laws j).map (Prod.snd ∘ proj i) :=
      probability_map_comp _ measurable_snd (measurable_pi_apply i)
    simp_rw [hcomp]
    exact weakLimitTight _ _ h
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have ht' : ExtractSpec.TightLaws (laws ∘ ns) :=
    IsTightMeasureSet.subset ht (by
      rintro _ ⟨j, rfl⟩
      exact ⟨ns j, rfl⟩)
  obtain ⟨ms, ν, hms, hν⟩ := probabilitySubsequence _ ht'
  have hsub : Tendsto (ns ∘ ms) atTop atTop := hns.comp hms.tendsto_atTop
  have hm' : ν.map Prod.fst = μ :=
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      hν continuous_fst) (hm.comp hsub)
  have hi' (i : ι) : ν.map (proj i) = μ.map (fun m => (m, g m i)) :=
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      hν (hp i)) ((hi i).comp hsub)
  have hgraph (i : ι) : ∀ᵐ y ∂(ν : Measure (M × (ι → E))), y.2 i = g y.1 i := by
    have hgi := (measurable_pi_apply i).comp hg
    have hs : MeasurableSet {z : M × E | z.2 = g z.1 i} :=
      measurableSet_eq_fun measurable_snd (hgi.comp measurable_fst)
    change ∀ᵐ y ∂(ν : Measure _), proj i y ∈ {z : M × E | z.2 = g z.1 i}
    apply (ae_map_iff (hp i).measurable.aemeasurable hs).mp
    rw [← ProbabilityMeasure.toMeasure_map, hi', ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_id.prodMk hgi).aemeasurable hs).mpr
      (ae_of_all _ fun _ => rfl)
  have hall : ∀ᵐ y ∂(ν : Measure (M × (ι → E))), ∀ i, y.2 i = g y.1 i := ae_all_iff.mpr hgraph
  have heq : ν = μ.map (fun m => (m, g m)) := by
    have hl : Measurable (fun m => (m, g m)) := measurable_id.prodMk hg
    rw [← hm', probability_map_comp _ measurable_fst hl]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    calc
      (ν : Measure (M × (ι → E))) = (ν : Measure _).map id := Measure.map_id.symm
      _ = (ν : Measure (M × (ι → E))).map (fun y => (y.1, g y.1)) := by
        apply Measure.map_congr
        filter_upwards [hall] with y hy
        exact Prod.ext rfl (funext hy)
  exact ⟨ms, heq ▸ hν⟩

theorem adjoinCountable : PrimeCenterSpec.adjoinCountableStatement := by
  intro A _ _ _ _ ι _ N x μ q χ w hw hN hx
  let sample (j n : ℕ) : (A × ProfiniteInt) × (ι → Path (ℝ × Circle)) :=
    ((x j n, (n : ProfiniteInt)), fun i h =>
      (centredInteger (principalAngle (w i)) (N j) ((n : ℤ) + h),
        integerFactor (χ i) (w i) (N j) ((n : ℤ) + h)))
  let g (y : A × ProfiniteInt) (i : ι) (h : ℤ) :=
    (centredResidue (principalAngle (w i)) y.2 h, residueFactor (χ i) (w i) y.2 h)
  apply tendsto_countable_graph (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map
    (sample j)) μ g
  · apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro h
    exact (((measurable_pi_apply h).comp (measurable_centred_path _)).comp measurable_snd).prodMk
      (((measurable_pi_apply h).comp (measurable_residueFactor (χ i) (w i))).comp measurable_snd)
  · simp_rw [probability_map_comp _ (measurable_of_countable _) measurable_fst]
    exact hx
  · intro i
    have hf : Measurable (fun y : (A × ProfiniteInt) × (ι → Path (ℝ × Circle)) =>
        (y.1, y.2 i)) := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    simp_rw [probability_map_comp _ (measurable_of_countable _) hf]
    exact adjoinFactor N x μ (χ i) (w i) (hw i) hN hx

end

end ArithmeticShiftLaws.PrimeCenter
