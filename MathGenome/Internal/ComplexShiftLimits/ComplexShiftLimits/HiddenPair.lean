import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.HiddenPair
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RandomRoots
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentreRotation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopMoments
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.TorusTests

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits.HiddenPair

open HiddenPairSpec
open ShiftLimits.ProcessSpec (iid circleHaar pairPaths firstProcessMarginal secondProcessMarginal
  shiftedRow Stationary shift)
open ShiftLimits.MomentsSpec (circleMonomial processMoment fourierMoment)
open PolynomialSpec (fixedPhaseLaw fixedPhasePath fixedPhasePositionLaw)
open private haarMoment from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RandomRoots
open private integral_uniformPrefix from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

noncomputable section

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace

private theorem map_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private theorem measurable_top (η : Circle) : Measurable (TopMomentsSpec.fixedTop η 1) :=
  measurable_const.mul
    (Circle.exp.continuous.measurable.comp (measurable_const.mul Real.measurable_log))

private theorem continuous_quotient : Continuous quotientPath :=
  continuous_pi fun h => (continuous_apply h).snd.div' (continuous_apply h).fst

private theorem measurable_model (η : Circle) :
    Measurable (fun (p : Path Circle × ℝ) (h : ℤ) =>
      (p.1 h, p.1 h * TopMomentsSpec.fixedTop η 1 p.2)) := by
  apply measurable_pi_iff.mpr
  intro h
  exact ((measurable_pi_apply h).comp measurable_fst).prodMk
    (((measurable_pi_apply h).comp measurable_fst).mul ((measurable_top η).comp measurable_snd))

theorem quotientValue : quotientValueStatement := by
  intro x n
  exact mul_div_cancel_left _ _

theorem quotient : quotientStatement := by
  intro η
  let constant (z : Circle) : Path Circle := fun _ => z
  have hc : Measurable constant := measurable_pi_iff.mpr fun _ => measurable_id
  have hs : independentInput.map Prod.snd = TopMomentsSpec.uniformUnit := by
    apply Subtype.ext
    change Measure.map Prod.snd ((haarWord : Measure (Path Circle)).prod
      (TopMomentsSpec.uniformUnit : Measure ℝ)) = _
    simp
  have hq : (limitLaw η).map quotientPath =
      (TopMomentsSpec.fixedTopLaw η 1).map constant := by
    unfold limitLaw TopMomentsSpec.fixedTopLaw
    rw [map_comp _ (measurable_model η) continuous_quotient.measurable,
      map_comp _ (measurable_top η) hc, ← hs,
      map_comp _ measurable_snd (hc.comp (measurable_top η))]
    congr 1
    funext p h
    exact mul_div_cancel_left _ _
  refine ⟨hq, ?_, ?_⟩
  · have hme : MeasurableSet {y : Path Circle | shift y = y} :=
      measurableSet_eq_fun ShiftLimits.measurable_shift measurable_id
    have hae : ∀ᵐ y ∂((limitLaw η).map quotientPath : Measure (Path Circle)),
        shift y = y := by
      rw [hq, ProbabilityMeasure.toMeasure_map,
        ae_map_iff hc.aemeasurable hme]
      exact Eventually.of_forall fun _ => rfl
    rwa [ProbabilityMeasure.toMeasure_map,
      ae_map_iff continuous_quotient.measurable.aemeasurable
        hme] at hae
  · have he : Continuous (fun y : Path Circle => ((y 0) : ℂ)) :=
      continuous_subtype_val.comp (continuous_apply 0)
    have hh := congrArg ProbabilityMeasure.toMeasure hq
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map] at hh
    rw [← integral_map continuous_quotient.measurable.aemeasurable
      he.aestronglyMeasurable, hh, integral_map hc.aemeasurable he.aestronglyMeasurable]
    have hm : fourierMoment (TopMomentsSpec.fixedTopLaw η 1) 1 =
        (η : ℂ) ^ (1 : ℤ) / (1 + Complex.I * ((1 : ℤ) : ℂ) * ((1 : ℝ) : ℂ)) :=
      fixedTopMoment η 1 1
    simpa [ShiftLimits.MomentsSpec.fourierMoment, constant] using hm

theorem centres : centreStatement := by
  have ha : ResidueSpec.AdmissiblePhase (1 : Phase) := by
    unfold ResidueSpec.AdmissiblePhase ResidueSpec.SquareSummablePrimeWeights
    simp [ResidueSpec.principalAngle]
  have hc (N : ℕ) : ResidueSpec.centreRotation (1 : Phase) N = 1 := by
    simp [ResidueSpec.centreRotation, ResidueSpec.principalAngle]
  unfold centreStatement
  simpa only [hc, one_mul] using twistedCentreCluster (1 : Phase) ha 1 one_ne_zero

private def weightedRow (b : Bool) (x : ℕ → Circle) : Path Circle :=
  fun h => primeRow x h * (if b then twistRow h else 1)

private def phaseWeight (b : Bool) (H : Finset ℤ) (a : H → ℤ) (n : ℕ) : ℂ :=
  ∏ h : H, ((if b then twistRow ((n : ℤ) + h.val) else 1 : Circle) : ℂ) ^ a h

private theorem measurable_monomial (H : Finset ℤ) (a : ℤ → ℤ) :
    Measurable (circleMonomial H a : Path Circle → ℂ) := by
  apply Continuous.measurable
  unfold circleMonomial
  simp_rw [← Circle.coe_zpow]
  exact continuous_finsetProd _ fun h _ =>
    continuous_subtype_val.comp ((continuous_apply h).zpow (a h))

private theorem empirical_moment (row : Path Circle) (N : Positive) (H : Finset ℤ)
    (a : ℤ → ℤ) :
    processMoment (empiricalLaw row N) H a =
      ShiftLimits.Phase.mean (N : ℕ) (fun n => circleMonomial H a (shiftedRow row n)) := by
  change (∫ y, circleMonomial H a y ∂((uniformPrefix N : Measure ℕ).map (shiftedRow row))) = _
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_monomial H a).aestronglyMeasurable, integral_uniformPrefix]
  simp [ShiftLimits.Phase.mean, Complex.real_smul, div_eq_mul_inv, mul_comm]

private theorem weighted_moment (b : Bool) (x : ℕ → Circle) (N : Positive)
    (H : Finset ℤ) (a : ℤ → ℤ) :
    processMoment (empiricalLaw (weightedRow b x) N) H a =
      RandomRootsSpec.average H (fun h => a h.val)
        (phaseWeight b H (fun h => a h.val)) (N : ℕ) x := by
  rw [empirical_moment]
  unfold RandomRootsSpec.average
  congr 1
  funext n
  unfold phaseWeight circleMonomial shiftedRow weightedRow primeRow
  rw [← Finset.prod_coe_sort]
  simp only [Circle.coe_mul, mul_zpow, Finset.prod_mul_distrib]
  exact mul_comm _ _

private theorem iid_moment (H : Finset ℤ) (a : ℤ → ℤ) :
    processMoment haarWord H a = ∏ h ∈ H, fourierMoment circleHaar (a h) :=
  (ShiftLimits.processLaw_eq_iid_iff_moments _ _).mp rfl H a

private theorem cofinal_positive (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto N atTop atTop := by
  exact tendsto_atTop.mpr fun n => (tendsto_atTop.mp hN (n : ℕ))

private def successorCutoff (j : ℕ) : Positive := ⟨j + 1, Nat.succ_pos _⟩

private theorem successor_map : Filter.map successorCutoff atTop = atTop := by
  apply Filter.map_atTop_eq_of_gc_preorder (f := successorCutoff) (b := 1)
  · intro j k hj
    exact Nat.add_le_add_right hj 1
  · intro n _
    refine ⟨(n : ℕ) - 1, ?_⟩
    have hn := n.pos
    constructor
    · apply Subtype.ext
      change (n : ℕ) - 1 + 1 = (n : ℕ)
      omega
    · intro j
      change j + 1 ≤ (n : ℕ) ↔ j ≤ (n : ℕ) - 1
      omega

private theorem full_marginals :
    ∀ᵐ x ∂RandomRootsSpec.law none,
      IsFullShiftLimit (primeRow x) haarWord ∧ IsFullShiftLimit (twistedRow x) haarWord := by
  let B : Set (ℕ → ℂ) :=
    Set.range (fun d : Bool × (Σ H : Finset ℤ, H → ℤ) => phaseWeight d.1 d.2.1 d.2.2)
  have hB : B.Countable := Set.countable_range _
  have hbounded : ∀ w ∈ B, ∀ n, ‖w n‖ ≤ 1 := by
    rintro w ⟨⟨b, H, a⟩, rfl⟩ n
    simp [phaseWeight, norm_prod, norm_zpow, Circle.norm_coe]
  filter_upwards [RandomRoots.cancellation none B hB hbounded] with x hx
  have hfull (b : Bool) : IsFullShiftLimit (weightedRow b x) haarWord := by
    change Tendsto (empiricalLaw (weightedRow b x)) atTop (𝓝 haarWord)
    rw [← successor_map, tendsto_map'_iff]
    apply (ShiftLimits.processLaw_weakConverges_iff_moments _ _).mpr
    intro H a
    change Tendsto
      (fun j => processMoment (empiricalLaw (weightedRow b x) (successorCutoff j)) H a)
      atTop (𝓝 (processMoment haarWord H a))
    by_cases he : ∃ h : H, a h.val ≠ 0
    · obtain ⟨h, hh⟩ := he
      rw [iid_moment, Finset.prod_eq_zero h.property (haarMoment hh)]
      simp_rw [weighted_moment]
      have hcut : Tendsto (fun j : ℕ => (successorCutoff j : ℕ)) atTop atTop :=
        tendsto_atTop.mpr fun k => (eventually_ge_atTop k).mono fun j hj =>
          Nat.le_trans hj (Nat.le_succ j)
      exact (hx H (fun h => a h.val) ⟨h, hh⟩ _ ⟨⟨b, H, fun h => a h.val⟩, rfl⟩).comp hcut
    · have hz : ∀ h ∈ H, a h = 0 := fun h hh => not_ne_iff.mp (fun ha => he ⟨⟨h, hh⟩, ha⟩)
      have hm (μ : ProcessLaw Circle) : processMoment μ H a = 1 := by
        have hf (y : Path Circle) : circleMonomial H a y = 1 := by
          unfold circleMonomial
          exact Finset.prod_eq_one fun h hh => by rw [hz h hh, zpow_zero]
        simp [processMoment, hf]
      simpa only [hm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
  have hfalse : weightedRow false x = primeRow x := by
    funext h
    simp [weightedRow]
  exact ⟨hfalse ▸ hfull false, hfull true⟩

private def firstPath (w : Path (Circle × Circle)) : Path Circle := fun h => (w h).1
private def secondPath (w : Path (Circle × Circle)) : Path Circle := fun h => (w h).2

private theorem continuous_first : Continuous firstPath :=
  continuous_pi fun h => (continuous_apply h).fst

private theorem continuous_second : Continuous secondPath :=
  continuous_pi fun h => (continuous_apply h).snd

private def applyTwist (w : Path (Circle × Circle)) : Path (Circle × Circle) :=
  fun h => ((w h).1, (w h).1 * (w h).2)

private theorem continuous_applyTwist : Continuous applyTwist :=
  continuous_pi fun h => ((continuous_apply h).fst).prodMk
    ((continuous_apply h).fst.mul (continuous_apply h).snd)

private theorem twist_limit (N : ℕ → Positive) (η : Circle)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hη : Tendsto (fun j => twist 1 (N j : ℕ)) atTop (𝓝 η)) :
    Tendsto (fun j => empiricalLaw twistRow (N j)) atTop (𝓝 (fixedPhaseLaw 1 η)) := by
  have h := fixedTwistLimit N (fun _ => 1) 0 1 η hN
    (by intro j; simp) ⟨tendsto_const_nhds, hη⟩
  let read (v : TwistLimitsSpec.Observation) : Path Circle := v.1.2
  have hr : Continuous read := continuous_snd.comp continuous_fst
  have hsample (j : ℕ) :
      (TwistLimitsSpec.sampleLaw (N j) 1).map read = empiricalLaw twistRow (N j) := by
    unfold TwistLimitsSpec.sampleLaw
    rw [map_comp _ (measurable_of_countable _) hr.measurable]
    congr 1
    funext n
    exact congrArg (fun a => shiftedRow a n) (phaseExtension (twist 1))
  have hmodel :
      (TwistLimitsSpec.withResidues (fixedPhasePositionLaw 1 η)).map read = fixedPhaseLaw 1 η := by
    have hp :
        (TwistLimitsSpec.withResidues (fixedPhasePositionLaw 1 η)).map Prod.fst =
          fixedPhasePositionLaw 1 η := by
      apply Subtype.ext
      change Measure.map Prod.fst
        ((↑(fixedPhasePositionLaw 1 η) : Measure (ℝ × Path Circle)).prod ResidueSpec.residueHaar) = _
      simp
    have hf : Measurable (fun u : ℝ => (u, fixedPhasePath 1 η u)) :=
      measurable_id.prodMk (measurable_pi_iff.mpr fun _ => measurable_top η)
    rw [show read = Prod.snd ∘ Prod.fst from rfl,
      ← map_comp _ measurable_fst measurable_snd, hp]
    change (TopMomentsSpec.uniformUnit.map (fun u => (u, fixedPhasePath 1 η u))).map Prod.snd = _
    exact map_comp _ hf measurable_snd
  simpa only [hsample, hmodel] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hr

private theorem pair_limit (x : ℕ → Circle) (N : ℕ → Positive) (η : Circle)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hη : Tendsto (fun j => twist 1 (N j : ℕ)) atTop (𝓝 η))
    (hx : IsFullShiftLimit (primeRow x) haarWord) :
    IsOrdinaryShiftLimitAlong (pairValue x) N (limitLaw η) := by
  let background := fixedPhaseLaw 1 η
  let product : ProbabilityMeasure (Path Circle × Path Circle) :=
    ⟨(haarWord : Measure (Path Circle)).prod (background : Measure (Path Circle)),
      inferInstance⟩
  let combine (p : Path Circle × Path Circle) := pairPaths p.1 p.2
  let row := pairPaths (primeRow x) twistRow
  let joint j := empiricalLaw row (N j)
  have hc : Continuous combine := continuous_pi fun h =>
    ((continuous_apply h).comp continuous_fst).prodMk
      ((continuous_apply h).comp continuous_snd)
  have he (j : ℕ) :
      (joint j).map firstPath = empiricalLaw (primeRow x) (N j) ∧
      (joint j).map secondPath = empiricalLaw twistRow (N j) := by
    change (((uniformPrefix (N j)).map (shiftedRow row)).map firstPath = _) ∧
      (((uniformPrefix (N j)).map (shiftedRow row)).map secondPath = _)
    rw [map_comp _ (measurable_of_countable _) continuous_first.measurable,
      map_comp _ (measurable_of_countable _) continuous_second.measurable]
    exact ⟨rfl, rfl⟩
  have hfirst : Tendsto (fun j => (joint j).map firstPath) atTop (𝓝 haarWord) := by
    simp_rw [fun j => (he j).1]
    exact hx.comp (cofinal_positive N hN)
  have hsecond : Tendsto (fun j => (joint j).map secondPath) atTop (𝓝 background) := by
    simpa only [fun j => (he j).2] using twist_limit N η hN hη
  have hjoin : Tendsto joint atTop (𝓝 (product.map combine)) := by
    -- Every subsequence has a stationary cluster law with the given marginals.
    -- Disjointness identifies that law with the independent product.
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨μ, ms, hms, hμ⟩ := probabilityMeasureSubsequence (joint ∘ ns)
    have hsub : Tendsto (fun j => ns (ms j)) atTop atTop := hns.comp hms.tendsto_atTop
    have hstat : Stationary μ := ShiftLaws.stationary (fun _ => row)
      (N ∘ ns ∘ ms) μ ⟨hN.comp hsub, hμ⟩
    have h₁ : firstProcessMarginal μ = haarWord :=
      tendsto_nhds_unique
        (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_first)
        (hfirst.comp hsub)
    have h₂ : secondProcessMarginal μ = background :=
      tendsto_nhds_unique
        (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_second)
        (hsecond.comp hsub)
    have hd := iidZeroEntropyJoining μ circleHaar background
      ⟨hstat, h₁, h₂⟩ (fixedPhaseEntropyZero 1 η)
    have hid : μ = product.map combine := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change (μ : Measure _) = Measure.map combine
        ((↑(iid circleHaar) : Measure (Path Circle)).prod ↑background)
      rw [← hd]
      change (μ : Measure _) = Measure.map combine
        (Measure.map (fun w => (firstPath w, secondPath w)) (μ : Measure _))
      rw [Measure.map_map hc.measurable
        (continuous_first.prodMk continuous_second).measurable]
      exact Measure.map_id.symm
    exact ⟨ms, hid ▸ hμ⟩
  have hsample (j : ℕ) : (joint j).map applyTwist =
      empiricalLaw (extend (pairValue x)) (N j) := by
    change ((uniformPrefix (N j)).map (shiftedRow row)).map applyTwist = _
    rw [map_comp _ (measurable_of_countable _) continuous_applyTwist.measurable]
    congr 1
    have hext : applyTwist row = extend (pairValue x) := by
      funext h
      unfold applyTwist row pairPaths primeRow twistRow
      rw [← phaseExtension (ofPrimeValues x), ← phaseExtension (twist 1)]
      by_cases hh : 0 < h <;> simp [ShiftSpec.extend, pairValue, hh]
    funext n h
    exact congrFun hext ((n : ℤ) + h)
  have hmodel : (product.map combine).map applyTwist = limitLaw η := by
    have hf : Measurable (fixedPhasePath 1 η) :=
      measurable_pi_iff.mpr fun _ => measurable_top η
    let lift (p : Path Circle × ℝ) := (p.1, fixedPhasePath 1 η p.2)
    have hl : Measurable lift := measurable_fst.prodMk (hf.comp measurable_snd)
    have hp : independentInput.map lift = product := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change Measure.map (Prod.map id (fixedPhasePath 1 η))
        ((↑haarWord : Measure (Path Circle)).prod (TopMomentsSpec.uniformUnit : Measure ℝ)) =
        (↑haarWord : Measure (Path Circle)).prod
          (Measure.map (fixedPhasePath 1 η) (TopMomentsSpec.uniformUnit : Measure ℝ))
      rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
    rw [← hp, map_comp _ hl hc.measurable,
      map_comp _ (hc.measurable.comp hl) continuous_applyTwist.measurable]
    rfl
  refine ⟨hN, ?_⟩
  change Tendsto (fun j => empiricalLaw (extend (pairValue x)) (N j)) atTop (𝓝 (limitLaw η))
  simpa only [hsample, hmodel] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoin continuous_applyTwist

theorem hiddenPair : hiddenPairStatement := by
  filter_upwards [full_marginals] with x hx
  refine ⟨hx.1, hx.2, ?_, ?_⟩
  · intro N η hN hη
    have h := pair_limit x N η hN hη hx.1
    refine ⟨h, ?_⟩
    rw [← (quotient η).1]
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 continuous_quotient
  rintro ⟨μ, hμ⟩
  have hall (η : Circle) : μ = limitLaw η := by
    have he : η ∈ ShiftSpec.cutoffClusterSet (fun N : Positive => ShiftSpec.twist 1 (N : ℕ)) :=
      centres.symm ▸ Set.mem_univ η
    obtain ⟨N, hN, hη⟩ := he
    exact tendsto_nhds_unique (hμ.comp (cofinal_positive N hN))
      (pair_limit x N η hN hη hx.1).2
  have he : limitLaw 1 = limitLaw (-1) := (hall 1).symm.trans (hall (-1))
  have h := (quotient (1 : Circle)).2.2
  rw [he, (quotient (-1)).2.2] at h
  have hd : (1 + Complex.I : ℂ) ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num at hr
  have hz := (div_left_inj' hd).mp h
  norm_num at hz

end
end ComplexShiftLimits.HiddenPair
