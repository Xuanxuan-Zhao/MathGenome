import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterMoments
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Stabilize
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Inadmissible
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeCenter
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidualIID
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundEntropy
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CompletedLaws
import Batteries.Tactic.OpenPrivate
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.InfinitePi

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators ENNReal

namespace ArithmeticShiftLaws

open CharacterMomentsSpec
open ComplexShiftLimits.EntropySpec (completedField IsConditionalLaw finiteKernelProduct)
open ShiftLimits.ProcessSpec (Path ProcessLaw)
open private map_map markedExpansionAlong continuous_expandMarks from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
open private jointSampleLaw_background monomial_continuous monomial_single residual_site_moment
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Stabilize
open private condExp_zero_completed continuous_moment from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Inadmissible
open private map_completion_restrict measurable_from_completion setLIntegral_completion_congr
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CompletedLaws

noncomputable section

set_option synthInstance.maxSize 1024

private abbrev Sample := StabilizeSpec.JointPoint

private def regroup {I J E : Type} (x : Sample I J E) :
    ExtractSpec.Marked ((I → Circle) × (J → Circle) × (J → Circle)) :=
  (x.1.1, x.1.2.1, fun h => (x.2.1.1 h, x.2.1.2 h, x.1.2.2 h))

private theorem continuous_regroup {I J E : Type} [TopologicalSpace E] :
    Continuous (@regroup I J E) :=
  continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk (continuous_pi fun h =>
    ((continuous_apply h).comp continuous_snd.fst.fst).prodMk
      (((continuous_apply h).comp continuous_snd.fst.snd).prodMk
        ((continuous_apply h).comp continuous_fst.snd.snd))))

private theorem frequencyBound {J : Type} (N : ℕ → ℕ+) (d : J → CharacterComparison)
    (hf : ∀ i, ∃ C : ℕ, 1 ≤ C ∧
      ∀ᶠ j in atTop, |(d i).frequency j| ≤ (C : ℝ) * ((N j : ℕ) : ℝ) ^ C) :
    BackgroundSpec.HasPolynomialFrequencyGrowth N (fun j i => (d i).frequency j) := by
  intro i
  obtain ⟨C, hC, h⟩ := hf i
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  let D := (C : ℝ) + ∑ j ∈ Finset.range M, |(d i).frequency j|
  have hCD : (C : ℝ) ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hD : 1 ≤ D := (by exact_mod_cast hC : (1 : ℝ) ≤ C).trans hCD
  refine ⟨D, hD, fun j => ?_⟩
  have hN : 1 ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).pos
  by_cases hMj : M ≤ j
  · have hb := hM j hMj
    rw [← Real.rpow_natCast] at hb
    exact hb.trans (mul_le_mul hCD (Real.rpow_le_rpow_of_exponent_le hN hCD)
      (Real.rpow_nonneg (by positivity) _) (by linarith))
  · have hj : j ∈ Finset.range M := Finset.mem_range.mpr (lt_of_not_ge hMj)
    have hle := Finset.single_le_sum (f := fun j => |(d i).frequency j|)
      (fun j _ => abs_nonneg ((d i).frequency j)) hj
    exact hle.trans ((le_add_of_nonneg_left (Nat.cast_nonneg C)).trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hN (by linarith))))

private theorem comparisonFrequencyBound {I J : Type} (N : ℕ → ℕ+)
    (f : ℕ → I → CoreSpec.CompletePhase) (a : J → CharacterExponent I)
    (d : J → CharacterComparison) (hd : IsCharacterComparisonFamily N f a d) :
    BackgroundSpec.HasPolynomialFrequencyGrowth N (fun j i => (d i).frequency j) := by
  apply frequencyBound
  intro i
  obtain ⟨C, hC, _, h⟩ := (hd i).1.1
  exact ⟨C, hC, h.mono fun _ hj => hj.1⟩

private theorem residualHypotheses {I J : Type} (N : ℕ → ℕ+)
    (f : ℕ → I → CoreSpec.CompletePhase) (a : J → CharacterExponent I)
    (d : J → CharacterComparison) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hd : IsCharacterComparisonFamily N f a d) :
    ∀ i, let g := residualPhase (d i) (fun j => characterMonomial (f j) (a i))
    ShiftLimits.Phase.PrimeConvergence g ∧
      ShiftLimits.Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) g := by
  intro i g
  classical
  have h := (comparisonResidualBounds N (fun j i => characterMonomial (f j) (a i)) d
    hN (fun i => (hd i).1)).2 (Finsupp.single i 1)
  have heq (z : J → CoreSpec.CompletePhase) :
      CharacterDataSpec.characterMonomial z (Finsupp.single i 1) = z i := by
    simp [CharacterDataSpec.characterMonomial, Finsupp.prod_single_index]
  simp only [heq, StabilizeSpec.HasResidualBounds] at h
  refine ⟨fun p hp => h.1 ⟨p, hp⟩, ?_⟩
  obtain ⟨B, hB⟩ := h.2
  refine ⟨B, fun j => ?_⟩
  rw [← primeDistance_eq_delta]
  exact hB j

private theorem empirical_regroup {I J E : Type} [MeasurableSpace E]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase)
    (a : J → CharacterExponent I) (d : J → CharacterComparison) (obs : ℕ → ℕ → E) (j : ℕ) :
    (jointSampleLaw (N j) (f j) a d j (obs j)).map regroup =
      ShiftLawSpec.markedEmpiricalLaw 1
        (fun n => (fun i => f j i n,
          fun i => residualPhase (d i) (fun k => characterMonomial (f k) (a i)) j n,
          fun i => CharacterPhaseSpec.twist ((d i).frequency j) n)) (N j) := by
  change ((ShiftLimits.ProcessSpec.uniformPrefix (N j)).map _).map regroup = _
  rw [map_map _ (measurable_of_countable _) (by
    unfold regroup
    fun_prop)]
  unfold ShiftLawSpec.markedEmpiricalLaw ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
  apply congrArg (fun (F : ℕ → ExtractSpec.Marked
    ((I → Circle) × (J → Circle) × (J → Circle))) => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map F)
  funext n
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · rfl
  funext h
  by_cases hp : 0 < (n : ℤ) + h
  · simp [regroup, ShiftLimits.ProcessSpec.shiftedRow, CoreSpec.signedExtension, hp,
      BackgroundSpec.frequencyPhase, CharacterPhaseSpec.twist]
    refine ⟨rfl, ?_⟩
    funext i
    change _ = Circle.exp ((d i).frequency j * Real.log (↑((n : ℤ) + h).toNat : ℝ))
    have hz : (↑((n : ℤ) + h).toNat : ℝ) = (n : ℝ) + (h : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hp.le
    rw [hz]
  · simp [regroup, ShiftLimits.ProcessSpec.shiftedRow, CoreSpec.signedExtension, hp,
      BackgroundSpec.frequencyPhase, Pi.one_def]


private theorem integral_completion_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {s : Set Ω} (hs : MeasurableSet s)
    {f : Ω → ℂ} (hf : Measurable f) :
    (∫ x in s, f x ∂P.completion) = ∫ x in s, f x ∂P := by
  rw [← map_completion_restrict P hs, integral_map
    (measurable_from_completion P).aemeasurable hf.aestronglyMeasurable]
  rfl

private theorem integrable_completion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) {f : Ω → ℂ} (hf : Integrable f P) :
    Integrable f P.completion := by
  let M := @NullMeasurableSpace.instMeasurableSpace Ω mΩ P
  have hM : mΩ ≤ M := fun _ hs => hs.nullMeasurableSet
  have ht : @Measure.trim Ω mΩ M P.completion hM = P :=
    @Measure.ext Ω mΩ _ _ fun _ hs => trim_measurableSet_eq hM hs
  exact integrable_of_integrable_trim hM (ht.symm ▸ hf)

private theorem completedField_le {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) {Y : Ω → V} (hY : Measurable Y) :
    completedField P (MeasurableSpace.comap Y inferInstance) ≤
      NullMeasurableSpace.instMeasurableSpace (μ := P) :=
  fun _ ⟨s, hs, he⟩ => ⟨s, hY.comap_le s hs, he⟩

private theorem condExp_completed_of_tests {Ω V : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace V] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → V} (hY : Measurable Y) {f : Ω → ℂ} (hf : Measurable f) (hfi : Integrable f P)
    {g : V → ℂ} (hg : Measurable g) (hgi : Integrable (g ∘ Y) P)
    (htest : ∀ s : Set V, MeasurableSet s →
      ∫ x in Y ⁻¹' s, f x ∂P = ∫ x in Y ⁻¹' s, g (Y x) ∂P) :
    P.completion[f | completedField P (MeasurableSpace.comap Y inferInstance)]
      =ᵐ[P.completion] g ∘ Y := by
  let G := MeasurableSpace.comap Y inferInstance
  let B := @completedField Ω mΩ P G
  letI : MeasurableSpace Ω := mΩ
  have hB := completedField_le P hY
  let Pc : @Measure Ω (@NullMeasurableSpace.instMeasurableSpace Ω mΩ P) := P.completion
  have : IsFiniteMeasure Pc := ⟨measure_lt_top P Set.univ⟩
  have : SigmaFinite (Pc.trim hB) := (isFiniteMeasure_trim (μ := Pc) hB).toSigmaFinite
  have hGc : MeasurableSpace.comap Y inferInstance ≤ B :=
    fun _ hs => ⟨_, hs, Filter.EventuallyEq.rfl⟩
  have hgB : Measurable[B] (g ∘ Y) :=
    (hg.comp (measurable_iff_comap_le.mpr le_rfl)).mono hGc le_rfl
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (μ := Pc) hB (integrable_completion P hfi)
  · exact fun _ _ _ => (integrable_completion P hgi).integrableOn
  · rintro s ⟨_, ⟨t, ht, rfl⟩, he⟩ _
    have he' : s =ᵐ[P.completion] Y ⁻¹' t := he
    change (∫ x in s, (g ∘ Y) x ∂P.completion) = ∫ x in s, f x ∂P.completion
    exact (setIntegral_congr_set (f := g ∘ Y) he').trans
      ((integral_completion_eq P (hY ht) (hg.comp hY)).trans
        ((htest t ht).symm.trans ((integral_completion_eq P (hY ht) hf).symm.trans
          (setIntegral_congr_set (f := f) he').symm)))
  · exact hgB.stronglyMeasurable.aestronglyMeasurable

private theorem inadmissibleTests {I J E : Type} [Countable I] [Countable J]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase)
    (a : J → CharacterExponent I) (d : J → CharacterComparison)
    (obs : ℕ → ℕ → E) (μ : ProbabilityMeasure (Sample I J E))
    (hInv : APhaseEstimatesSpec.PhaseInverseEstimate)
    (hStable : StabilizedComparisonTests N f)
    (hd : IsCharacterComparisonFamily N f a d)
    (hlim : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => jointSampleLaw (N j) (f j) a d j (obs j)) μ)
    {k : ℕ} (h : Fin k → ℤ) (u : Fin k → CharacterExponent I) (hh : Function.Injective h)
    (hu : ∃ i, u i ∉ admissibleExponents N f) (s : Set (BackgroundSpec.Point J))
    (hs : MeasurableSet s) :
    ∫ x in Prod.fst ⁻¹' s,
      (∏ i, ((characterMonomial (x.2.1.1 (h i)) (u i) : Circle) : ℂ))
        ∂(μ : Measure (Sample I J E)) = 0 := by
  let project (x : Sample I J E) : InadmissibleSpec.JointPoint I J :=
    (x.1.1, x.1.2.1, fun h => (x.2.1.1 h, x.1.2.2 h))
  have hp : Continuous project :=
    continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk (continuous_pi fun h =>
      ((continuous_apply h).comp continuous_snd.fst.fst).prodMk
        ((continuous_apply h).comp continuous_fst.snd.snd)))
  let ν := μ.map project
  have hν := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim.2 hp
  have hemp (j : ℕ) : (jointSampleLaw (N j) (f j) a d j (obs j)).map project =
      ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
        (InadmissibleSpec.jointRow (f j) (fun i => (d i).frequency j)) (N j) := by
    unfold jointSampleLaw StabilizeSpec.jointSampleLaw
    rw [map_map _ (measurable_of_countable _) hp.measurable]
    unfold ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
    apply congrArg (fun (F : ℕ → InadmissibleSpec.JointPoint I J) =>
      (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map F)
    funext n
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · rfl
    funext h
    refine Prod.ext ?_ ?_
    · funext i
      change CoreSpec.signedExtension 1 _ ((n : ℤ) + h) = (f j i).circleExtend _
      by_cases hz : 0 < (n : ℤ) + h
      · simp [CoreSpec.signedExtension, ShiftLimits.Phase.circleExtend, hz]
      · have he : ((n : ℤ) + h).toNat = 0 := Int.toNat_eq_zero.mpr (le_of_not_gt hz)
        simp [CoreSpec.signedExtension, ShiftLimits.Phase.circleExtend, hz, he]
    · rfl
  simp only [hemp] at hν
  let P : Measure (InadmissibleSpec.JointPoint I J) := ν
  let v := InadmissibleSpec.moment (J := J) h u
  have hY : Measurable (@InadmissibleSpec.background I J) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      (Measurable.of_eval fun h => measurable_snd.comp ((measurable_pi_apply h).comp measurable_snd.snd)))
  have hv : Measurable v := (continuous_moment h u).measurable
  have hvi : Integrable v P := by
    apply Integrable.of_bound hv.aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by simp [v, InadmissibleSpec.moment, norm_prod]
  let G := MeasurableSpace.comap (@InadmissibleSpec.background I J) inferInstance
  let B := @completedField _ Prod.instMeasurableSpace P G
  letI : MeasurableSpace (InadmissibleSpec.JointPoint I J) := Prod.instMeasurableSpace
  have hB := completedField_le P hY
  have hce : P.completion[v | B] =ᵐ[P.completion] 0 :=
    inadmissibleConditionalMoment N f _ ν hInv hStable (comparisonFrequencyBound N f a d hd)
      ⟨hlim.1, hν⟩ k h u hh hu
  let t := @InadmissibleSpec.background I J ⁻¹' s
  have ht : MeasurableSet[B] t := ⟨t, ⟨s, hs, rfl⟩, EventuallyEq.rfl⟩
  have hz : ∫ x in t, v x ∂P = 0 := by
    let Pc : Measure (NullMeasurableSpace _ P) := P.completion
    have : IsFiniteMeasure Pc := ⟨measure_lt_top P Set.univ⟩
    have : SigmaFinite (Pc.trim hB) := (isFiniteMeasure_trim (μ := Pc) hB).toSigmaFinite
    rw [← integral_completion_eq P (hY hs) hv,
      ← setIntegral_condExp (μ := Pc) hB (integrable_completion P hvi) ht]
    exact (integral_congr_ae (ae_restrict_le hce)).trans (by simp)
  rw [show (fun x : Sample I J E => ∏ i,
      ((characterMonomial (x.2.1.1 (h i)) (u i) : Circle) : ℂ)) = v ∘ project from rfl]
  calc
    _ = ∫ x, v x ∂((μ : Measure (Sample I J E)).restrict (project ⁻¹' t)).map project :=
      (integral_map hp.measurable.aemeasurable hv.aestronglyMeasurable).symm
    _ = 0 := by
      rw [← Measure.restrict_map hp.measurable (hY hs), ← ProbabilityMeasure.toMeasure_map]
      exact hz


private theorem expandedStationary {I J E : Type} [Countable I] [Countable J]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase)
    (a : J → CharacterExponent I) (d : J → CharacterComparison) (obs : ℕ → ℕ → E)
    (μ : ProbabilityMeasure (Sample I J E))
    (hlim : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => jointSampleLaw (N j) (f j) a d j (obs j)) μ) :
    ShiftLimits.ProcessSpec.Stationary (μ.map (ExtractSpec.expandMarks ∘ regroup)) := by
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  have hreg := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim.2
    (continuous_regroup (I := I) (J := J) (E := E))
  simp only [empirical_regroup N f a d obs] at hreg
  have hexp := markedExpansionAlong _ _ N (μ.map regroup) hlim.1 hreg
  have hs := ComplexShiftLimits.ShiftLaws.stationary _ _ _ ⟨hlim.1, hexp⟩
  rw [map_map _ continuous_regroup.measurable continuous_expandMarks.measurable] at hs
  exact hs

private theorem residualIndependence {I J E : Type} [Countable I] [Countable J]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase)
    (a : J → CharacterExponent I) (d : J → CharacterComparison) (obs : ℕ → ℕ → E)
    (μ : ProbabilityMeasure (Sample I J E))
    (hL : APhaseEstimatesSpec.PhaseResidualFactorization)
    (hd : IsCharacterComparisonFamily N f a d)
    (hlim : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => jointSampleLaw (N j) (f j) a d j (obs j)) μ) :
    let G := fun (x : Sample I J E) => x.2.1.2
    (μ : Measure (Sample I J E)).map (fun x => (G x, x.1)) =
      ((ShiftLimits.ProcessSpec.iid (μ.map (fun x => G x 0))) : Measure (Path (J → Circle))).prod
        ((μ.map Prod.fst) : Measure (BackgroundSpec.Point J)) := by
  intro G
  let g j i := residualPhase (d i) (fun k => characterMonomial (f k) (a i)) j
  let A := @BackgroundSpec.expandBackground J
  let ν := μ.map G
  let ρ := BackgroundSpec.expandedBackgroundLaw (μ.map Prod.fst)
  let joint := μ.map (fun x h => (G x h, A x.1 h))
  have hG : Continuous G := continuous_snd.fst.snd
  have hA := continuousExpandBackground (I := J)
  have hJ : Continuous (fun x : Sample I J E => fun h => (G x h, A x.1 h)) :=
    continuous_pi fun h => ((continuous_apply h).comp hG).prodMk
      ((continuous_apply h).comp (hA.comp continuous_fst))
  have hν := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim.2 hG
  have hemp j : (jointSampleLaw (N j) (f j) a d j (obs j)).map G =
      ShiftLawSpec.jointEmpiricalLaw 1 (fun i n => g j i n) (N j) := by
    unfold jointSampleLaw StabilizeSpec.jointSampleLaw
    rw [map_map _ (measurable_of_countable _) hG.measurable]
    unfold ShiftLawSpec.jointEmpiricalLaw ShiftLawSpec.ordinaryEmpiricalLaw
      ShiftLimits.ProcessSpec.empiricalLaw
    congr 1
    funext n h
    by_cases hp : 0 < (n : ℤ) + h
    · simp [G, g, ShiftLimits.ProcessSpec.shiftedRow, CoreSpec.signedExtension, hp] <;> rfl
    · simp [G, ShiftLimits.ProcessSpec.shiftedRow, CoreSpec.signedExtension, hp, Pi.one_def]
  simp only [hemp] at hν
  have hν' : ShiftLawSpec.IsJointShiftLimit 1 (fun j i n => g j i n) N ν :=
    ⟨id, strictMono_id, hlim.1, hν⟩
  have hres := residualHypotheses N f a d hlim.1 hd
  have hIID := residualShiftLimitIID hL N g 1 ν
    (fun i => (hres i).1) (fun i => (hres i).2) hν'
  have hρ : BackgroundSpec.IsAllowedBackground (μ.map Prod.fst) := by
    refine ⟨N, fun j i => (d i).frequency j, comparisonFrequencyBound N f a d hd, hlim.1, ?_⟩
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim.2 continuous_fst
    simpa only [jointSampleLaw_background] using hh
  have hz := BackgroundEntropy.entropyZero _ hρ
  have hjoin : ShiftLimits.ProcessSpec.IsStationaryJoining₂ joint ν ρ := by
    refine ⟨?_, ?_, ?_⟩
    · let code (s : ResidueSpecs.profiniteIntValue × ℝ ×
          (I → Circle) × (J → Circle) × (J → Circle)) :
          (J → Circle) × BackgroundSpec.Site J :=
        (s.2.2.2.1, s.1, s.2.1, s.2.2.2.2)
      have hcode : Measurable code := by unfold code; fun_prop
      have hstat := ShiftLimits.stationary_symbolCoding (expandedStationary N f a d obs μ hlim) hcode
      rw [map_map _ (continuous_expandMarks.comp continuous_regroup).measurable
        (ShiftLimits.measurable_symbolCoding hcode)] at hstat
      exact hstat
    · exact map_map _ hJ.measurable (by fun_prop)
    · unfold ρ BackgroundSpec.expandedBackgroundLaw
      dsimp only [ShiftLimits.ProcessSpec.secondProcessMarginal, joint]
      rw [
        map_map _ hJ.measurable (by fun_prop), map_map _ measurable_fst hA.measurable]
      rfl
  have hind := residualZeroEntropyIndependence hL N g 1 ν ρ joint
    (fun i => (hres i).1) (fun i => (hres i).2) hν' hjoin hz
  let back (b : Path (BackgroundSpec.Site J)) : BackgroundSpec.Point J :=
    ((b 0).1, (b 0).2.1, fun h => (b h).2.2)
  have hb : Measurable back := by unfold back; fun_prop
  have hback (b : BackgroundSpec.Point J) : back (A b) = b := by
    rcases b with ⟨z, u, t⟩
    simp [back, A, BackgroundSpec.expandBackground, ResidueSpecs.translateValue, ResidueSpecs.diagonalValue]
  have hpush := congrArg (fun P : Measure (Path (J → Circle) × Path (BackgroundSpec.Site J)) =>
    P.map (Prod.map id back)) hind
  change _ = _
  rw [Measure.map_map (measurable_id.prodMap hb) (by fun_prop),
    ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) hJ.measurable,
    ← Measure.map_prod_map _ _ measurable_id hb, Measure.map_id] at hpush
  have hr : (ρ : Measure (Path (BackgroundSpec.Site J))).map back =
      (μ.map Prod.fst : Measure (BackgroundSpec.Point J)) := by
    unfold ρ BackgroundSpec.expandedBackgroundLaw
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hb hA.measurable]
    exact (Measure.map_congr (Eventually.of_forall hback)).trans Measure.map_id
  rw [hr, hIID] at hpush
  rw [ShiftLimits.ProcessSpec.marginal, map_map _ hG.measurable (measurable_pi_apply 0)] at hpush
  refine (Measure.map_congr (Eventually.of_forall fun x => ?_)).trans hpush
  exact (congrArg (Prod.mk (G x)) (hback x.1)).symm


open private backgroundMarked from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TaylorPaths

private theorem baseMarginal {I J E : Type} [Countable I] [Countable J]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase)
    (a : J → CharacterExponent I) (d : J → CharacterComparison) (obs : ℕ → ℕ → E)
    (μ : ProbabilityMeasure (Sample I J E))
    (hlim : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => jointSampleLaw (N j) (f j) a d j (obs j)) μ) :
    μ.map (fun x => (x.1.1, x.1.2.1)) = ResidueSpecs.residuePositionLawValue := by
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  have hb := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim.2 continuous_fst
  simp only [jointSampleLaw_background] at hb
  have hm := Extract.markedBaseLaw _ _ _ _
    (backgroundMarked N (fun j i => (d i).frequency j) (μ.map Prod.fst) ⟨hlim.1, hb⟩)
  rw [map_map _ measurable_fst (measurable_fst.prodMk measurable_snd.fst)] at hm
  exact hm

open private measurable_centred_path
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
open private measurable_residueFactor from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeCenter

private theorem residueCharacter_eq_profinite (q : ℕ+) (χ : DirichletCharacter ℂ (q : ℕ))
    (z : ResidueSpecs.profiniteIntValue) :
    ResidueLimitsSpec.residueCharacter χ z = CharacterDataSpec.profiniteCharacter q χ z := by
  let d := ResidueLimitsSpec.modulusPart (q : ℕ) z
  obtain ⟨y, hy, hr⟩ := ResidueLimits.strippedResidue_division (q : ℕ) z
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero
  have hstrip : CharacterDataSpec.stripModulus q z = y := by
    funext p
    change ComplexShiftLimits.ResidueSpec.divideLocal p d (z p) = y p
    rw [← hy]
    change ComplexShiftLimits.ResidueSpec.divideLocal p d ((d : OrdinaryV89.PrimeIntegers p) * y p) = _
    rw [mul_comm]
    exact ComplexShiftLimits.divideLocalOfMul p hd (y p)
  have he : ResidueSpecs.residueValue (q : ℕ) (CharacterDataSpec.stripModulus q z) =
      ResidueLimitsSpec.strippedResidue (q : ℕ) z := (congrArg _ hstrip).trans hr
  let eval (r : ZMod (q : ℕ)) : Circle := if hu : IsUnit r then
    ⟨χ r, mem_sphere_zero_iff_norm.mpr (by
      rw [← hu.unit_spec]
      exact χ.unit_norm_eq_one hu.unit)⟩
    else 1
  exact congrArg eval he.symm

private theorem structuredFactorization {I J E : Type} [Countable I] [Countable J]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase)
    (a : J → CharacterExponent I) (d : J → CharacterComparison) (c : J → Circle)
    (obs : ℕ → ℕ → E) (μ : ProbabilityMeasure (Sample I J E))
    (hd : IsCharacterComparisonFamily N f a d)
    (hc : ∀ i, HasCharacterCentreLimit N (d i) (c i))
    (hlim : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => jointSampleLaw (N j) (f j) a d j (obs j)) μ)
    (i : J) (h : ℤ) :
    ∀ᵐ x ∂(μ : Measure (Sample I J E)), characterMonomial (x.2.1.1 h) (a i) =
      structuredCharacterPath d c x.1 h i * x.2.1.2 h i := by
  classical
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  let Ω := Sample I J E
  let X (j n : ℕ) : Ω :=
    (((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / ((N j : ℕ) : ℝ),
        fun h i => BackgroundSpec.frequencyPhase ((d i).frequency j) ((n : ℤ) + h)),
      ((fun h i => CoreSpec.signedExtension 1 (fun k => f j i k) ((n : ℤ) + h)),
       (fun h i => CoreSpec.signedExtension 1
          (fun k => residualPhase (d i) (fun l => characterMonomial (f l) (a i)) j k)
          ((n : ℤ) + h))), obs j n)
  let graph (x : Ω) := (x, x.1.1)
  have hg : Continuous graph := continuous_id.prodMk continuous_fst.fst
  have hgraph := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim.2 hg
  have hx :
      Tendsto (fun j => (CoreSpec.uniformPrefix (N j) (N j).pos).map
        (fun n => (X j n, (n : ResidueSpecs.profiniteIntValue)))) atTop (𝓝 (μ.map graph)) := by
    refine hgraph.congr fun j => ?_
    change (((ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (X j)).map graph) = _
    rw [map_map _ (measurable_of_countable _) hg.measurable]
    rfl
  have hangle := (comparisonResidualBounds N (fun j i => characterMonomial (f j) (a i)) d
    hlim.1 (fun i => (hd i).1)).1 i
  let q := (d i).modulus
  haveI : NeZero (q : ℕ) := ⟨q.pos.ne'⟩
  have hfac := PrimeCenter.adjoinFactor N X (μ.map graph) (d i).character (d i).limitPhase
    hangle hlim.1 hx
  let b (j : ℕ) := (characterCentreRotation (d i).limitPhase (N j),
    (((N j : ℕ) : ℝ))⁻¹)
  have hb : Tendsto b atTop (𝓝 (c i, (0 : ℝ))) :=
    (hc i).prodMk_nhds (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hlim.1))
  have hprod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hfac.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hb))
  let Z := ((Ω × ResidueSpecs.profiniteIntValue) × (ℤ → ℝ × Circle)) × (Circle × ℝ)
  let ok (y : Z) : Prop :=
    characterMonomial (y.1.1.1.2.1.1 h) (a i) =
      y.2.1 * (y.1.2 h).2 * y.1.1.1.1.2.2 h i * y.1.1.1.2.1.2 h i
  let C : Set Z := {y | ok y ∨ y.1.1.1.1.2.1 ≤ (h.natAbs : ℝ) * y.2.2}
  have hC : IsClosed C := by
    apply IsClosed.union
    · apply isClosed_eq
      · apply (monomial_continuous (a i)).comp
        exact (continuous_apply h).comp continuous_fst.fst.fst.snd.fst.fst
      · have h1 : Continuous (fun y : Z => y.2.1) := continuous_snd.fst
        have h2 : Continuous (fun y : Z => (y.1.2 h).2) :=
          ((continuous_apply h).comp continuous_fst.snd).snd
        have h3 : Continuous (fun y : Z => y.1.1.1.1.2.2 h i) :=
          (continuous_apply i).comp ((continuous_apply h).comp continuous_fst.fst.fst.fst.snd.snd)
        have h4 : Continuous (fun y : Z => y.1.1.1.2.1.2 h i) :=
          (continuous_apply i).comp ((continuous_apply h).comp continuous_fst.fst.fst.snd.fst.snd)
        exact ((h1.mul h2).mul h3).mul h4
    · exact isClosed_le continuous_fst.fst.fst.fst.snd.fst
        (continuous_const.mul continuous_snd.snd)
  have hclosed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hprod hC
  -- The finite-row factorization holds on positive arguments. The other
  -- rows lie in the closed cutoff alternative, which disappears in the limit.
  let lifts (j n : ℕ) : Z :=
    (((X j n, (n : ResidueSpecs.profiniteIntValue)), fun k : ℤ =>
      (PrimeCenterSpec.centredInteger (characterPrimeAngle (d i).limitPhase) (N j) ((n : ℤ) + k),
        PrimeCenterSpec.integerFactor (d i).character (d i).limitPhase (N j) ((n : ℤ) + k))), b j)
  have hrow (j n : ℕ) : lifts j n ∈ C := by
    by_cases hp : 0 < (n : ℤ) + h
    · left
      let v := ((n : ℤ) + h).toNat
      have hv : (v : ℝ) = ((n : ℝ) + (h : ℝ)) := by
        exact_mod_cast Int.toNat_of_nonneg hp.le
      change characterMonomial _ (a i) =
        characterCentreRotation (d i).limitPhase (N j) * _ * _ * _
      simp only [lifts, X, PrimeCenterSpec.integerFactor, CoreSpec.signedExtension, hp,
        ite_true, BackgroundSpec.frequencyPhase]
      rw [show (↑((n : ℤ) + h) : ℝ) = (v : ℝ) by exact_mod_cast (Int.toNat_of_nonneg hp.le).symm]
      change CharacterDataSpec.characterMonomial (fun k => f j k v) (a i) = _
      rw [← characterMonomial_eval]
      have hf := congrArg (fun F : CoreSpec.CompletePhase => F v)
        (characterComparison_factorization (d i) (fun j => characterMonomial (f j) (a i)) j)
      change _ = CharacterPhaseSpec.characterStar (d i).character v *
        CharacterPhaseSpec.twist ((d i).frequency j) v * (d i).limitPhase v *
        residualPhase (d i) (fun j => characterMonomial (f j) (a i)) j v at hf
      rw [hf]
      change _ = characterCentreRotation (d i).limitPhase (N j) *
        (CharacterPhaseSpec.characterStar (d i).character v * (d i).limitPhase v /
          characterCentreRotation (d i).limitPhase (N j)) *
        CharacterPhaseSpec.twist ((d i).frequency j) v *
          residualPhase (d i) (fun j => characterMonomial (f j) (a i)) j v
      have he (r x : Circle) : r * (x / r) = x := by
        rw [mul_comm, div_mul_cancel]
      rw [he]
      ac_rfl
    · right
      change (n : ℝ) / ((N j : ℕ) : ℝ) ≤ (h.natAbs : ℝ) * (((N j : ℕ) : ℝ))⁻¹
      rw [← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show n ≤ h.natAbs by omega)
  have hone (j : ℕ) :
      ((((CoreSpec.uniformPrefix (N j) (N j).pos).map fun n =>
        (lifts j n).1).prod (diracProba (b j))) : Measure Z) C = 1 := by
    rw [ProbabilityMeasure.toMeasure_prod]
    change ((CoreSpec.uniformPrefix (N j) (N j).pos).map fun n => (lifts j n).1).toMeasure.prod
      (Measure.dirac (b j)) C = 1
    rw [Measure.prod_dirac, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (by fun_prop) (measurable_of_countable _)]
    rw [Measure.map_apply (measurable_of_countable _) hC.measurableSet]
    change (CoreSpec.uniformPrefix (N j) (N j).pos : Measure ℕ) (lifts j ⁻¹' C) = 1
    have he : lifts j ⁻¹' C = (Set.univ : Set ℕ) := Set.eq_univ_of_forall (hrow j)
    exact (congrArg (CoreSpec.uniformPrefix (N j) (N j).pos : Measure ℕ) he).trans measure_univ
  have hlower := (show (1 : ℝ≥0∞) = limsup (fun j =>
      ((((CoreSpec.uniformPrefix (N j) (N j).pos).map fun n =>
        (lifts j n).1).prod (diracProba (b j))) : Measure Z) C) atTop by
    simp only [hone, limsup_const]).le.trans hclosed
  let L (x : Ω) : Z :=
    ((graph x, fun k : ℤ =>
      (PrimeCenterSpec.centredResidue (characterPrimeAngle (d i).limitPhase) x.1.1 k,
        PrimeCenterSpec.residueFactor (d i).character (d i).limitPhase x.1.1 k)), c i, 0)
  have hLm : Measurable L := by
    apply Measurable.prodMk _ measurable_const
    refine hg.measurable.prodMk (Measurable.of_eval fun k => ?_)
    exact (((measurable_pi_apply k).comp (measurable_centred_path _)).comp measurable_fst.fst).prodMk
      (((measurable_pi_apply k).comp (measurable_residueFactor _ _)).comp measurable_fst.fst)
  have hCprob : (μ.map L : Measure Z) C = 1 := by
    apply le_antisymm prob_le_one
    refine hlower.trans_eq ?_
    congr 1
    rw [ProbabilityMeasure.toMeasure_prod]
    change Measure.prod _ (Measure.dirac (c i, (0 : ℝ))) = _
    rw [Measure.prod_dirac, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map]
    have hs : Measurable (fun y : Ω × ResidueSpecs.profiniteIntValue =>
        (y, fun k : ℤ =>
          (PrimeCenterSpec.centredResidue (characterPrimeAngle (d i).limitPhase) y.2 k,
            PrimeCenterSpec.residueFactor (d i).character (d i).limitPhase y.2 k))) :=
      measurable_id.prodMk (Measurable.of_eval fun k =>
        (((measurable_pi_apply k).comp (measurable_centred_path _)).comp measurable_snd).prodMk
          (((measurable_pi_apply k).comp (measurable_residueFactor _ _)).comp measurable_snd))
    let addPoint (y : (Ω × ResidueSpecs.profiniteIntValue) × (ℤ → ℝ × Circle)) : Z :=
      (y, c i, 0)
    have hap : Measurable addPoint := measurable_id.prodMk measurable_const
    calc
      _ = Measure.map (addPoint ∘ _) (Measure.map graph (μ : Measure Ω)) :=
        Measure.map_map hap hs
      _ = Measure.map L (μ : Measure Ω) := Measure.map_map (hap.comp hs) hg.measurable
  have hok : ∀ᵐ x ∂(μ : Measure Ω), L x ∈ C :=
    (ae_map_iff hLm.aemeasurable hC.measurableSet).mp
      ((mem_ae_iff_prob_eq_one (μ := (μ.map L : Measure Z)) hC.measurableSet).mpr hCprob)
  have hbase := baseMarginal N f a d obs μ hlim
  let P : Measure Ω := μ
  let Y (x : Ω) := (x.1.1, x.1.2.1)
  have hY : Measurable Y := measurable_fst.fst.prodMk measurable_fst.snd.fst
  have hbase' : P.map Y = ResidueSpecs.haarValue.prod ResidueSpecs.positionMeasureValue :=
    congrArg ProbabilityMeasure.toMeasure hbase
  have hpos : ∀ᵐ x ∂P, 0 < x.1.2.1 := by
    apply (ae_map_iff hY.aemeasurable (measurableSet_Ioi.preimage measurable_snd)).mp
    rw [hbase']
    apply (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mp
    let : SFinite ResidueSpecs.positionMeasureValue :=
      inferInstanceAs (SFinite (volume.restrict (Icc (0 : ℝ) 1)))
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [show ResidueSpecs.positionMeasureValue = volume.restrict (Ioo 0 1) by
      simp [ResidueSpecs.positionMeasureValue, Measure.restrict_congr_set Ioo_ae_eq_Icc]]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => hx.1
  have hhaar : P.map (fun x => ResidueSpecs.translateValue h x.1.1) = ResidueSpecs.haarValue := by
    have hT : Measurable (ResidueSpecs.translateValue h) := (continuous_id.add continuous_const).measurable
    rw [show (fun x : Ω => ResidueSpecs.translateValue h x.1.1) =
      ResidueSpecs.translateValue h ∘ Prod.fst ∘ Y from rfl,
      ← Measure.map_map hT (measurable_fst.comp hY), ← Measure.map_map measurable_fst hY, hbase']
    let : SFinite ResidueSpecs.positionMeasureValue :=
      inferInstanceAs (SFinite (volume.restrict (Icc (0 : ℝ) 1)))
    let : IsProbabilityMeasure ResidueSpecs.positionMeasureValue := ⟨by simp [ResidueSpecs.positionMeasureValue]⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact map_add_right_eq_self _ _
  have hseries := ae_of_ae_map (show AEMeasurable
      (fun x : Ω => ResidueSpecs.translateValue h x.1.1) P from
    ((continuous_id.add continuous_const).comp continuous_fst.fst).aemeasurable)
    (hhaar.symm ▸ characterCentredSeries_ae_eq (d i).limitPhase)
  filter_upwards [hok, hpos, hseries] with x hx hu hs
  have he := hx.resolve_right (by simpa [L] using not_le.mpr hu)
  change characterMonomial (x.2.1.1 h) (a i) =
    c i * PrimeCenterSpec.residueFactor (d i).character (d i).limitPhase x.1.1 h *
      x.1.2.2 h i * x.2.1.2 h i at he
  rw [he]
  unfold structuredCharacterPath CharacterDataSpec.structuredCharacterPath
    CharacterDataSpec.structuredCharacterValue PrimeCenterSpec.residueFactor
    PrimeCenterSpec.centredResidue ComplexShiftLimits.CentredLocalSpec.centredSeriesPath
  change CharacterDataSpec.characterCentredSeries _ _ = _ at hs
  rw [hs]
  rw [residueCharacter_eq_profinite (d i).modulus (d i).character]
  ac_rfl

private theorem continuous_circleCharacter {I : Type*} (a : CharacterExponent I) :
    Continuous (fun z : I → Circle => ((characterMonomial z a : Circle) : ℂ)) :=
  continuous_subtype_val.comp (monomial_continuous a)

private theorem residualMeanIdentity {I J E : Type} [Countable I] [Countable J]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase)
    (a : J → CharacterExponent I) (d : J → CharacterComparison) (obs : ℕ → ℕ → E)
    (μ : ProbabilityMeasure (Sample I J E))
    (hlim : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => jointSampleLaw (N j) (f j) a d j (obs j)) μ)
    (i : J) (m : ℂ)
    (hm : HasResidualMeanLimit N (d i) (fun j => characterMonomial (f j) (a i)) m) :
    (∫ z, (z i : ℂ) ∂(μ.map (fun x => x.2.1.2 0) : Measure (J → Circle))) = m := by
  classical
  have hμ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim.2
    ((continuous_apply 0).comp (continuous_snd.fst.snd :
      Continuous (fun x : Sample I J E => x.2.1.2)))
  let test : BoundedContinuousFunction (J → Circle) ℂ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨_, continuous_circleCharacter (Finsupp.single i 1)⟩
  have hh := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ test
  change Tendsto (fun j => ∫ z, ((characterMonomial z (Finsupp.single i 1) : Circle) : ℂ)
     ∂((jointSampleLaw (N j) (f j) a d j (obs j)).map
         (fun x => x.2.1.2 0) : Measure (J → Circle))) atTop
     (𝓝 (∫ z, ((characterMonomial z (Finsupp.single i 1) : Circle) : ℂ)
       ∂(μ.map (fun x => x.2.1.2 0) : Measure (J → Circle)))) at hh
  have he j := residual_site_moment (N j) (f j) a d j (obs j) (Finsupp.single i 1)
  have he' j :
      (∫ z, ((characterMonomial z (Finsupp.single i 1) : Circle) : ℂ)
        ∂((jointSampleLaw (N j) (f j) a d j (obs j)).map
          (fun x => x.2.1.2 0) : Measure (J → Circle))) =
        CharacterDataSpec.residualMean (N j) (d i)
          (fun k => characterMonomial (f k) (a i)) j := by
    rw [he j, CharacterDataSpec.residualMean]
    congr 1
    funext n
    rw [monomial_single]
    rfl
  simp_rw [he'] at hh
  simp only [monomial_single] at hh
  exact tendsto_nhds_unique hh hm

private theorem iidCoordinateMoments {J : Type} [Countable J] (ν : ProbabilityMeasure (J → Circle))
    {k : ℕ} (h : Fin k → ℤ) (a : Fin k → J) (hh : Function.Injective h) :
    (∫ x, ∏ i, (x (h i) (a i) : ℂ)
      ∂(ShiftLimits.ProcessSpec.iid ν : Measure (Path (J → Circle)))) =
      ∏ i, ∫ z, (z (a i) : ℂ) ∂(ν : Measure (J → Circle)) := by
  let P : Measure (Path (J → Circle)) := ShiftLimits.ProcessSpec.iid ν
  let π (x : Path (J → Circle)) (i : Fin k) := x (h i)
  let M (z : Fin k → J → Circle) : ℂ := ∏ i, (z i (a i) : ℂ)
  have hπ : Measurable π := Measurable.of_eval fun i => measurable_pi_apply (h i)
  have hM : Continuous M := continuous_finsetProd _ fun i _ =>
    continuous_subtype_val.comp ((continuous_apply (a i)).comp (continuous_apply i))
  have hmap : P.map π = Measure.pi (fun _ : Fin k => (ν : Measure (J → Circle))) := by
    change (Measure.infinitePi (fun _ : ℤ => (ν : Measure (J → Circle)))).map π = _
    rw [Measure.map_infinitePi_infinitePi_of_inj hh, Measure.infinitePi_eq_pi]
  change (∫ x, M (π x) ∂P) = _
  rw [← integral_map hπ.aemeasurable hM.aestronglyMeasurable, hmap]
  exact integral_fintype_prod_eq_prod (fun i (z : J → Circle) => (z (a i) : ℂ))

private theorem setIntegral_productLaw {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure Ω) (Q : Measure X) (R : Measure Y)
    [SFinite Q] [SFinite R] {U : Ω → X} {V : Ω → Y} (hU : Measurable U)
    (hV : Measurable V) (hind : P.map (fun x => (U x, V x)) = Q.prod R)
    (s : Set Y) (hs : MeasurableSet s) {u : X → ℂ} {v : Y → ℂ} (hu : Measurable u)
    (hv : Measurable v) :
    (∫ x in V ⁻¹' s, u (U x) * v (V x) ∂P) =
      (∫ x, u x ∂Q) * ∫ y in s, v y ∂R := by
  let w : X × Y → ℂ := fun p => u p.1 * (s.indicator v) p.2
  have hw : Measurable w := (hu.comp measurable_fst).mul ((hv.indicator hs).comp measurable_snd)
  rw [← integral_indicator (hV hs)]
  calc
    _ = ∫ x, w (U x, V x) ∂P := integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : V x ∈ s <;> simp [w, hx])
    _ = ∫ p, w p ∂(Q.prod R) := by
      rw [← hind, integral_map (hU.prodMk hV).aemeasurable hw.aestronglyMeasurable]
    _ = _ := by
      rw [← integral_indicator hs]
      exact integral_prod_mul u (s.indicator v)

private theorem measurable_circleCoe : Measurable (fun z : Circle => (z : ℂ)) :=
  (show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val).measurable

set_option maxHeartbeats 600000 in
private theorem measurableCoefficient {I : Type} {N : ℕ → ℕ+}
    {f : ℕ → I → CoreSpec.CompletePhase} (d : CharacterMomentsSpec.Admissible N f → CharacterComparison)
    (c : CharacterMomentsSpec.Admissible N f → Circle) (m : CharacterMomentsSpec.Admissible N f → ℂ) (a : CharacterExponent I) :
    Measurable (coefficient d c m a) := by
  classical
  unfold coefficient
  split
  next ha =>
    let i : CharacterMomentsSpec.Admissible N f := ⟨a, ha⟩
    have harg : Measurable (fun s : BackgroundSpec.Site (CharacterMomentsSpec.Admissible N f) =>
        (s.1, s.2.2 i)) := measurable_fst.prodMk
          ((measurable_pi_apply i).comp measurable_snd.snd)
    have hstr : Measurable (fun x : ResidueSpecs.profiniteIntValue × Circle =>
      structuredCharacterValue (d i) (c i) x.1 x.2) :=
      measurableStructuredCharacterValue (d i) (c i)
    have hval := measurable_circleCoe.comp (hstr.comp harg)
    change Measurable (fun s : BackgroundSpec.Site (CharacterMomentsSpec.Admissible N f) =>
      m i * (structuredCharacterValue (d i) (c i) s.1 (s.2.2 i) : ℂ))
    have hmul := hval.const_mul (m i)
    exact hmul
  next => exact measurable_const

private theorem measurableStructuredPathCoe {J : Type*} (d : J → CharacterComparison)
    (c : J → Circle) (h : ℤ) (i : J) :
    Measurable (fun x : BackgroundSpec.Point J => (structuredCharacterPath d c x h i : ℂ)) := by
  have hs : Measurable (fun x : BackgroundSpec.Point J => BackgroundSpec.expandBackground x h) :=
    (measurable_pi_apply h).comp measurableExpandBackground
  have hstr : Measurable (fun x : ResidueSpecs.profiniteIntValue × Circle =>
      structuredCharacterValue (d i) (c i) x.1 x.2) :=
    measurableStructuredCharacterValue (d i) (c i)
  have harg : Measurable (fun s : BackgroundSpec.Site J => (s.1, s.2.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.snd)
  have hval := measurable_circleCoe.comp (hstr.comp (harg.comp hs))
  exact hval

set_option maxHeartbeats 1000000 in
private theorem mixedTests {I E : Type} [Countable I]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase)
    (d : CharacterMomentsSpec.Admissible N f → CharacterComparison) (c : CharacterMomentsSpec.Admissible N f → Circle)
    (m : CharacterMomentsSpec.Admissible N f → ℂ) (obs : ℕ → ℕ → E)
    (μ : ProbabilityMeasure (Sample I (CharacterMomentsSpec.Admissible N f) E))
    (hInv : APhaseEstimatesSpec.PhaseInverseEstimate)
    (hL : APhaseEstimatesSpec.PhaseResidualFactorization)
    (hstable : StabilizedComparisonTests N f)
    (hd : IsCharacterComparisonFamily N f Subtype.val d)
    (hm : ∀ i, HasCharacterCentreLimit N (d i) (c i) ∧
      HasResidualMeanLimit N (d i) (fun j => characterMonomial (f j) i.val) (m i))
    (hlim : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => jointSampleLaw (N j) (f j) Subtype.val d j (obs j)) μ)
    {k : ℕ} (h : Fin k → ℤ) (a : Fin k → CharacterExponent I) (hh : Function.Injective h) :
    let P : Measure (Sample I (CharacterMomentsSpec.Admissible N f) E) := μ
    ∀ (s : Set (BackgroundSpec.Point (CharacterMomentsSpec.Admissible N f))), MeasurableSet s →
      (∫ x in Prod.fst ⁻¹' s, ∏ i, ((characterMonomial (x.2.1.1 (h i)) (a i) : Circle) : ℂ) ∂P) =
        ∫ x in Prod.fst ⁻¹' s, ∏ i, coefficient d c m (a i)
          (BackgroundSpec.expandBackground x.1 (h i)) ∂P := by
  classical
  intro P s hs
  by_cases ha : ∀ i, a i ∈ admissibleExponents N f
  · let J := CharacterMomentsSpec.Admissible N f
    let b (i : Fin k) : J := ⟨a i, ha i⟩
    let B (x : BackgroundSpec.Point J) : ℂ :=
      ∏ i, (structuredCharacterPath d c x (h i) (b i) : ℂ)
    let M (g : Path (J → Circle)) : ℂ := ∏ i, (g (h i) (b i) : ℂ)
    let G (x : Sample I J E) := x.2.1.2
    have hG : Measurable G := measurable_snd.fst.snd
    have hB : Measurable B :=
      Finset.measurable_prod Finset.univ (fun i _ => measurableStructuredPathCoe d c (h i) (b i))
    have hM : Measurable M := Finset.measurable_prod _ fun i _ => by fun_prop
    have haef : ∀ᵐ x ∂P, ∀ i, characterMonomial (x.2.1.1 (h i)) (a i) =
        structuredCharacterPath d c x.1 (h i) (b i) * G x (h i) (b i) :=
      ae_all_iff.mpr fun i =>
        structuredFactorization N f Subtype.val d c obs μ hd (fun i => (hm i).1) hlim (b i) (h i)
    have ht : (∫ x in Prod.fst ⁻¹' s, ∏ i,
        ((characterMonomial (x.2.1.1 (h i)) (a i) : Circle) : ℂ) ∂P) =
        ∫ x in Prod.fst ⁻¹' s, M (G x) * B x.1 ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_le haef] with x hx
      change ∀ i, characterMonomial (x.2.1.1 (h i)) (a i) =
        structuredCharacterPath d c x.1 (h i) (b i) * G x (h i) (b i) at hx
      simp only [hx, Circle.coe_mul, M, B, Finset.prod_mul_distrib, mul_comm]
    let ν := μ.map (fun x => G x 0)
    have hiid := residualIndependence N f Subtype.val d obs μ hL hd hlim
    rw [ht, setIntegral_productLaw P _ _ hG measurable_fst hiid s hs hM hB,
      iidCoordinateMoments ν h b hh]
    have hmeans i :
        (∫ z, (z (b i) : ℂ) ∂(ν : Measure (J → Circle))) = m (b i) :=
      residualMeanIdentity N f Subtype.val d obs μ hlim (b i) _ (hm (b i)).2
    simp_rw [hmeans]
    rw [ProbabilityMeasure.toMeasure_map, Measure.restrict_map measurable_fst hs,
      integral_map measurable_fst.aemeasurable hB.aestronglyMeasurable, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [coefficient, dif_pos (ha _), BackgroundSpec.expandBackground, B,
        ← Finset.prod_mul_distrib]
      rfl
  · push_neg at ha
    rw [inadmissibleTests N f Subtype.val d obs μ hInv hstable hd hlim h a hh ha s hs]
    obtain ⟨i, hi⟩ := ha
    have hz (x : Sample I (CharacterMomentsSpec.Admissible N f) E) : (∏ j, coefficient d c m (a j)
        (BackgroundSpec.expandBackground x.1 (h j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coefficient, hi])
    simp [hz]


private theorem integrableBounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → ℂ} (hf : Measurable f)
    (h : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) : Integrable f P := by
  obtain ⟨C, hC⟩ := h
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

private theorem boundedProduct {Ω α : Type*} [Fintype α] {w : α → Ω → ℂ}
    (hw : ∀ i, ∃ C : ℝ, ∀ x, ‖w i x‖ ≤ C) :
    ∃ C : ℝ, ∀ x, ‖∏ i, w i x‖ ≤ C := by
  choose C hC using hw
  exact ⟨∏ i, C i, fun x => (norm_prod _ _).trans_le
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hC i x))⟩

private theorem coefficientBound {I : Type} {N : ℕ → ℕ+}
    {f : ℕ → I → CoreSpec.CompletePhase} {d : CharacterMomentsSpec.Admissible N f → CharacterComparison}
    {c : CharacterMomentsSpec.Admissible N f → Circle} {m : CharacterMomentsSpec.Admissible N f → ℂ}
    (a : CharacterExponent I) :
    ∃ C : ℝ, ∀ s, ‖coefficient d c m a s‖ ≤ C := by
  classical
  by_cases ha : a ∈ admissibleExponents N f
  · exact ⟨‖m ⟨a, ha⟩‖, fun s => by simp [coefficient, ha, norm_mul]⟩
  · exact ⟨0, fun s => by simp [coefficient, ha]⟩

private theorem condDistribTests {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {X₀ : Ω → X} {Y₀ : Ω → Y} (hX : Measurable X₀) (hY : Measurable Y₀)
    {q : Y → ℂ} (hq : Measurable q) (hqi : Integrable (q ∘ Y₀) P)
    {s : Set X} (hs : MeasurableSet s) :
    (∫ x in X₀ ⁻¹' s, q (Y₀ x) ∂P) =
      ∫ x in X₀ ⁻¹' s, (∫ y, q y ∂condDistrib Y₀ X₀ P (X₀ x)) ∂P := by
  have hce := condExp_ae_eq_integral_condDistrib hX hY.aemeasurable hq.stronglyMeasurable hqi
  have hs' : MeasurableSet[MeasurableSpace.comap X₀ inferInstance] (X₀ ⁻¹' s) :=
    ⟨s, hs, rfl⟩
  exact (setIntegral_condExp hX.comap_le hqi hs').symm.trans
    (integral_congr_ae (ae_restrict_le hce))

private theorem eqOnConditionalTests {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    {X₀ : Ω → X} (hX : Measurable X₀)
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (f ∘ X₀) P) (hgi : Integrable (g ∘ X₀) P)
    (htest : ∀ s : Set X, MeasurableSet s →
      (∫ x in X₀ ⁻¹' s, f (X₀ x) ∂P) = ∫ x in X₀ ⁻¹' s, g (X₀ x) ∂P) :
    f ∘ X₀ =ᵐ[P] g ∘ X₀ := by
  have h₀ : Measurable[MeasurableSpace.comap X₀ inferInstance] X₀ :=
    measurable_iff_comap_le.mpr le_rfl
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hX.comap_le
    (fun _ _ _ => hfi.integrableOn) (fun _ _ _ => hgi.integrableOn) _
    (hf.comp h₀).stronglyMeasurable.aestronglyMeasurable
    (hg.comp h₀).stronglyMeasurable.aestronglyMeasurable
  rintro _ ⟨s, hs, rfl⟩ _
  exact htest s hs

private theorem kernelIntegralBound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (q : Y → ℂ) (C : ℝ) (hC : ∀ y, ‖q y‖ ≤ C) :
    ∀ x, ‖∫ y, q y ∂K x‖ ≤ C := by
  intro x
  simpa using norm_integral_le_of_norm_le_const (μ := K x) (Eventually.of_forall hC)

private theorem completedLawOfKernelAE {Ω X Y : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsProbabilityMeasure P] {X₀ : Ω → X} {Y₀ : Ω → Y}
    (hX : Measurable X₀) (hY : Measurable Y₀) {K : X → ProbabilityMeasure Y}
    (hK : Measurable K)
    (he : ∀ᵐ x ∂P, (K (X₀ x) : Measure Y) = condDistrib Y₀ X₀ P (X₀ x)) :
    @IsConditionalLaw _ _ mΩ _ P
      (completedField P (MeasurableSpace.comap X₀ inferInstance)) Y₀ (K ∘ X₀) := by
  constructor
  · have hx : Measurable[MeasurableSpace.comap X₀ inferInstance] X₀ :=
      measurable_iff_comap_le.mpr le_rfl
    exact (hK.comp hx).mono (fun _ hs => ⟨_, hs, EventuallyEq.rfl⟩) le_rfl
  · rintro s hs t ⟨_, ⟨u, hu, rfl⟩, htu⟩
    have hm : Measurable (fun x => condDistrib Y₀ X₀ P (X₀ x) s) :=
      (Kernel.measurable_coe _ hs).comp hX
    have hv : MeasurableSet[MeasurableSpace.comap X₀ inferInstance] (X₀ ⁻¹' u) :=
      ⟨u, hu, rfl⟩
    calc
      _ = ∫⁻ x in X₀ ⁻¹' u, condDistrib Y₀ X₀ P (X₀ x) s ∂P :=
        setLIntegral_completion_congr P (hX hu) htu hm (he.mono fun _ h => congrArg (fun Q : Measure Y => Q s) h)
      _ = P (X₀ ⁻¹' u ∩ Y₀ ⁻¹' s) :=
        setLIntegral_condDistrib_of_measurableSet hX hY.aemeasurable hs hv
      _ = P.completion (t ∩ Y₀ ⁻¹' s) := by
        exact (measure_congr (htu.inter EventuallyEq.rfl)).symm.trans
          (P.completion_apply (t ∩ Y₀ ⁻¹' s)).symm

private theorem norm_blockCharacter {I α : Type*} [Fintype α] (a : α → CharacterExponent I)
    (x : α → I → Circle) : ‖∏ i, ((characterMonomial (x i) (a i) : Circle) : ℂ)‖ = 1 := by
  simp [norm_prod]

private theorem continuous_blockCharacter {I α : Type*} [Fintype α] (a : α → CharacterExponent I) :
    Continuous (fun x : α → I → Circle => ∏ i, ((characterMonomial (x i) (a i) : Circle) : ℂ)) :=
  continuous_finsetProd _ fun i _ => (continuous_circleCharacter (a i)).comp (continuous_apply i)

set_option maxHeartbeats 1000000 in
private theorem blockLawUnique {I α : Type*} [Countable I] [Fintype α]
    (μ ν : ProbabilityMeasure (α → I → Circle))
    (h : ∀ a : α → CharacterExponent I,
      (∫ x, ∏ i, ((characterMonomial (x i) (a i) : Circle) : ℂ) ∂(μ : Measure (α → I → Circle))) =
        ∫ x, ∏ i, ((characterMonomial (x i) (a i) : Circle) : ℂ) ∂(ν : Measure (α → I → Circle))) : μ = ν := by
  classical
  let flat : (α → I → Circle) ≃ᵐ ((α × I) → Circle) :=
    { toEquiv := (Equiv.curry α I Circle).symm
      measurable_toFun := Measurable.of_eval fun p => (measurable_pi_apply p.2).comp
        (measurable_pi_apply p.1)
      measurable_invFun := Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_pi_apply (i,j) }
  have he : μ.map flat = ν.map flat := by
    apply (Fourier.torusLawEqIffMoments _ _).mpr
    intro D e
    let S (i : α) := (D.filter fun p => p.1 = i).image Prod.snd
    let a (i : α) : CharacterExponent I := Finsupp.indicator (S i) (fun j _ => e (i,j))
    have hfactor (x : α → I → Circle) :
        ShiftLimits.MomentsSpec.circleMonomial D e (flat x) =
          ∏ i, ((characterMonomial (x i) (a i) : Circle) : ℂ) := by
      unfold ShiftLimits.MomentsSpec.circleMonomial
      rw [← Finset.prod_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.prod_congr rfl
      intro i _
      change (∏ p ∈ D.filter (fun p => p.1 = i), (x p.1 p.2 : ℂ) ^ e p) = _
      change _ = Circle.coeHom ((Finsupp.indicator (S i) (fun j _ => e (i,j))).prod
        (fun j k => x i j ^ k))
      rw [Finsupp.prod_indicator_index_eq_prod_attach _ (fun j _ => zpow_zero (x i j)),
        map_prod]
      have ha := Finset.prod_attach (S i) (fun j => Circle.coeHom (x i j ^ e (i, j)))
      refine Eq.trans ?_ ha.symm
      change _ = ∏ j ∈ (D.filter fun p => p.1 = i).image Prod.snd,
        ((x i j ^ e (i,j) : Circle) : ℂ)
      simp only [Circle.coe_zpow]
      rw [Finset.prod_image]
      · apply Finset.prod_congr rfl
        rintro ⟨l,j⟩ hp
        have hl : l = i := (Finset.mem_filter.mp hp).2
        subst l
        rfl
      · intro p hp q hq he
        exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he
    unfold ShiftLimits.TorusTestsSpec.moment
    have hc : Continuous (ShiftLimits.MomentsSpec.circleMonomial D e) :=
      (ComplexShiftLimits.FourierTestsSpec.cylinderMonomial D e).continuous
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      integral_map flat.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_map flat.measurable.aemeasurable hc.aestronglyMeasurable]
    simpa only [hfactor] using h a
  apply ProbabilityMeasure.toMeasure_injective
  exact flat.measurableEmbedding.map_injective (congrArg ProbabilityMeasure.toMeasure he)

private theorem measurableBlockProduct {V X α : Type*} [MeasurableSpace V] [MeasurableSpace X]
    [Fintype α] {K : α → V → ProbabilityMeasure X} (hK : ∀ i, Measurable (K i)) :
    Measurable (fun x => (⟨Measure.pi (fun i => (K i x : Measure X)),
      inferInstance⟩ : ProbabilityMeasure (α → X))) := by
  apply Measurable.subtype_mk
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_fun_prod _ fun i _ =>
    (Measure.measurable_coe (hs i (mem_univ i))).comp (measurable_subtype_coe.comp (hK i))


private theorem mapCompletedLaw {Ω D F : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace D] [MeasurableSpace F] {P : Measure Ω}
    {G : MeasurableSpace Ω} {Y : Ω → D} {k : Ω → ProbabilityMeasure D}
    (h : @IsConditionalLaw Ω D mΩ _ P G Y k) {f : D → F} (hf : Measurable f) :
    @IsConditionalLaw Ω F mΩ _ P G (f ∘ Y) (fun x => (k x).map f) := by
  refine ⟨?_, fun s hs t ht => ?_⟩
  · exact ((Measure.measurable_map f hf).comp (measurable_subtype_coe.comp h.1)).subtype_mk
  · calc
      _ = ∫⁻ x in t, (k x : Measure D) (f ⁻¹' s) ∂P.completion := by
        apply lintegral_congr
        intro x
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hs]
      _ = P.completion (t ∩ Y ⁻¹' (f ⁻¹' s)) := h.2 (f ⁻¹' s) (hf hs) t ht
      _ = _ := rfl

private theorem transferSetIntegral {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] (P : Measure Ω)
    {U V : Ω → X × Y} (hU : Measurable U) (hV : Measurable V) (hUV : P.map U = P.map V)
    {f : X × Y → ℂ} (hf : Measurable f) {s : Set X} (hs : MeasurableSet s) :
    (∫ x in (Prod.fst ∘ U) ⁻¹' s, f (U x) ∂P) =
      ∫ x in (Prod.fst ∘ V) ⁻¹' s, f (V x) ∂P := by
  let g := (Prod.fst ⁻¹' s).indicator f
  have hg : Measurable g := hf.indicator (measurable_fst hs)
  calc
    _ = ∫ x, g (U x) ∂P := (integral_indicator (f := f ∘ U) (hU (measurable_fst hs))).symm.trans
      (integral_congr_ae (Eventually.of_forall fun x => by
        by_cases hx : (U x).1 ∈ s <;> simp [g, hx]))
    _ = ∫ p, g p ∂P.map U := (integral_map hU.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ x, g (V x) ∂P := by rw [hUV, integral_map hV.aemeasurable hg.aestronglyMeasurable]
    _ = _ := (integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : (V x).1 ∈ s <;> simp [g, hx])).trans
      (integral_indicator (f := f ∘ V) (hV (measurable_fst hs)))

set_option maxHeartbeats 1200000 in
private theorem kernelFromMixedTests {Ω V S I : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace S] [Countable I]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → V) (A : ℤ → V → S) (F : Ω → ℤ → I → Circle)
    (C : CharacterExponent I → S → ℂ)
    (hY : Measurable Y) (hA : ∀ h, Measurable (A h))
    (hF : ∀ h, Measurable fun x => F x h)
    (hC : ∀ a, Measurable (C a))
    (hCb : ∀ a, ∃ M : ℝ, ∀ y, ‖C a y‖ ≤ M)
    (hstat : ∀ h, P.map (fun x => (A h (Y x), F x h)) = P.map (fun x => (A 0 (Y x), F x 0)))
    (htests : ∀ (H : Finset ℤ) (a : H → CharacterExponent I) (s : Set V), MeasurableSet s →
      (∫ x in Y ⁻¹' s, ∏ i : H, ((characterMonomial (F x i) (a i) : Circle) : ℂ) ∂P) =
        ∫ x in Y ⁻¹' s, ∏ i : H, C (a i) (A i (Y x)) ∂P) :
    let B := completedField P (MeasurableSpace.comap Y inferInstance)
    ∃ K : S → ProbabilityMeasure (I → Circle), Measurable K ∧
      (∀ h, @IsConditionalLaw _ _ mΩ _ P B (fun x => F x h) (fun x => K (A h (Y x)))) ∧
      ∀ H : Finset ℤ, @IsConditionalLaw _ _ mΩ _ P B (fun x (i : H) => F x i)
        (finiteKernelProduct (fun x h => K (A h (Y x))) H) := by
  intro B
  letI : MeasurableSpace Ω := mΩ
  let κ := condDistrib (fun x => F x 0) (A 0 ∘ Y) P
  let K (s : S) : ProbabilityMeasure (I → Circle) := ⟨κ s, inferInstance⟩
  have hK : Measurable K := κ.measurable.subtype_mk
  have hcoeff (h : ℤ) (a : CharacterExponent I) :
      ∀ᵐ x ∂P, (∫ z, ((characterMonomial z a : Circle) : ℂ) ∂κ (A h (Y x))) =
        C a (A h (Y x)) := by
    let q (z : I → Circle) := ((characterMonomial z a : Circle) : ℂ)
    have hq := (continuous_circleCharacter a).measurable
    have hqi : Integrable (q ∘ fun x => F x 0) P :=
      integrableBounded P (hq.comp (hF 0)) ⟨1, fun _ => by simp [q]⟩
    let g (v : S) := ∫ z, q z ∂κ v
    have hg : Measurable g := (hq.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    have hv : Measurable (A h ∘ Y) := (hA h).comp hY
    apply eqOnConditionalTests P hv hg (hC a)
      (integrableBounded P (hg.comp hv) ⟨1, fun x =>
        kernelIntegralBound κ q 1 (fun _ => by simp [q]) (A h (Y x))⟩)
      (integrableBounded P ((hC a).comp hv) (let ⟨M, hM⟩ := hCb a; ⟨M, fun x => hM _⟩))
    intro s hs
    have hp (j : ℤ) : Measurable (fun x => (A j (Y x), F x j)) :=
      ((hA j).comp hY).prodMk (hF j)
    calc
      _ = ∫ x in (A 0 ∘ Y) ⁻¹' s, g (A 0 (Y x)) ∂P :=
        transferSetIntegral P (hp h) (hp 0) (hstat h) (hg.comp measurable_fst) hs
      _ = ∫ x in (A 0 ∘ Y) ⁻¹' s, q (F x 0) ∂P :=
        (condDistribTests P ((hA 0).comp hY) (hF 0) hq hqi hs).symm
      _ = ∫ x in (A h ∘ Y) ⁻¹' s, q (F x h) ∂P :=
        transferSetIntegral P (hp 0) (hp h) (hstat h).symm (hq.comp measurable_snd) hs
      _ = _ := by
        let i : ({h} : Finset ℤ) := ⟨h, Finset.mem_singleton_self h⟩
        have he {R : ({h} : Finset ℤ) → ℂ} : ∏ j, R j = R i := by
          rw [Finset.univ_unique, Finset.prod_singleton]
          congr 1
        change (∫ x in Y ⁻¹' (A h ⁻¹' s), q (F x h) ∂P) =
          ∫ x in Y ⁻¹' (A h ⁻¹' s), C a (A h (Y x)) ∂P
        simpa only [he, i] using htests {h} (fun _ => a) (A h ⁻¹' s) (hA h hs)
  have hblock (H : Finset ℤ) :
      @IsConditionalLaw _ _ mΩ _ P B (fun x (i : H) => F x i)
        (finiteKernelProduct (fun x h => K (A h (Y x))) H) := by
    let W (x : Ω) (i : H) := F x i
    let ξ := condDistrib W Y P
    let Λ (v : V) : ProbabilityMeasure (H → I → Circle) :=
      ⟨Measure.pi (fun i : H => (K (A i v) : Measure (I → Circle))), inferInstance⟩
    have hW : Measurable W := Measurable.of_eval fun i => hF i
    have hΛ : Measurable Λ :=
      measurableBlockProduct (K := fun (i : H) => K ∘ A i) (fun i => hK.comp (hA i))
    have hmom (a : H → CharacterExponent I) :
        ∀ᵐ x ∂P, (∫ z, ∏ i : H, ((characterMonomial (z i) (a i) : Circle) : ℂ) ∂ξ (Y x)) =
          ∏ i : H, C (a i) (A i (Y x)) := by
      let q (z : H → I → Circle) := ∏ i : H, ((characterMonomial (z i) (a i) : Circle) : ℂ)
      let g (v : V) := ∫ z, q z ∂ξ v
      let b (v : V) := ∏ i : H, C (a i) (A i v)
      have hq := (continuous_blockCharacter a).measurable
      have hg : Measurable g := (hq.stronglyMeasurable.integral_kernel (κ := ξ)).measurable
      have hb : Measurable b := Finset.measurable_prod _ fun i _ => (hC (a i)).comp (hA i)
      apply eqOnConditionalTests P hY hg hb
        (integrableBounded P (hg.comp hY) ⟨1, fun x =>
          kernelIntegralBound ξ q 1 (fun z => (norm_blockCharacter a z).le) (Y x)⟩)
        (integrableBounded P (hb.comp hY)
          (boundedProduct (w := fun (i : H) x => C (a i) (A i (Y x)))
            (fun i => let ⟨M, hM⟩ := hCb (a i); ⟨M, fun x => hM _⟩)))
      intro s hs
      exact (condDistribTests P hY hW hq
        (integrableBounded P (hq.comp hW) ⟨1, fun x => (norm_blockCharacter a (W x)).le⟩) hs).symm.trans
        (htests H a s hs)
    have hξ : ∀ᵐ x ∂P, (Λ (Y x) : Measure (H → I → Circle)) = ξ (Y x) := by
      filter_upwards [ae_all_iff.mpr hmom,
        ae_all_iff.mpr fun i : H => ae_all_iff.mpr fun a => hcoeff i a] with x hx hy
      apply congrArg ProbabilityMeasure.toMeasure
        (show Λ (Y x) = (⟨ξ (Y x), inferInstance⟩ : ProbabilityMeasure (H → I → Circle)) from ?_)
      apply blockLawUnique
      intro a
      change (∫ z, ∏ i : H, ((characterMonomial (z i) (a i) : Circle) : ℂ)
        ∂Measure.pi (fun i : H => κ (A i (Y x)))) = _
      rw [integral_fintype_prod_eq_prod (fun i (z : I → Circle) => ((characterMonomial z (a i) : Circle) : ℂ))]
      simp only [hy]
      exact (hx a).symm
    exact completedLawOfKernelAE P hY hW hΛ hξ
  refine ⟨K, hK, fun h => ?_, hblock⟩
  let i : ({h} : Finset ℤ) := ⟨h, Finset.mem_singleton_self h⟩
  have hm := mapCompletedLaw (hblock {h}) (measurable_pi_apply i)
  have he (x : Ω) : (finiteKernelProduct (fun x h => K (A h (Y x))) {h} x).map
      (fun z => z i) = K (A h (Y x)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    classical
    change (Measure.pi (fun i : ({h} : Finset ℤ) =>
        (K (A i (Y x)) : Measure (I → Circle)))).map (Function.eval i) = _
    simpa [i] using Measure.pi_map_eval
      (fun i : ({h} : Finset ℤ) => (K (A i (Y x)) : Measure (I → Circle))) i
  change @IsConditionalLaw _ _ mΩ _ P B
    ((fun z => z i) ∘ fun x (j : ({h} : Finset ℤ)) => F x j)
    (fun x => K (A h (Y x)))
  simpa only [he] using hm

private theorem stationaryMarginal {X : Type*} [MeasurableSpace X]
    (μ : ProcessLaw X) (hμ : ShiftLimits.ProcessSpec.Stationary μ) (h : ℤ) :
    (μ : Measure (Path X)).map (fun x => x h) = (μ : Measure (Path X)).map (fun x => x 0) := by
  let P : Measure (Path X) := μ
  have hshift := (ShiftLimits.stationary_iff_measurePreserving μ).mp hμ
  have hstep (j : ℤ) : P.map (fun x => x (j + 1)) = P.map (fun x => x j) := by
    exact (Measure.map_map (measurable_pi_apply j) hshift.measurable).symm.trans
      (congrArg (fun Q : Measure (Path X) => Q.map (fun x => x j)) hshift.map_eq)
  induction h using Int.induction_on with
  | zero => rfl
  | succ j hj => exact (hstep j).trans hj
  | pred j hj =>
    rw [← hstep (- (j : ℤ) - 1), sub_add_cancel]
    exact hj

set_option maxHeartbeats 1200000 in
theorem characterMoments : characterMomentsStatement := by
  classical
  intro I E _ _ _ _ _ N f d c m obs μ hInv hL hstable hd hm hlim P B A F
  let J := CharacterMomentsSpec.Admissible N f
  let Ω := Sample I J E
  letI : MeasurableSpace (Sample I J E) := Prod.instMeasurableSpace
  let Y : Ω → BackgroundSpec.Point J := Prod.fst
  let site (h : ℤ) (y : BackgroundSpec.Point J) := BackgroundSpec.expandBackground y h
  have hs (h : ℤ) : Measurable (site h) :=
    (measurable_pi_apply h).comp measurableExpandBackground
  have hF (h : ℤ) : Measurable (fun x => F x h) :=
    (measurable_pi_apply h).comp measurable_snd.fst.fst
  have htests {k : ℕ} (h : Fin k → ℤ) (a : Fin k → CharacterExponent I)
      (hh : Function.Injective h) :=
    mixedTests N f d c m obs μ hInv hL hstable hd hm hlim h a hh
  constructor
  · intro k h a hh
    let u (x : Ω) : ℂ := ∏ i, ((characterMonomial (F x (h i)) (a i) : Circle) : ℂ)
    let v (y : BackgroundSpec.Point J) : ℂ := ∏ i, coefficient d c m (a i) (site (h i) y)
    have hu : Measurable u := Finset.measurable_prod _ fun i _ =>
      (continuous_circleCharacter (a i)).measurable.comp (hF (h i))
    have hv : Measurable v := Finset.measurable_prod _ fun i _ =>
      (measurableCoefficient d c m (a i)).comp (hs (h i))
    exact condExp_completed_of_tests P measurable_fst hu
      (integrableBounded P hu ⟨1, fun x => (norm_blockCharacter a (fun i => F x (h i))).le⟩) hv
      (integrableBounded P (hv.comp measurable_fst)
        (boundedProduct (w := fun i x => coefficient d c m (a i) (A x (h i))) (fun i =>
          let ⟨M, hM⟩ := coefficientBound (d := d) (c := c) (m := m) (a i)
          ⟨M, fun x => hM _⟩))) (htests h a hh)
  · apply kernelFromMixedTests P Y site F (coefficient d c m) measurable_fst hs hF
      (measurableCoefficient d c m) (coefficientBound (d := d) (c := c) (m := m))
    · let R := ExtractSpec.expandMarks ∘ (@regroup I J E)
      let code (s : ResidueSpecs.profiniteIntValue × ℝ ×
          (I → Circle) × (J → Circle) × (J → Circle)) :
          BackgroundSpec.Site J × (I → Circle) :=
        ((s.1, s.2.1, s.2.2.2.2), s.2.2.1)
      have hcode : Measurable code := by unfold code; fun_prop
      have hR : Measurable R := (continuous_expandMarks.comp continuous_regroup).measurable
      have hμ := ShiftLimits.stationary_symbolCoding (expandedStationary N f Subtype.val d obs μ hlim) hcode
      intro h
      have hh := stationaryMarginal _ hμ h
      simp only [ProbabilityMeasure.toMeasure_map] at hh
      rw [Measure.map_map (measurable_pi_apply h) (ShiftLimits.measurable_symbolCoding hcode),
        Measure.map_map (measurable_pi_apply 0) (ShiftLimits.measurable_symbolCoding hcode),
        Measure.map_map ((measurable_pi_apply h).comp (ShiftLimits.measurable_symbolCoding hcode)) hR,
        Measure.map_map ((measurable_pi_apply 0).comp (ShiftLimits.measurable_symbolCoding hcode)) hR] at hh
      exact hh
    · intro H a s hs'
      let e := (Fintype.equivFin H).symm
      let h (i : Fin (Fintype.card H)) := (e i).val
      have hh : Function.Injective h := Subtype.val_injective.comp e.injective
      have he (w : H → ℂ) : ∏ i, w (e i) = ∏ i, w i := Fintype.prod_equiv e _ _ (fun _ => rfl)
      have ht := htests h (a ∘ e) hh s hs'
      refine Eq.trans ?_ (ht.trans ?_)
      · apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          (he (fun i => ((characterMonomial (F x i) (a i) : Circle) : ℂ))).symm
      · apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          he (fun i => coefficient d c m (a i) (site i (Y x)))

end
end ArithmeticShiftLaws
