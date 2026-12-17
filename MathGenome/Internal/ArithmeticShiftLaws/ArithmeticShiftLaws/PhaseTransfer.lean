import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseTransfer
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.VaryingPhases
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxRule
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators

namespace ArithmeticShiftLaws

open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec (symbolCoding)
open ComplexShiftLimits.EntropySpec
open VaryingPhasesSpec PhaseTransferSpec

noncomputable section
open Classical

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 1024

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

open private map_map ordinary_center from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
open private empiricalMap measurableCode continuousCode expandedPhasesTight
  probMapCongr from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.VaryingPhases
open private map_ordinary from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxRule
open private stationary_map from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

private theorem liftPrefixAverage_le (N : ℕ+) (d : ℕ+) (e : ℕ → ℝ)
    (he : ∀ n, 0 ≤ e n) :
    CoreSpec.prefixAverage N (fun n => ShiftLawSpec.divisibilityLift d e n) ≤
      CoreSpec.prefixAverage N e := by
  unfold CoreSpec.prefixAverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  let S := (Finset.Icc 1 (N : ℕ)).filter (fun n => (d : ℕ) ∣ n)
  calc
    _ = ∑ n ∈ S, e (n / (d : ℕ)) := by
      simp only [S, Finset.sum_filter, ShiftLawSpec.divisibilityLift]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_injOn (fun n => n / (d : ℕ))
      · intro n hn m hm h
        have hd₁ := (Finset.mem_filter.mp hn).2
        have hd₂ := (Finset.mem_filter.mp hm).2
        exact (Nat.div_mul_cancel hd₁).symm.trans
          ((congrArg (fun t : ℕ => t * (d : ℕ)) h).trans (Nat.div_mul_cancel hd₂))
      · intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hn, hd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
        apply Finset.mem_Icc.mpr
        have hquot := Nat.div_mul_cancel hd
        have hpos : 0 < n / (d : ℕ) := by
          by_contra! h
          have hz : n / (d : ℕ) = 0 := Nat.eq_zero_of_le_zero h
          rw [hz, zero_mul] at hquot
          omega
        exact ⟨Nat.succ_le_of_lt hpos, (Nat.div_le_self _ _).trans hn₂⟩
      · intro _ _
        rfl
      · intro n _ _
        exact he n

private theorem liftTestError {E : Type*} [Zero E] (N d : ℕ+) (F : ℕ → E)
    (ψ : E → ℂ) (G : ℕ → ℂ) :
    CoreSpec.prefixAverage N (fun n =>
      ‖ψ (ShiftLawSpec.divisibilityLift d F n) -
        (ψ 0 + ShiftLawSpec.divisibilityLift d G n)‖) ≤
    CoreSpec.prefixAverage N (fun n => ‖ψ (F n) - ψ 0 - G n‖) := by
  convert liftPrefixAverage_le N d (fun n => ‖ψ (F n) - ψ 0 - G n‖)
    (fun _ => norm_nonneg _) using 2
  funext n
  by_cases h : (d : ℕ) ∣ n
  · simp [ShiftLawSpec.divisibilityLift, h, sub_sub]
  · simp [ShiftLawSpec.divisibilityLift, h]

private theorem mapProdDirac {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProbabilityMeasure A) (c : B) :
    μ.prod (diracProba c) = μ.map (fun x => (x, c)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (μ : Measure A).prod (Measure.dirac c) = (μ.map (fun x => (x, c)) : Measure (A × B))
  rw [ProbabilityMeasure.toMeasure_map, Measure.prod_dirac]

/-- Freeze bounded coefficients on a further subsequence while retaining the phase law. -/
private theorem finitePhaseCombinationProduct
    {E : Type} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {k b : ℕ} (hP : FixedProblemSpec.fixedPhaseProductValue)
    (N : ℕ → ℕ+) (v : ℕ → Fin k → CoreSpec.Phase)
    (hv : ∀ j i, CoreSpec.IsMultiplicative (v j i))
    (c : ℕ → Fin b → ℂ) (C : ℝ) (hc : ∀ j i, ‖c j i‖ ≤ C)
    (f : (Fin b → ℂ) × LiftedPhaseLetter k → E) (hf : Continuous f)
    (d : E) (hd : ∀ a, f (a, (1, 0)) = d)
    (ν : ProcessLaw E)
    (hν : ShiftLawSpec.IsOrdinaryShiftLimit d
      (fun j n => f (c j, liftedPhaseRow (v j) n)) N ν) :
    ConditionalLawSpec.hasConditionalProductValue.{0, 0} ν := by
  obtain ⟨φ, hφ, hN, hν⟩ := hν
  let laws j := ShiftLawSpec.expandedMarkedEmpiricalLaw (1, 0)
    (liftedPhaseRow (v (φ j))) (N (φ j))
  obtain ⟨s, μ, hs, hμ⟩ := Extract.probabilitySubsequence laws
    (expandedPhasesTight (v ∘ φ) (N ∘ φ))
  let θ := φ ∘ s
  obtain ⟨a, _, t, ht, ha⟩ := (isCompact_univ_pi
    (fun _ : Fin b => isCompact_closedBall (0 : ℂ) C)).tendsto_subseq
      (x := c ∘ θ) (fun j i _ => by simpa using hc (θ j) i)
  let code (x : Path (ResidueSpecs.profiniteIntValue × ℝ × LiftedPhaseLetter k) ×
      (Fin b → ℂ)) : Path E := fun h => f (x.2, (x.1 h).2.2)
  have hcode : Continuous code := continuous_pi fun h => hf.comp
    (continuous_snd.prodMk (continuous_snd.snd.comp ((continuous_apply h).comp continuous_fst)))
  have hpair := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((hμ.comp ht.tendsto_atTop).prodMk_nhds
      (continuous_diracProba.continuousAt.tendsto.comp ha))
  have hconv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hpair hcode
  have hlim : Tendsto
      (fun j => ShiftLawSpec.ordinaryEmpiricalLaw d
        (fun n => f (c (θ (t j)), liftedPhaseRow (v (θ (t j))) n)) (N (θ (t j))))
      atTop (𝓝 (μ.map (symbolCoding (fun x => f (a, x.2.2))))) := by
    change Tendsto (fun j => ((laws (s (t j))).prod (diracProba (c (θ (t j))))).map code)
      atTop (𝓝 ((μ.prod (diracProba a)).map code)) at hconv
    rw [mapProdDirac] at hconv
    rw [map_map _ (show Measurable (fun x : Path
      (ResidueSpecs.profiniteIntValue × ℝ × LiftedPhaseLetter k) => (x, a)) from
        measurable_id.prodMk measurable_const) hcode.measurable] at hconv
    apply hconv.congr
    intro j
    rw [mapProdDirac]
    rw [map_map _ (show Measurable (fun x : Path
      (ResidueSpecs.profiniteIntValue × ℝ × LiftedPhaseLetter k) => (x, c (θ (t j)))) from
        measurable_id.prodMk measurable_const) hcode.measurable]
    change (laws (s (t j))).map (symbolCoding (fun x => f (c (θ (t j)), x.2.2))) = _
    let read (x : ResidueSpecs.profiniteIntValue × ℝ × LiftedPhaseLetter k) :=
      f (c (θ (t j)), x.2.2)
    change (laws (s (t j))).map (symbolCoding read) = _
    rw [show laws (s (t j)) = ShiftLawSpec.expandedMarkedEmpiricalLaw (1, 0)
      (liftedPhaseRow (v (θ (t j)))) (N (θ (t j))) from rfl,
      ShiftLawSpec.expandedMarkedEmpiricalLaw,
      empiricalMap read (hf.measurable.comp (measurable_const.prodMk measurable_snd.snd))]
    apply congrArg (fun r => empiricalLaw r (N (θ (t j))))
    funext z
    by_cases hz : 0 < z <;> simp [CoreSpec.signedExtension, hz, read, hd]
  have he := tendsto_nhds_unique (hν.comp (hs.comp ht).tendsto_atTop) hlim
  rw [he]
  apply varyingPhaseProductProjected hP v hv N _ (hf.comp (continuous_const.prodMk continuous_snd.snd))
  refine ⟨θ, hφ.comp hs, hN.comp hs.tendsto_atTop, ?_⟩
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
    (continuousCode (hf.comp (continuous_const.prodMk continuous_snd.snd)))

private theorem centerError_le {E : Type} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (C : ℝ) (hC : ∀ x y : E, dist x y ≤ C)
    (N : ℕ+) (d : ℕ → E) (a : ℕ → ℕ → E) (j : ℕ) {ε η : ℝ}
    (hε : 0 < ε) (_hη : 0 ≤ η)
    (havg : CoreSpec.prefixAverage N (fun n => dist (a (j + 1) n) (a 0 n)) ≤ ε * η) :
    (ShiftLawSpec.jointEmpiricalLaw d a N : Measure (Path (ℕ → E)))
      {x | ε < dist (x 0 (j + 1)) (x 0 0)} ≤ ENNReal.ofReal η := by
  let g (n : ℕ) := dist (a (j + 1) n) (a 0 n)
  let P : Measure ℕ := (ShiftLimits.ProcessSpec.uniformPrefix N : Measure ℕ)
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (ShiftLimits.ProcessSpec.uniformPrefix N : Measure ℕ))
  have hg : Integrable g P := (integrable_const C).mono (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun n => by
      simpa only [g, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, abs_of_nonneg
        ((dist_nonneg : 0 ≤ dist (a (j + 1) n) (a 0 n)).trans (hC _ _))] using
          hC (a (j + 1) n) (a 0 n))
  have h := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := g) (Eventually.of_forall fun _ => dist_nonneg) hg ε
  change _ ≤ ∫ x, g x ∂(CoreSpec.uniformPrefix N N.pos : Measure ℕ) at h
  rw [← ArithmeticShiftLaws.prefixAverage_eq_integral N N.pos g] at h
  have hbound : P {n | ε ≤ g n} ≤ ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_mul_le_mul_left (h.trans havg) hε
  refine le_trans ?_ hbound
  have hS : MeasurableSet {x : ℕ → E | ε < dist (x (j + 1)) (x 0)} :=
    measurableSet_lt measurable_const ((measurable_pi_apply _).dist (measurable_pi_apply _))
  have he : (marginal 0 (ShiftLawSpec.ordinaryEmpiricalLaw d (fun n i => a i n) N) :
      Measure (ℕ → E)) {x | ε < dist (x (j + 1)) (x 0)} =
      (ShiftLawSpec.jointEmpiricalLaw d a N : Measure (Path (ℕ → E)))
        {x | ε < dist (x 0 (j + 1)) (x 0 0)} := by
    unfold marginal
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_pi_apply 0) hS]
    rfl
  rw [← he, ordinary_center d _ N hS]
  apply measure_mono
  intro n hn
  change ε ≤ dist (a (j + 1) n) (a 0 n)
  exact le_of_lt hn

private theorem tightFiniteLetters {m : ℕ} (N : ℕ → ℕ+) (d : Fin m → ℂ)
    (a : ℕ → ℕ → Fin m → ℂ) (B : Fin m → ℝ)
    (hB : ∀ j n i, 0 < n → ‖a j n i‖ ≤ B i) :
    ExtractSpec.TightLaws
      (fun j => marginal 0 (ShiftLawSpec.ordinaryEmpiricalLaw d (a j) (N j))) := by
  let K := (Set.univ : Set (Fin m)).pi (fun i => Metric.closedBall (0 : ℂ) (B i))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  unfold ExtractSpec.TightLaws
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨j, rfl⟩
  rw [ordinary_center _ _ _ hK.measurableSet.compl]
  apply (ae_iff.mp ?_).le.trans hε.le
  apply ae_cond_of_forall_mem (measurableSet_Icc (α := ℕ))
  intro n hn
  change a j n ∈ K
  intro i _
  exact Metric.mem_closedBall.mpr (by simpa using hB j n i hn.1)

private structure LiftedTerms (m : ℕ) where
  length : Fin m → ℕ
  coeff : ∀ i, ℕ → Fin (length i) → ℂ
  phase : ∀ i, ℕ → Fin (length i) → CoreSpec.Phase
  coeffBound : ∀ i j a, ‖coeff i j a‖ ≤ (length i : ℝ)
  multiplicative : ∀ i j a, CoreSpec.IsMultiplicative (phase i j a)

private def combination {m : ℕ} (A : LiftedTerms m) (D : Fin m → ℕ+)
    (b : Fin m → ℂ) (j n : ℕ) (i : Fin m) : ℂ :=
  b i + ∑ a : Fin (A.length i),
    A.coeff i j a * ShiftLawSpec.divisibilityLift (D i) (fun u => (A.phase i j a u : ℂ)) n

private theorem combinationBound {m : ℕ} (A : LiftedTerms m) (D : Fin m → ℕ+)
    (b : Fin m → ℂ) (j n : ℕ) (i : Fin m) :
    ‖combination A D b j n i‖ ≤ ‖b i‖ + (A.length i : ℝ) * (A.length i : ℝ) := by
  unfold combination
  apply (norm_add_le _ _).trans
  gcongr
  calc
    _ ≤ ∑ a : Fin (A.length i), ‖A.coeff i j a *
        ShiftLawSpec.divisibilityLift (D i) (fun u => (A.phase i j a u : ℂ)) n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a : Fin (A.length i), (A.length i : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      unfold ShiftLawSpec.divisibilityLift
      split
      · simpa [norm_mul] using A.coeffBound i j a
      · simp
    _ = _ := by simp [nsmul_eq_mul]

private theorem combinationPrefixProduct {m l : ℕ} (hP : FixedProblemSpec.fixedPhaseProductValue)
    (A : Fin l → LiftedTerms m) (D : Fin m → ℕ+) (b : Fin m → ℂ) (N : ℕ → ℕ+)
    (μ : ProcessLaw (Fin l → Fin m → ℂ))
    (hμ : ShiftLawSpec.IsOrdinaryShiftLimit (fun _ => b)
      (fun j n a => combination (A a) D b j n) N μ) :
    ConditionalLawSpec.hasConditionalProductValue.{0, 0} μ := by
  let I := Σ a : Fin l, Σ i : Fin m, Fin ((A a).length i)
  let e := Fintype.equivFin I
  let v (j : ℕ) (s : Fin (Fintype.card I)) := (A (e.symm s).1).phase (e.symm s).2.1 j (e.symm s).2.2
  let c (j : ℕ) (s : Fin (Fintype.card I)) := (A (e.symm s).1).coeff (e.symm s).2.1 j (e.symm s).2.2
  let f (x : (Fin (Fintype.card I) → ℂ) × LiftedPhaseLetter (Fintype.card I))
      (a : Fin l) (i : Fin m) :=
    b i + ∑ t : Fin ((A a).length i), x.1 (e ⟨a, i, t⟩) * x.2.2 (e ⟨a, i, t⟩) (D i)
  have hf : Continuous f := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro i
    exact continuous_const.add (continuous_finsetSum _ fun t _ =>
      ((continuous_apply _).comp continuous_fst).mul
        ((continuous_apply _).comp ((continuous_apply _).comp continuous_snd.snd)))
  refine finitePhaseCombinationProduct hP N v (fun j s =>
    (A (e.symm s).1).multiplicative (e.symm s).2.1 j (e.symm s).2.2)
    c (∑ a : Fin l, ∑ i : Fin m, ((A a).length i : ℝ)) ?_ f hf (fun _ => b) ?_ μ ?_
  · intro j s
    apply ((A (e.symm s).1).coeffBound (e.symm s).2.1 j (e.symm s).2.2).trans
    exact (Finset.single_le_sum (f := fun i : Fin m => ((A (e.symm s).1).length i : ℝ))
      (fun i _ => by positivity) (Finset.mem_univ (e.symm s).2.1)).trans
        (Finset.single_le_sum (f := fun a : Fin l => ∑ i : Fin m, ((A a).length i : ℝ))
          (fun a _ => Finset.sum_nonneg fun i _ => by positivity) (Finset.mem_univ (e.symm s).1))
  · intro u
    funext a i
    simp [f]
  · have he (a : Fin l) (i : Fin m) (t : Fin ((A a).length i)) :
        e.symm (e ⟨a, i, t⟩) = ⟨a, i, t⟩ := e.symm_apply_apply _
    have hr : (fun j n => f (c j, liftedPhaseRow (v j) n)) =
        (fun j n a => combination (A a) D b j n) := by
      funext j n a i
      unfold f combination liftedPhaseRow
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      have hcoeff : c j (e ⟨a, i, t⟩) = (A a).coeff i j t :=
        congrArg (fun u : I => (A u.1).coeff u.2.1 j u.2.2) (he a i t)
      have hphase : v j (e ⟨a, i, t⟩) = (A a).phase i j t :=
        congrArg (fun u : I => (A u.1).phase u.2.1 j u.2.2) (he a i t)
      change c j (e ⟨a, i, t⟩) * ShiftLawSpec.divisibilityLift (D i)
        (fun u => (v j (e ⟨a, i, t⟩) u : ℂ)) n = _
      rw [hcoeff, hphase]
    rw [hr]
    exact hμ

/-- Use a bounded product metric so the approximation rule applies at every error scale. -/
private theorem phaseProductOfFiniteTests {m : ℕ} (hP : FixedProblemSpec.fixedPhaseProductValue)
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (T : ℕ → ℕ → Fin m → ℂ) (B : Fin m → ℝ)
    (hB : ∀ j n i, 0 < n → ‖T j n i‖ ≤ B i)
    (D : Fin m → ℕ+) (b d : Fin m → ℂ)
    (hA : ∀ η : ℝ, 0 < η → ∃ A : LiftedTerms m, ∀ᶠ j in atTop, ∀ i,
      CoreSpec.prefixAverage (N j) (fun n => ‖T j n i - combination A D b j n i‖) ≤ η)
    (μ : ProcessLaw (Fin m → ℂ)) (hμ : ShiftLawSpec.IsOrdinaryShiftLimit d T N μ) :
    ConditionalLawSpec.hasConditionalProductValue.{0, 0} μ := by
  let Metr : MetricSpace (Fin m → ℂ) := PiCountable.metricSpace
  let := Metr
  let Dst := @dist (Fin m → ℂ) Metr.toDist
  let η (a : ℕ) : ℝ := 1 / ((a : ℝ) + 1)
  choose A hA using fun a : ℕ => hA (η a) (by dsimp [η]; positivity)
  let ds : ℕ → Fin m → ℂ := fun a => if a = 0 then d else b
  let rows (j a n : ℕ) : Fin m → ℂ :=
    Nat.casesOn a (T j n) (fun r => combination (A r) D b j n)
  let C := ∑ i : Fin m, (2⁻¹ : ℝ) ^ Encodable.encode i
  have hd (x y : Fin m → ℂ) :
      Dst x y = ∑ i : Fin m, min ((2⁻¹ : ℝ) ^ Encodable.encode i) (dist (x i) (y i)) := by
    change (∑' i : Fin m, min ((2⁻¹ : ℝ) ^ Encodable.encode i) (dist (x i) (y i))) = _
    exact tsum_fintype _
  have hC (x y : Fin m → ℂ) : Dst x y ≤ C := by
    rw [hd]
    exact Finset.sum_le_sum fun _ _ => min_le_left _ _
  refine @ApproxRule.conditionalProduct.{0, 0} (Fin m → ℂ) Metr _ _ _
    ⟨C, hC⟩ N ds rows hN ?_ ?_ μ ?_
  · constructor
    · intro a
      cases a with
      | zero => exact tightFiniteLetters N d T B hB
      | succ a =>
        exact tightFiniteLetters N b (fun j n => combination (A a) D b j n)
          (fun i => ‖b i‖ + ((A a).length i : ℝ) * ((A a).length i : ℝ))
          (fun j n i _ => combinationBound (A a) D b j n i)
    · intro ε hε δ hδ
      obtain ⟨q, hq, hqδ⟩ : ∃ q : ℝ, 0 < q ∧ ENNReal.ofReal q ≤ δ := by
        by_cases h : δ = ∞
        · exact ⟨1, by norm_num, h ▸ le_top⟩
        · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' h,
            (ENNReal.ofReal_toReal h).le⟩
      have ht : Tendsto (fun a => (m : ℝ) * η a) atTop (𝓝 0) := by
        simpa [η] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (m : ℝ)
      filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hε hq))] with a ha
      filter_upwards [hA a] with j hj
      apply (@centerError_le (Fin m → ℂ) Metr _ _ _ C hC (N j) ds (rows j) a ε q hε hq.le ?_).trans hqδ
      change CoreSpec.prefixAverage (N j)
        (fun n => Dst (combination (A a) D b j n) (T j n)) ≤ ε * q
      calc
        _ ≤ CoreSpec.prefixAverage (N j) (fun n =>
            ∑ i : Fin m, ‖T j n i - combination (A a) D b j n i‖) := by
          unfold CoreSpec.prefixAverage
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply Finset.sum_le_sum
          intro n _
          rw [hd]
          apply Finset.sum_le_sum
          intro i _
          exact (min_le_right _ _).trans (by rw [dist_comm, dist_eq_norm])
        _ = ∑ i : Fin m, CoreSpec.prefixAverage (N j)
            (fun n => ‖T j n i - combination (A a) D b j n i‖) := by
          simp only [CoreSpec.prefixAverage, ← Finset.sum_div]
          rw [Finset.sum_comm]
        _ ≤ ∑ _i : Fin m, η a := Finset.sum_le_sum fun i _ => hj i
        _ ≤ ε * q := by simpa [nsmul_eq_mul] using ha.le
  · intro n ν hν
    exact combinationPrefixProduct hP (fun a => A a.val) D b N ν (by
      simpa [ds, rows] using hν)
  · simpa [ds, rows] using hμ

private theorem approximateFiniteLiftTests {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)]
    {m : ℕ} (N : ℕ → ℕ+) (F : ℕ → (i : ℕ) → ℕ → E i)
    (i : Fin m → ℕ) (D : Fin m → ℕ+) (ψ : (s : Fin m) → (BoundedContinuousFunction (E (i s)) ℂ))
    (h : ∀ s, PhaseClassSpec.IsPhaseApproximable (fun j => (N j : ℕ))
      (fun j n => ψ s (F j (i s) n) - ψ s 0)) (η : ℝ) (hη : 0 < η) :
    ∃ A : LiftedTerms m, ∀ᶠ j in atTop, ∀ s,
      CoreSpec.prefixAverage (N j) (fun n => ‖ψ s (ShiftLawSpec.divisibilityLift (D s) (F j (i s)) n)
        - combination A D (fun s => ψ s 0) j n s‖) ≤ η := by
  choose M c v hc hv herr using (fun s => (h s).2 η hη)
  let A : LiftedTerms m := ⟨M, c, v, hc, hv⟩
  refine ⟨A, ?_⟩
  have he (s : Fin m) := eventually_lt_of_limsup_lt (herr s) (by
    let B := ‖ψ s‖ + ‖ψ s 0‖ + (M s : ℝ) * (M s : ℝ)
    refine ⟨B, eventually_map.mpr (Eventually.of_forall fun j => ?_)⟩
    change CoreSpec.prefixAverage (N j) (fun n =>
      ‖ψ s (F j (i s) n) - ψ s 0 - ∑ a : Fin (M s), c s j a * (v s j a n : ℂ)‖) ≤ B
    unfold CoreSpec.prefixAverage
    apply (div_le_iff₀ (by exact_mod_cast (N j).pos : 0 < ((N j : ℕ) : ℝ))).mpr
    calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 (N j : ℕ), B := by
        apply Finset.sum_le_sum
        intro n _
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_sub_le _ _).trans (add_le_add_left ((ψ s).norm_coe_le_norm _) _)
        · refine (norm_sum_le _ _).trans ?_
          calc
            _ ≤ ∑ _a : Fin (M s), (M s : ℝ) := by
              apply Finset.sum_le_sum
              intro a _
              simpa [norm_mul] using hc s j a
            _ = _ := by simp [nsmul_eq_mul]
      _ = _ := by simp [nsmul_eq_mul, mul_comm])
  rw [Filter.eventually_all]
  intro s
  filter_upwards [he s] with j hj
  refine le_trans ?_ hj.le
  have hh (n : ℕ) : combination A D (fun s => ψ s 0) j n s =
      ψ s 0 + ShiftLawSpec.divisibilityLift (D s)
        (fun n => ∑ a : Fin (M s), c s j a * (v s j a n : ℂ)) n := by
    by_cases hn : (D s : ℕ) ∣ n <;>
      simp [combination, A, ShiftLawSpec.divisibilityLift, hn]
  simp only [hh]
  exact liftTestError (N j) (D s) (F j (i s)) (ψ s)
    (fun n => ∑ a : Fin (M s), c s j a * (v s j a n : ℂ))

private theorem mapShiftLimit {E F : Type}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
    (f : E → F) (hf : Continuous f) (d : E) (T : ℕ → ℕ → E) (N : ℕ → ℕ+)
    (μ : ProcessLaw E) (hμ : ShiftLawSpec.IsOrdinaryShiftLimit d T N μ) :
    ShiftLawSpec.IsOrdinaryShiftLimit (f d) (fun j n => f (T j n)) N
      (μ.map (symbolCoding f)) := by
  obtain ⟨φ, hφ, hN, hμ⟩ := hμ
  refine ⟨φ, hφ, hN, ?_⟩
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ (continuousCode hf)
  apply h.congr
  intro j
  change (ShiftLawSpec.ordinaryEmpiricalLaw d (T (φ j)) (N (φ j))).map (symbolCoding f) =
    ShiftLawSpec.ordinaryEmpiricalLaw (f d) (fun n => f (T (φ j) n)) (N (φ j))
  exact map_ordinary f hf.measurable d (T (φ j)) (N (φ j))

private def squash (z : ℂ) : ℂ := z / ((1 + ‖z‖ : ℝ) : ℂ)

private theorem continuousSquash : Continuous squash := by
  unfold squash
  exact continuous_id.div (Complex.continuous_ofReal.comp (continuous_const.add continuous_norm))
    (fun z => Complex.ofReal_ne_zero.mpr (by positivity))

private theorem normSquash (z : ℂ) : ‖squash z‖ = ‖z‖ / (1 + ‖z‖) := by
  rw [squash, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private theorem squashInjective : Function.Injective squash := by
  intro z w h
  have he := congrArg norm h
  simp only [normSquash] at he
  have hzw : ‖z‖ = ‖w‖ := by
    have he' := (div_eq_div_iff (show 1 + ‖z‖ ≠ 0 by positivity)
      (show 1 + ‖w‖ ≠ 0 by positivity)).mp he
    linarith
  unfold squash at h
  rw [hzw] at h
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (by positivity))).mp h

private theorem normSquash_le (z : ℂ) : ‖squash z‖ ≤ 1 := by
  rw [normSquash, div_le_iff₀ (by positivity)]
  linarith

private def boundedSquash {E : Type} [TopologicalSpace E] (l : E → ℂ) (hl : Continuous l) :
    BoundedContinuousFunction E ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨squash ∘ l, continuousSquash.comp hl⟩ 2 fun x y => by
    change dist (squash (l x)) (squash (l y)) ≤ 2
    simpa only [mul_one] using
      BoundedContinuousFunction.dist_le_two_norm' normSquash_le (l x) (l y)

section
variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  [∀ i, FiniteDimensional ℂ (E i)]

private abbrev Readings (E : ℕ → Type) := (i : ℕ) → ℕ+ → E i

private abbrev ReadingIndex (E : ℕ → Type) [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℂ (E i)] := Σ i : ℕ, ℕ+ × Fin (Module.finrank ℂ (E i))

private def readingTest (s : ReadingIndex E) : BoundedContinuousFunction (E s.1) ℂ :=
  boundedSquash (fun a => (Module.finBasis ℂ (E s.1)).equivFunL a s.2.2)
    ((continuous_apply _).comp (Module.finBasis ℂ (E s.1)).equivFunL.continuous)

/-- Enumerate bounded scalar tests of the finite-dimensional coordinates. -/
private def testData (n : ℕ) : Σ i : ℕ, ℕ+ × BoundedContinuousFunction (E i) ℂ :=
  match Encodable.decode (α := ReadingIndex E) n with
  | none => ⟨0, 1, 0⟩
  | some s => ⟨s.1, s.2.1, readingTest s⟩

private def testIndex (n : ℕ) : ℕ × ℕ+ :=
  ((testData (E := E) n).1, (testData (E := E) n).2.1)

private def indexedTest (n : ℕ) :
    BoundedContinuousFunction (E (testIndex (E := E) n).1) ℂ :=
  (testData (E := E) n).2.2

private def testReading (x : Readings E) (n : ℕ) : ℂ :=
  indexedTest n (x (testIndex (E := E) n).1 (testIndex (E := E) n).2)

private theorem continuousTestReading : Continuous (testReading (E := E)) :=
  continuous_pi fun n => (indexedTest n).continuous.comp
    ((continuous_apply _).comp (continuous_apply _))

private theorem injectiveTestReading : Function.Injective (testReading (E := E)) := by
  intro x y h
  funext i d
  apply (Module.finBasis ℂ (E i)).equivFunL.injective
  funext v
  let s : ReadingIndex E := ⟨i, d, v⟩
  have hh := congrFun h (Encodable.encode s)
  have hs : testData (E := E) (Encodable.encode s) = ⟨s.1, s.2.1, readingTest s⟩ := by
    unfold testData
    rw [show Encodable.decode (α := ReadingIndex E) (Encodable.encode s) = some s
      from Encodable.encodek s]
  have eval (z : Readings E) : testReading (E := E) z (Encodable.encode s) =
      readingTest s (z i d) :=
    congrArg (fun u : Σ i : ℕ, ℕ+ × BoundedContinuousFunction (E i) ℂ =>
      u.2.2 (z u.1 u.2.1)) hs
  rw [eval x, eval y] at hh
  exact squashInjective hh

local instance (i : ℕ) : PolishSpace (E i) :=
  (Module.finBasis ℂ (E i)).equivFunL.toHomeomorph.isClosedEmbedding.polishSpace

variable [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]

private theorem ordinaryLiftProduct (hP : FixedProblemSpec.fixedPhaseProductValue)
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (F : ℕ → (i : ℕ) → ℕ → E i) (divisor : ℕ → ℕ+ → ℕ+)
    (hF : ∀ i, PhaseClassSpec.PhaseApproximationTests (fun j => (N j : ℕ)) (fun j => F j i))
    (d : Readings E) (μ : ProcessLaw (Readings E))
    (hμ : ShiftLawSpec.IsOrdinaryShiftLimit d
      (fun j n i a => ShiftLawSpec.divisibilityLift (divisor i a) (F j i) n) N μ) :
    ConditionalLawSpec.hasConditionalProductValue.{0, 0} μ := by
  let enc := testReading (E := E)
  have hc : Continuous enc := continuousTestReading
  have he := hc.measurableEmbedding injectiveTestReading
  let ν := μ.map (symbolCoding enc)
  have hva := mapShiftLimit enc hc d _ N μ hμ
  have hs := Extract.stationaryLimit _ _ N ν hva
  have hp (m : ℕ) : ConditionalLawSpec.hasConditionalProductValue.{0, 0}
      (ν.map (PrefixProductSpecs.prefixPath m)) := by
    let pr (x : ℕ → ℂ) (s : Fin m) := x s
    let i (s : Fin m) := (testIndex (E := E) s).1
    let D (s : Fin m) := divisor (i s) (testIndex (E := E) s).2
    let ψ (s : Fin m) : BoundedContinuousFunction (E (i s)) ℂ := indexedTest s
    let T (j n : ℕ) (s : Fin m) := ψ s (ShiftLawSpec.divisibilityLift (D s) (F j (i s)) n)
    have hp' := mapShiftLimit pr (continuous_pi fun s => continuous_apply s.val) _ _ N ν hva
    refine phaseProductOfFiniteTests hP N hN T (fun s => ‖ψ s‖) (fun j n s _ =>
      (ψ s).norm_coe_le_norm _) D (fun s => ψ s 0) (pr (enc d)) ?_ _ hp'
    apply approximateFiniteLiftTests N F i D ψ
    intro s
    exact hF (i s) (ψ s - BoundedContinuousFunction.const _ (ψ s 0))
  have hprod := KernelRecovery.countableVector.{0, 0} ν hs hp
  have hm : ν.map (symbolCoding he.invFun) = μ := by
    rw [map_map _ (measurableCode hc.measurable) (measurableCode he.measurable_invFun)]
    have hi : symbolCoding he.invFun ∘ symbolCoding enc = id := by
      funext x h
      exact he.leftInverse_invFun (x h)
    rw [hi]
    exact ProbabilityMeasure.toMeasure_injective ((ProbabilityMeasure.toMeasure_map _).trans Measure.map_id)
  rw [← hm]
  exact KernelRecovery.siteMap.{0, 0, 0} ν he.invFun he.measurable_invFun hprod

end

theorem ordinaryPhaseTransfer : ordinaryPhaseTransferStatement := by
  intro hP E _ _ _ _ _ N hN F divisor hF d μ hμ
  exact ordinaryLiftProduct hP N hN F divisor (fun i => (hF i).2) d μ hμ

open ResidueSpecs

private theorem expandedMarksEntropy {E : Type}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (d : E) (F : ℕ → ℕ → E) (N : ℕ → ℕ+) (μ : ProcessLaw (profiniteIntValue × ℝ × E))
    (hμ : ShiftLawSpec.IsExpandedMarkedShiftLimit d F N μ) :
    processEntropy (μ.map (symbolCoding (fun x => (x.1, x.2.1)))) = 0 := by
  obtain ⟨hmarked, _, hs, hmarks⟩ := Extract.expandedCollapse d F N μ hμ
  let marks (x : profiniteIntValue × ℝ × E) := (x.1, x.2.1)
  have hm : Measurable marks := measurable_fst.prodMk measurable_snd.fst
  have hz : μ.map (fun x => (x 0).1) =
      (⟨haarValue, inferInstance⟩ : ProbabilityMeasure profiniteIntValue) := by
    have hb := Extract.markedBaseLaw d F N (μ.map ExtractSpec.collapseMarks) hmarked
    have h₁ := congrArg (fun (p : ProbabilityMeasure (profiniteIntValue × ℝ)) => p.map Prod.fst) hb
    have hc : Measurable (ExtractSpec.collapseMarks (E := E)) := by
      unfold ExtractSpec.collapseMarks
      fun_prop
    have h₂ := map_map μ hc
      (measurable_fst : Measurable (Prod.fst : ExtractSpec.Marked E → _))
    change _ = μ.map (fun x => (x 0).1) at h₂
    rw [← h₂]
    have h₃ := map_map (μ.map ExtractSpec.collapseMarks)
      (measurable_fst.prodMk measurable_snd.fst) (measurable_fst :
        Measurable (Prod.fst : profiniteIntValue × ℝ → profiniteIntValue))
    change _ = (μ.map ExtractSpec.collapseMarks).map Prod.fst at h₃
    rw [← h₃, h₁]
    apply Subtype.ext
    refine (ProbabilityMeasure.toMeasure_map _).trans ?_
    change Measure.map Prod.fst (haarValue.prod positionMeasureValue) = haarValue
    let : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  change processEntropy (μ.map (symbolCoding marks)) = 0
  apply ComplexShiftLimits.processEntropyPairZero _
    (stationary_map hs (measurableCode hm) (Eventually.of_forall fun _ => rfl))
  · change processEntropy ((μ.map (symbolCoding marks)).map (symbolCoding Prod.fst)) = 0
    rw [map_map μ (measurableCode hm) (measurableCode measurable_fst)]
    let r (z : profiniteIntValue) : Path profiniteIntValue := fun h => translateValue h z
    have hr : Measurable r := measurable_pi_iff.mpr fun h =>
      ((continuous_id.add continuous_const : Continuous (translateValue h))).measurable
    have hz' : Measurable (fun x : Path (profiniteIntValue × ℝ × E) => (x 0).1) := by fun_prop
    rw [probMapCongr μ (f := symbolCoding Prod.fst ∘ symbolCoding marks)
      (g := r ∘ fun x => (x 0).1) (by
        filter_upwards [hmarks] with x hx
        funext h
        exact (hx h).1), ← map_map μ hz' hr, hz]
    exact EntropyRates.residueRateZero.2
  · change processEntropy ((μ.map (symbolCoding marks)).map (symbolCoding Prod.snd)) = 0
    rw [map_map μ (measurableCode hm) (measurableCode measurable_snd)]
    let u (x : Path (profiniteIntValue × ℝ × E)) := (x 0).2.1
    have hu : Measurable u := by unfold u; fun_prop
    let constant (z : ℝ) : Path ℝ := fun _ => z
    have hconstant : Measurable constant := measurable_pi_iff.mpr fun _ => measurable_id
    rw [probMapCongr μ (f := symbolCoding Prod.snd ∘ symbolCoding marks)
      (g := constant ∘ u) (by
        filter_upwards [hmarks] with x hx
        funext h
        exact (hx h).2), ← map_map μ hu hconstant]
    exact EntropyRates.constantRateZero _

theorem phaseTransfer : phaseTransferStatement := by
  intro hP E _ _ _ _ _ N hN F divisor hF d μ hμ
  let R := Readings E
  let T (j n : ℕ) (i : ℕ) (a : ℕ+) := ShiftLawSpec.divisibilityLift (divisor i a) (F j i) n
  let swap (x : profiniteIntValue × ℝ × R) : R × (profiniteIntValue × ℝ) :=
    (x.2.2, x.1, x.2.1)
  let un (x : R × (profiniteIntValue × ℝ)) : profiniteIntValue × ℝ × R :=
    (x.2.1, x.2.2, x.1)
  let ν := μ.map (symbolCoding swap)
  have hswap : Measurable swap := measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst)
  have hun : Measurable un := measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst)
  have hord : ShiftLawSpec.IsOrdinaryShiftLimit d T N (μ.map (symbolCoding fun x => x.2.2)) := by
    obtain ⟨φ, hφ, hNφ, hw⟩ := hμ
    refine ⟨φ, hφ, hNφ, ?_⟩
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw
      (continuousCode (continuous_snd.snd : Continuous (fun x : profiniteIntValue × ℝ × R => x.2.2)))
    apply hh.congr
    intro j
    change (ShiftLawSpec.expandedMarkedEmpiricalLaw d (T (φ j)) (N (φ j))).map
      (symbolCoding fun x => x.2.2) = ShiftLawSpec.ordinaryEmpiricalLaw d (T (φ j)) (N (φ j))
    exact empiricalMap (fun x : profiniteIntValue × ℝ × R => x.2.2) measurable_snd.snd _ _
  have hx := ordinaryLiftProduct hP N hN F divisor (fun i => (hF i).2) d _ hord
  have hs := (Extract.expandedCollapse d T N μ hμ).2.2.1
  have hs' : Stationary ν :=
    stationary_map hs (measurableCode hswap) (Eventually.of_forall fun _ => rfl)
  have hfst : firstProcessMarginal ν = μ.map (symbolCoding fun x => x.2.2) :=
    map_map μ (measurableCode hswap) (measurableCode measurable_fst)
  have hsnd : secondProcessMarginal ν = μ.map (symbolCoding fun x => (x.1, x.2.1)) :=
    map_map μ (measurableCode hswap) (measurableCode measurable_snd)
  obtain ⟨_, _, _, hprod⟩ := KernelRecovery.adjoin.{0, 0, 0} ν hs'
    (hfst.symm ▸ hx) (hsnd.symm ▸ expandedMarksEntropy d T N μ hμ)
  have he : ν.map (symbolCoding un) = μ := by
    rw [map_map μ (measurableCode hswap) (measurableCode hun)]
    change μ.map id = μ
    exact ProbabilityMeasure.toMeasure_injective ((ProbabilityMeasure.toMeasure_map _).trans Measure.map_id)
  rw [← he]
  exact KernelRecovery.siteMap.{0, 0, 0} ν un hun hprod

private theorem uniformPrefixFilter (N : ℕ+) (p : ℕ → Prop) :
    (ShiftLimits.ProcessSpec.uniformPrefix N : Measure ℕ) {n | p n} =
    (((Finset.Icc 1 (N : ℕ)).filter p).card : ℝ≥0∞) / ((Finset.Icc 1 (N : ℕ)).card : ℝ≥0∞) := by
  let S := Finset.Icc 1 (N : ℕ)
  change uniformOn (Set.Icc 1 (N : ℕ)) {n | p n} = _
  rw [show Set.Icc 1 (N : ℕ) = (S : Set ℕ) by simp [S],
    ← uniformOn_inter_self S.finite_toSet]
  have he : (S : Set ℕ) ∩ {n | p n} = (S.filter p : Set ℕ) := by
    ext n
    simp
  rw [he, uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]

private theorem liftTail_le {E : Type} [NormedAddCommGroup E]
    (N d : ℕ+) (F : ℕ → E) {K : ℝ} (hK : 0 ≤ K) :
    (ShiftLimits.ProcessSpec.uniformPrefix N : Measure ℕ)
      {n | K < ‖ShiftLawSpec.divisibilityLift d F n‖} ≤
    (ShiftLimits.ProcessSpec.uniformPrefix N : Measure ℕ) {n | K < ‖F n‖} := by
  rw [uniformPrefixFilter, uniformPrefixFilter]
  apply ENNReal.div_le_div_right
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun n => n / (d : ℕ))
  · intro n hn
    obtain ⟨hr, ht⟩ := Finset.mem_filter.mp hn
    have hdiv : (d : ℕ) ∣ n := by
      by_contra hd
      simp [ShiftLawSpec.divisibilityLift, hd, not_lt.mpr hK] at ht
    have hn₁ : 1 ≤ n := (Finset.mem_Icc.mp hr).1
    have hn₂ : n ≤ N := (Finset.mem_Icc.mp hr).2
    have hp : 0 < n / (d : ℕ) := by
      by_contra! h
      have he := Nat.div_mul_cancel hdiv
      rw [Nat.eq_zero_of_le_zero h, zero_mul] at he
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.succ_le_of_lt hp, (Nat.div_le_self _ _).trans hn₂⟩,
      by simpa [ShiftLawSpec.divisibilityLift, hdiv] using ht⟩
  · intro n hn m hm he
    have hdiv (u : ℕ) (hu : u ∈ (Finset.Icc 1 (N : ℕ)).filter
        (fun n => K < ‖ShiftLawSpec.divisibilityLift d F n‖)) : (d : ℕ) ∣ u := by
      have ht := (Finset.mem_filter.mp hu).2
      by_contra hd
      simp [ShiftLawSpec.divisibilityLift, hd, not_lt.mpr hK] at ht
    exact (Nat.div_mul_cancel (hdiv n hn)).symm.trans
      ((congrArg (fun t : ℕ => t * (d : ℕ)) he).trans (Nat.div_mul_cancel (hdiv m hm)))

theorem divisibilityLiftTight : divisibilityLiftTightStatement := by
  intro E _ N hN F d h hF ε hε
  obtain ⟨K, hK⟩ := hF ε hε
  refine ⟨max K 0, fun j => ?_⟩
  exact ((liftTail_le (N j) d (F j) (le_max_right _ _)).trans
    (measure_mono fun _ hn => (le_max_left K 0).trans_lt hn)).trans_lt (hK j)

end
end ArithmeticShiftLaws
