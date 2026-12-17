import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PoweredWord
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeExtraction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MixedResidual
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace ComplexShiftLimits

open ShiftSpec (Positive MarkedLaw markedEmpiricalLaw IsMarkedShiftLimitAlong)
open ResidueSpec PolynomialSpec PhaseModelSpec ApproximationSpec
open CentredLocalSpec
open MarkedLimitSpec MarkExtractionSpec NoiseDataSpec
open ShiftLimits.ProcessSpec (Path iid shiftedRow finiteProjection)
open private continuous_translate continuous_expand continuous_collect continuous_pairPaths from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
open private haar from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PolynomialStationary
open private lowerAnglesExp measurable_evaluateLowerPhases from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PolynomialStationary
open private tendsto_of_prefix_test_bound from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

noncomputable section

private local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

private theorem probabilityMapComp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hg hf

private theorem probabilityMapId {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) :
    μ.map id = μ :=
  ProbabilityMeasure.toMeasure_injective ((ProbabilityMeasure.toMeasure_map _).trans Measure.map_id)

private theorem probabilityMapAssoc {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (ξ : ProbabilityMeasure Z) :
    ((μ.prod ν).prod ξ).map (MeasurableEquiv.prodAssoc : (X × Y) × Z ≃ᵐ X × (Y × Z)) =
      μ.prod (ν.prod ξ) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  exact (measurePreserving_prodAssoc (μ : Measure X) (ν : Measure Y) (ξ : Measure Z)).map_eq

/-- Changes outside the prefix disappear in every marked finite window. -/
private theorem markedPrefixCongr (N : ℕ → Positive) (a b : ℕ → Path Circle)
    (μ : MarkedLaw Circle)
    (h : IsMarkedShiftLimitAlong a N μ)
    (hab : ∀ j i, i ∈ Set.Icc (1 : ℤ) ((N j : ℕ) : ℤ) → a j i = b j i) :
    IsMarkedShiftLimitAlong b N μ := by
  let re : MarkedPhaseSample → (ProfiniteInt × ℝ) × PhasePath :=
    fun x => ((x.1, x.2.1), x.2.2)
  let un : (ProfiniteInt × ℝ) × PhasePath → MarkedPhaseSample :=
    fun x => (x.1.1, x.1.2, x.2)
  have hre : Continuous re := by fun_prop
  have hun : Continuous un := by fun_prop
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 hre
  suffices hb : Tendsto (fun j => (markedEmpiricalLaw (b j) (N j)).map re) atTop (𝓝 (μ.map re)) by
    refine ⟨h.1, ?_⟩
    have hback := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hb hun
    have he (ν : MarkedLaw Circle) : (ν.map re).map un = ν :=
      (probabilityMapComp _ hre.measurable hun.measurable).trans (probabilityMapId ν)
    simpa only [he] using hback
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  let proj (x : MarkedPhaseSample) := ((x.1, x.2.1), finiteProjection H x.2.2)
  have hproj : Measurable proj := by
    exact (measurable_fst.prodMk measurable_snd.fst).prodMk
      ((ShiftLimits.measurable_finiteProjection H).comp measurable_snd.snd)
  have hlim := (WindowConvergence.weakConverges_markedPath_iff _ _).mp hl H
  let proj' (x : (ProfiniteInt × ℝ) × PhasePath) := (x.1, finiteProjection H x.2)
  have hm (ν : MarkedLaw Circle) : (ν.map re).map proj' = ν.map proj :=
    probabilityMapComp _ hre.measurable
      (measurable_fst.prodMk ((ShiftLimits.measurable_finiteProjection H).comp measurable_snd))
  change Tendsto (fun j => ((markedEmpiricalLaw (b j) (N j)).map re).map proj')
    atTop (𝓝 ((μ.map re).map proj'))
  change Tendsto (fun j => ((markedEmpiricalLaw (a j) (N j)).map re).map proj')
    atTop (𝓝 ((μ.map re).map proj')) at hlim
  simp only [hm] at hlim ⊢
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply tendsto_of_prefix_test_bound (C := 2 * ‖f‖ * ((2 * (∑ i ∈ H, i.natAbs) : ℕ) : ℝ))
    h.1 ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f)
  intro j
  let ν : Measure ℕ := ShiftSpec.uniformPrefix (N j)
  let eval (r : Path Circle) (n : ℕ) :=
    f (((n : ProfiniteInt), (n : ℝ) / (N j : ℕ)), finiteProjection H (shiftedRow r n))
  have hmap (r : Path Circle) :
      (∫ x, f x ∂((markedEmpiricalLaw r (N j)).map proj : Measure _)) =
        ∫ n, eval r n ∂ν := by
    let read (n : ℕ) : MarkedPhaseSample :=
      ((n : ProfiniteInt), (n : ℝ) / (N j : ℕ), shiftedRow r n)
    change (∫ x, f x ∂(( (ShiftSpec.uniformPrefix (N j)).map read).map proj : Measure _)) = _
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hproj (measurable_of_countable _)]
    exact integral_map (measurable_of_countable _).aemeasurable f.continuous.aestronglyMeasurable
  change ‖(∫ x, f x ∂((markedEmpiricalLaw (b j) (N j)).map proj : Measure _)) -
    (∫ x, f x ∂((markedEmpiricalLaw (a j) (N j)).map proj : Measure _))‖ ≤ _
  rw [hmap, hmap]
  have : IsProbabilityMeasure ν := (ShiftSpec.uniformPrefix (N j)).prop
  have heval (r : Path Circle) : Integrable (eval r) ν :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  rw [← integral_sub (heval (b j)) (heval (a j))]
  let A := {n : ℕ | finiteProjection H (shiftedRow (a j) n) ≠
    finiteProjection H (shiftedRow (b j) n)}
  have hdiff : (fun n => eval (b j) n - eval (a j) n) =
      A.indicator (fun n => eval (b j) n - eval (a j) n) := by
    funext n
    by_cases hn : n ∈ A
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn]
      have heq : finiteProjection H (shiftedRow (a j) n) =
          finiteProjection H (shiftedRow (b j) n) := not_ne_iff.mp hn
      simp [eval, heq]
  rw [hdiff, integral_indicator ((Set.to_countable A).measurableSet)]
  have hb (n : ℕ) : ‖eval (b j) n - eval (a j) n‖ ≤ 2 * ‖f‖ := by
    apply (norm_sub_le _ _).trans
    have h₁ : ‖eval (b j) n‖ ≤ ‖f‖ := f.norm_coe_le_norm _
    have h₂ : ‖eval (a j) n‖ ≤ ‖f‖ := f.norm_coe_le_norm _
    linarith
  have hnorm : ‖∫ n in A, eval (b j) n - eval (a j) n ∂ν‖ ≤ 2 * ‖f‖ * ν.real A := by
    simpa only [measureReal_def, Measure.restrict_apply_univ] using
      (norm_integral_le_of_norm_le_const (μ := ν.restrict A) (Eventually.of_forall hb))
  refine hnorm.trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hprob := ShiftLimits.uniformPrefix_boundary_bound (a j) (b j) (N j) H (hab j)
  have hfinite : (((2 * (∑ i ∈ H, i.natAbs) : ℕ) : ℝ≥0∞) / ((N j : ℕ) : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast (N j).ne_zero)
  simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono hfinite hprob

private abbrev Raw := ((ℝ × PhasePath) × PhasePath) × ProfiniteInt
private abbrev residueProbability : ProbabilityMeasure ProfiniteInt :=
  ⟨residueHaar, inferInstance⟩

private def rawLaw (ν : ProbabilityMeasure (ℝ × PhasePath)) (ρ : ProbabilityMeasure Circle) :
    ProbabilityMeasure Raw :=
  (ν.prod (iid ρ)).prod residueProbability

private def posPhaseRotate (c : Circle) (x : ℝ × PhasePath) : ℝ × PhasePath :=
  (x.1, fun h => c * x.2 h)

private def rawSample (N : Positive) (t : ℝ) (g : Path Circle) (n : ℕ) : Raw :=
  ((TwistLimitsSpec.observation N t n |>.1, shiftedRow g n), (n : ProfiniteInt))

private theorem assemblePoweredWord (v : ShiftSpec.Phase) (N : ℕ → Positive)
    (χ : ModelCharacter) (w : ShiftSpec.Phase) (t : ℕ → ℝ) (g : ℕ → Path Circle)
    (ν : ProbabilityMeasure (ℝ × PhasePath)) (ρ : ProbabilityMeasure Circle) (c : Circle)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (hw : AdmissiblePhase w)
    (hc : Tendsto (fun j => centreRotation w (N j)) atTop (𝓝 c))
    (hs : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map
      (rawSample (N j) (t j) (g j))) atTop (𝓝 (rawLaw ν ρ)))
    (hv : ∀ j (m : Positive), v (m : ℕ) =
      characterStar χ (m : ℕ) * w (m : ℕ) * ShiftSpec.twist (t j) (m : ℕ) * g j (m : ℕ)) :
    IsMarkedShiftLimitAlong (fun _ => ShiftSpec.extend (fun m => v (m : ℕ))) N
      (poweredPhaseMarkedLaw χ w (ν.map (posPhaseRotate c)) ρ) := by
  let L : ProfiniteInt → PhasePath := localFactorPath χ w
  have hL : Measurable L := ComplexShiftLimits.measurableLocalFactorPath χ w
  let F (x : Circle × (Raw × PhasePath)) : MarkedPhaseSample :=
    (x.2.1.2, x.2.1.1.1.1, fun h => x.2.2 h * (x.1 * x.2.1.1.1.2 h) * x.2.1.1.2 h)
  have hF : Continuous F := by fun_prop
  let A (j n : ℕ) : Raw × PhasePath :=
    (rawSample (N j) (t j) (g j) n,
      shiftedRow (integerLocalFactor χ w (N j)) n)
  let D : ProbabilityMeasure (Raw × PhasePath) := (rawLaw ν ρ).map (fun x => (x, L x.2))
  have hA : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map (A j)) atTop (𝓝 D) :=
    CentredLocal.adjoinLocalFactor N (fun j n => (rawSample (N j) (t j) (g j) n).1)
      (rawLaw ν ρ) χ w hw hN hs
  have hD := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp hc).prodMk_nhds hA)
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hD hF
  let a (j : ℕ) (m : ℤ) :=
    integerLocalFactor χ w (N j) m *
      (centreRotation w (N j) * ShiftSpec.extend (fun n => ShiftSpec.twist (t j) (n : ℕ)) m) * g j m
  have hrows (j : ℕ) :
      ((diracProba (centreRotation w (N j))).prod
        ((ShiftSpec.uniformPrefix (N j)).map (A j))).map F =
      markedEmpiricalLaw (a j) (N j) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
      markedEmpiricalLaw]
    change Measure.map F ((Measure.dirac _).prod (Measure.map _ _)) = _
    rw [Measure.dirac_prod, Measure.map_map measurable_prodMk_left (measurable_of_countable _),
      Measure.map_map hF.measurable (measurable_of_countable _)]
    rfl
  have hmodel : ((diracProba c).prod D).map F =
      poweredPhaseMarkedLaw χ w (ν.map (posPhaseRotate c)) ρ := by
    let R : ProbabilityMeasure (ProfiniteInt × ((ℝ × PhasePath) × PhasePath)) :=
      residueProbability.prod (ν.prod (iid ρ))
    let O (x : ProfiniteInt × ((ℝ × PhasePath) × PhasePath)) : MarkedPhaseSample :=
      (x.1, x.2.1.1, poweredPhaseWord χ w x.1 x.2.1.2 x.2.2)
    have hO : Measurable O := measurablePoweredPhaseSample χ w
    have hr : Measurable (posPhaseRotate c) := by
      apply Continuous.measurable
      unfold posPhaseRotate
      fun_prop
    let T := Prod.map (id : ProfiniteInt → ProfiniteInt)
      (Prod.map (posPhaseRotate c) (id : PhasePath → PhasePath))
    have hT : Measurable T := measurable_id.prodMap (hr.prodMap measurable_id)
    have hRT : R.map T = residueProbability.prod ((ν.map (posPhaseRotate c)).prod (iid ρ)) := by
      rw [← ProbabilityMeasure.map_prod_map _ _ measurable_id (hr.prodMap measurable_id),
        ← ProbabilityMeasure.map_prod_map _ _ hr measurable_id, probabilityMapId, probabilityMapId]
    calc
      ((diracProba c).prod D).map F = D.map (fun x => F (c, x)) := by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
        change Measure.map F ((Measure.dirac c).prod (D : Measure _)) = _
        rw [Measure.dirac_prod, Measure.map_map hF.measurable measurable_prodMk_left]
        rfl
      _ = (rawLaw ν ρ).map ((O ∘ T) ∘ Prod.swap) := by
        unfold D
        have hf' : Measurable (fun x : Raw => (x, L x.2)) :=
          measurable_id.prodMk (hL.comp measurable_snd)
        have hg' : Measurable (fun x => F (c, x)) :=
          hF.measurable.comp measurable_prodMk_left
        exact probabilityMapComp _ hf' hg' 
      _ = (R.map T).map O := by
        rw [← probabilityMapComp _ measurable_swap (hO.comp hT),
          show (rawLaw ν ρ).map Prod.swap = R from ProbabilityMeasure.prod_swap _ _,
          probabilityMapComp _ hT hO]
      _ = _ := by rw [hRT]; rfl
  change Tendsto (fun j => ((diracProba (centreRotation w (N j))).prod
    ((ShiftSpec.uniformPrefix (N j)).map (A j))).map F) atTop
    (𝓝 (((diracProba c).prod D).map F)) at hpush
  simp only [hrows, hmodel] at hpush
  refine markedPrefixCongr N a _ _ ⟨hN, hpush⟩ fun j m hm => ?_
  have hm' : 0 < m := by have := hm.1; omega
  simp only [a, integerLocalFactor, ShiftSpec.extend, dite_eq_left hm']
  rw [hv j ⟨m.toNat, by omega⟩]
  change characterStar χ m.toNat * w m.toNat / centreRotation w (N j) *
    (centreRotation w (N j) * ShiftSpec.twist (t j) m.toNat) * g j m =
    characterStar χ m.toNat * w m.toNat * ShiftSpec.twist (t j) m.toNat * g j (m.toNat : ℤ)
  rw [Int.toNat_of_nonneg hm'.le]
  simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left]


private theorem iidDiracOne :
    iid (diracProba (1 : Circle)) = diracProba (fun _ : ℤ => (1 : Circle)) := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.infinitePi_dirac _

private theorem constantResidualRaw (N : Positive) (t : ℝ) :
    (ShiftSpec.uniformPrefix N).map (rawSample N t (fun _ => 1)) =
      (TwistLimitsSpec.sampleLaw N t).map (fun x => ((x.1, fun _ => 1), x.2)) := by
  rw [TwistLimitsSpec.sampleLaw, probabilityMapComp _ (measurable_of_countable _) (by fun_prop)]
  rfl

private theorem constantResidualModel (ν : ProbabilityMeasure (ℝ × PhasePath)) :
    (TwistLimitsSpec.withResidues ν).map (fun x => ((x.1, fun _ => 1), x.2)) =
      rawLaw ν (diracProba 1) := by
  have h₁ : ν.map (fun x => (x, fun _ : ℤ => (1 : Circle))) =
      ν.prod (diracProba (fun _ : ℤ => (1 : Circle))) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    exact (Measure.prod_dirac _ (μ := ν.toMeasure)).symm
  change ((ν.prod residueProbability).map (Prod.map (fun x => (x, fun _ => 1)) id)) = _
  rw [← ProbabilityMeasure.map_prod_map _ _ (by fun_prop) measurable_id, h₁, probabilityMapId,
    rawLaw, iidDiracOne]

private theorem rotateFixed (t : ℝ) (c γ : Circle) :
    (fixedPhasePositionLaw t γ).map (posPhaseRotate c) = fixedPhasePositionLaw t (c * γ) := by
  have hf : Measurable (fun u => (u, fixedPhasePath t γ u)) :=
    measurable_id.prodMk (measurable_fixedPhasePath t γ)
  have hr : Continuous (posPhaseRotate c) := by unfold posPhaseRotate; fun_prop
  change (unitIntervalUniform.map (fun u => (u, fixedPhasePath t γ u))).map
    (posPhaseRotate c) = unitIntervalUniform.map (fun u => (u, fixedPhasePath t (c * γ) u))
  rw [probabilityMapComp _ hf hr.measurable]
  congr 1
  funext u
  exact Prod.ext rfl (funext fun _ => mul_assoc _ _ _ |>.symm)

theorem fixedPoweredWordLimit : PoweredWordSpec.fixedStatement := by
  intro v N χ w t η hN hv hη
  refine ⟨hN, ?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨γ, ms, hms, hγ⟩ := SeqCompactSpace.tendsto_subseq
    (fun j => ShiftSpec.twist t (N (ns j) : ℕ))
  refine ⟨ms, ?_⟩
  let K := N ∘ ns ∘ ms
  have hK : Tendsto (fun j => (K j : ℕ)) atTop atTop :=
    hN.comp (hns.comp hms.tendsto_atTop)
  have hc : Tendsto (fun j => centreRotation w (K j)) atTop (𝓝 (η / γ)) := by
    have hx := (hη.comp (hns.comp hms.tendsto_atTop)).mul hγ.inv
    simpa [Function.comp_def, K, PhaseModelSpec.fixedPhaseCentre, div_eq_mul_inv, mul_assoc] using hx
  let s (j : ℕ) : ℝ := if |t| ≤ (K j : ℕ) then t else 0
  have hst : s =ᶠ[atTop] fun _ => t := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hK).eventually_ge_atTop |t|] with j hj
    exact ite_eq_left (show |t| ≤ ((K j : ℕ) : ℝ) from hj)
  have hheight : TwistLimitsSpec.HasPolynomialHeight K s 1 := by
    intro j
    rw [Real.rpow_one]
    unfold s
    split
    · assumption
    · simp
  have ht : Tendsto (fun j => TwistLimitsSpec.sampleLaw (K j) t) atTop
      (𝓝 (TwistLimitsSpec.withResidues (fixedPhasePositionLaw t γ))) := by
    refine (fixedTwistLimit K s 1 t γ hK hheight
      ⟨tendsto_const_nhds.congr' hst.symm, ?_⟩).congr' (hst.mono fun j hj => by simp [hj])
    exact hγ.congr' (hst.mono fun j hj => by simp [hj, K, Function.comp_def])
  have hs := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht
    (show Continuous (fun x : TwistLimitsSpec.Observation => ((x.1, fun _ : ℤ => (1 : Circle)), x.2))
      by fun_prop)
  simp only [← constantResidualRaw, constantResidualModel] at hs
  have hw := assemblePoweredWord v K χ w (fun _ => t) (fun _ _ => 1)
    (fixedPhasePositionLaw t γ) (diracProba 1) (η / γ) hK hv.1 hc hs
    (fun _ m => by rw [mul_one, hv.2]; rfl)
  rw [rotateFixed, div_mul_cancel _ _] at hw
  exact hw.2


private abbrev Marks := BackgroundJoiningSpec.Marks
private abbrev Background := Path (Circle × Marks)

private def readBackground (x : TwistLimitsSpec.Observation) : Background :=
  fun h => (x.1.2 h, ZeroBackgroundSpec.profiniteResiduePath x.2 h,
    Set.projIcc 0 1 zero_le_one x.1.1)

private theorem continuous_readBackground : Continuous readBackground := by
  apply continuous_pi
  intro h
  exact ((continuous_apply h).comp continuous_fst.snd).prodMk
    (((continuous_translate h).comp continuous_snd).prodMk
      (continuous_projIcc.comp continuous_fst.fst))

private theorem entropy_readBackground (d : Positive) (β : ℝ) :
    EntropySpec.processEntropy ((TwistLimitsSpec.withResidues (polynomialPhasePositionLaw d β)).map
      readBackground) = 0 := by
  let ν := polynomialPhasePositionLaw d β
  let input := residueProbability.prod ν
  let p (x : ProfiniteInt × (ℝ × PhasePath)) : Path ((ProfiniteInt × Circle) × ℝ) :=
    fun h => ((ZeroBackgroundSpec.profiniteResiduePath x.1 h, x.2.2 h), x.2.1)
  let f (x : Path ((ProfiniteInt × Circle) × ℝ)) : Background :=
    fun h => ((x h).1.2, (x h).1.1, Set.projIcc 0 1 zero_le_one (x h).2)
  have hp : Continuous p := by
    apply continuous_pi; intro h
    exact (((continuous_translate h).comp continuous_fst).prodMk
      ((continuous_apply h).comp continuous_snd.snd)).prodMk continuous_snd.fst
  have hf : Continuous f := by
    apply continuous_pi; intro h
    exact (continuous_apply h).fst.snd.prodMk
      ((continuous_apply h).fst.fst.prodMk (continuous_projIcc.comp (continuous_apply h).snd))
  obtain ⟨hstat, hzero⟩ := markedResiduePhaseEntropyZero ν (Or.inr ⟨d, β, rfl⟩)
  have heq : (input.map p).map f =
      (TwistLimitsSpec.withResidues ν).map readBackground := by
    have hswap : input.map Prod.swap = TwistLimitsSpec.withResidues ν :=
      ProbabilityMeasure.prod_swap _ _
    rw [← hswap]
    rw [probabilityMapComp _ hp.measurable hf.measurable,
        probabilityMapComp _ measurable_swap continuous_readBackground.measurable]
    rfl
  rw [← heq]
  exact le_antisymm ((processEntropyFactorLe (input.map p) hstat f hf.measurable
    (ae_of_all _ fun _ => rfl)).trans_eq hzero) bot_le

private theorem phaseMarginalPrefix (r : ShiftSpec.Phase) (N : Positive) :
    ShiftLimits.ProcessSpec.marginal 0
      (ShiftSpec.empiricalLaw (ShiftSpec.extend (fun n => r (n : ℕ))) N) =
    (ShiftSpec.uniformPrefix N).map (fun n => r n) := by
  change ((ShiftSpec.uniformPrefix N).map _).map (fun x : PhasePath => x 0) = _
  rw [probabilityMapComp _ (measurable_of_countable _) (measurable_pi_apply _)]
  congr 1
  funext n
  cases n with
  | zero => simp [ShiftSpec.extend, shiftedRow]
  | succ n => simp [ShiftSpec.extend, shiftedRow]

private theorem polynomialPositionSupport (d : Positive) (β : ℝ) :
    ∀ᵐ x ∂(polynomialPhasePositionLaw d β : Measure (ℝ × PhasePath)),
      x.1 ∈ Set.Icc (0 : ℝ) 1 := by
  have hF : Measurable (fun x : ℝ × (Fin (d : ℕ) → ℝ) =>
      (x.1, polynomialPhasePath d β x.1 x.2)) :=
    measurable_fst.prodMk (measurable_polynomialPhasePath d β)
  change ∀ᵐ x ∂((polynomialInputLaw d).map
    (fun x => (x.1, polynomialPhasePath d β x.1 x.2))).toMeasure, x.1 ∈ Set.Icc (0 : ℝ) 1
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hF.aemeasurable
    (measurableSet_Icc.preimage measurable_fst)]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).2
  have h := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  exact h.mono fun u hu => ae_of_all _ fun _ => Set.Ioo_subset_Icc_self hu

private theorem rotatedPolynomial (d : Positive) (β : ℝ) (c : Circle) :
    (polynomialPhasePositionLaw d β).map (posPhaseRotate c) = polynomialPhasePositionLaw d β := by
  let V := Fin (d : ℕ) → Circle
  let S : Measure (ℝ × V) := (unitIntervalUniform : Measure ℝ).prod (lowerPhaseHaar d)
  let f (x : ℝ × V) := (x.1, evaluateLowerPhases d β x.1 x.2)
  have hf : Measurable f := measurable_fst.prodMk (measurable_evaluateLowerPhases d β)
  have hmap : Measure.map f S = (polynomialPhasePositionLaw d β : Measure _) := by
    have hangle := (MeasurePreserving.id (unitIntervalUniform : Measure ℝ)).prod (lowerAnglesExp d)
    change Measure.map f S = Measure.map _ (polynomialInputLaw d).toMeasure
    unfold S
    rw [← hangle.map_eq, Measure.map_map hf hangle.measurable]
    congr 1
    funext x
    exact Prod.ext rfl (funext fun h => evaluateLowerPhasesExp d β x.1 x.2 h)
  let i₀ : Fin (d : ℕ) := ⟨0, d.pos⟩
  let k : V := fun i => if i = i₀ then c else 1
  have hk : MeasurePreserving (fun z : V => k * z) (lowerPhaseHaar d) (lowerPhaseHaar d) := by
    let : Measure.IsMulLeftInvariant haar := by
      change Measure.IsMulLeftInvariant OrdinaryV89.AffineRecords.circleLaw
      unfold OrdinaryV89.AffineRecords.circleLaw
      infer_instance
    exact measurePreserving_pi (fun _ => haar) (fun _ => haar)
      (fun i => measurePreserving_mul_left haar (k i))
  let : SFinite (lowerPhaseHaar d) := by
    unfold lowerPhaseHaar PolynomialStationarySpec.lowerPhaseHaar
    infer_instance
  have hrot := (MeasurePreserving.id (unitIntervalUniform : Measure ℝ)).prod hk
  have hr : Measurable (posPhaseRotate c) := by
    apply Continuous.measurable
    unfold posPhaseRotate
    fun_prop
  have hread : posPhaseRotate c ∘ f =
      f ∘ Prod.map id (fun z : V => k * z) := by
    funext x
    refine Prod.ext rfl (funext fun h => ?_)
    change c * evaluateLowerPhases d β x.1 x.2 h =
      evaluateLowerPhases d β x.1 (k * x.2) h
    let z := Circle.exp (leadingPhaseCoefficient d β x.1 * (h : ℝ) ^ (d : ℕ))
    change c * ((∏ i : Fin (d : ℕ), x.2 i ^ (h ^ (i : ℕ))) * z) =
      (∏ i : Fin (d : ℕ), (k i * x.2 i) ^ (h ^ (i : ℕ))) * z
    simp only [mul_zpow, Finset.prod_mul_distrib]
    have hk' : (∏ i : Fin (d : ℕ), k i ^ (h : ℤ) ^ (i : ℕ)) = c := by
      rw [Finset.prod_eq_single i₀]
      · simp [k, i₀]
      · intro i _ hi
        simp [k, hi]
      · simp
    rw [hk', mul_assoc]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ← hmap, Measure.map_map hr hf, hread,
    ← Measure.map_map hf hrot.measurable, hrot.map_eq]

private theorem jointResidualRaw (N : ℕ → Positive) (t : ℕ → ℝ) (g : ℕ → ShiftSpec.Phase)
    (d : Positive) (β : ℝ) (ρ : ProbabilityMeasure Circle)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (ht : Tendsto (fun j => TwistLimitsSpec.sampleLaw (N j) (t j)) atTop
      (𝓝 (TwistLimitsSpec.withResidues (polynomialPhasePositionLaw d β))))
    (hg : ShiftSpec.IsShiftLimitAlong (fun j => ShiftSpec.extend (fun n => g j (n : ℕ))) N (iid ρ)) :
    Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map
      (rawSample (N j) (t j) (ShiftSpec.extend (fun n => g j (n : ℕ))))) atTop
      (𝓝 (rawLaw (polynomialPhasePositionLaw d β) ρ)) := by
  let a (j : ℕ) (m : ℤ) :=
    (ShiftSpec.extend (fun n => g j (n : ℕ)) m,
      ShiftSpec.extend (fun n => ShiftSpec.twist (t j) (n : ℕ)) m)
  let ν := polynomialPhasePositionLaw d β
  let obs := TwistLimitsSpec.withResidues ν
  let b := obs.map readBackground
  have hfst : Tendsto (fun j => ShiftLimits.ProcessSpec.firstProcessMarginal
      (BackgroundJoining.expandedEmpiricalLaw (a j) (N j))) atTop (𝓝 (iid ρ)) := by
    simpa only [BackgroundJoining.firstExpandedEmpiricalLaw, a] using (show Tendsto _ atTop (𝓝 (iid ρ)) from hg.2)
  have hsnd : Tendsto (fun j => ShiftLimits.ProcessSpec.secondProcessMarginal
      (BackgroundJoining.expandedEmpiricalLaw (a j) (N j))) atTop (𝓝 b) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_readBackground
    have he (j : ℕ) : ShiftLimits.ProcessSpec.secondProcessMarginal
        (BackgroundJoining.expandedEmpiricalLaw (a j) (N j)) =
        (TwistLimitsSpec.sampleLaw (N j) (t j)).map readBackground := by
      let read (n : ℕ) : ProfiniteInt × ℝ × Path (Circle × Circle) :=
        ((n : ProfiniteInt), (n : ℝ) / (N j : ℕ), shiftedRow (a j) n)
      let f (x : Path (Circle × (Circle × Marks))) := fun i => (x i).2
      have hf : Measurable f := by fun_prop
      let ex := BackgroundJoining.expand (E := Circle) (F := Circle)
      have hx : Measurable ex := continuous_expand.measurable
      change ((((ShiftSpec.uniformPrefix (N j)).map read).map ex).map f) =
        ((ShiftSpec.uniformPrefix (N j)).map (TwistLimitsSpec.observation (N j) (t j))).map readBackground
      rw [probabilityMapComp _ (measurable_of_countable read) hx,
        probabilityMapComp _ (hx.comp (measurable_of_countable read)) hf,
        probabilityMapComp _ (measurable_of_countable (TwistLimitsSpec.observation (N j) (t j)))
          continuous_readBackground.measurable]
      rfl
    simpa only [he] using h
  have hjoint := BackgroundJoining.iidConvergence a N ρ b hN hfst hsnd (entropy_readBackground d β)
  let toRaw (x : ProfiniteInt × ℝ × Path (Circle × Circle)) : Raw :=
    (((x.2.1, fun h => (x.2.2 h).2), fun h => (x.2.2 h).1), x.1)
  have hraw : Continuous toRaw := by fun_prop
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint.2 hraw
  have he (j : ℕ) : (markedEmpiricalLaw (a j) (N j)).map toRaw =
      (ShiftSpec.uniformPrefix (N j)).map
        (rawSample (N j) (t j) (ShiftSpec.extend (fun n => g j (n : ℕ)))) := by
    let read (n : ℕ) : ProfiniteInt × ℝ × Path (Circle × Circle) :=
      ((n : ProfiniteInt), (n : ℝ) / (N j : ℕ), shiftedRow (a j) n)
    change ((ShiftSpec.uniformPrefix (N j)).map read).map toRaw = _
    exact probabilityMapComp _ (measurable_of_countable read) hraw.measurable
  simp only [he] at hpush
  let collectPair (p : PhasePath × Background) :=
    BackgroundJoining.collect (ShiftLimits.ProcessSpec.pairPaths p.1 p.2)
  have hcol : Continuous collectPair := continuous_collect.comp continuous_pairPaths
  let joined := (iid ρ).prod b
  change Tendsto _ _ (𝓝 ((joined.map collectPair).map toRaw)) at hpush
  have hmodel : (joined.map collectPair).map toRaw = rawLaw ν ρ := by
    unfold joined b
    rw [← probabilityMapId (iid ρ), ProbabilityMeasure.map_prod_map _ _ measurable_id
      continuous_readBackground.measurable,
      probabilityMapComp _ (measurable_id.prodMap continuous_readBackground.measurable) hcol.measurable,
      probabilityMapComp _ (hcol.measurable.comp (measurable_id.prodMap
        continuous_readBackground.measurable)) hraw.measurable]
    let out (x : PhasePath × TwistLimitsSpec.Observation) : Raw :=
      ((x.2.1, x.1), x.2.2)
    have hout : Measurable out := by fun_prop
    have hsame : ((iid ρ).prod obs).map
        (toRaw ∘ (collectPair ∘ Prod.map id readBackground)) =
        ((iid ρ).prod obs).map out := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      apply Measure.map_congr
      have hp : ∀ᵐ x ∂(obs : Measure TwistLimitsSpec.Observation),
          x.1.1 ∈ Set.Icc (0 : ℝ) 1 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst.fst)).2
          ((polynomialPositionSupport d β).mono fun _ hx => ae_of_all _ fun _ => hx)
      have hpos : ∀ᵐ x ∂((iid ρ).prod obs : ProbabilityMeasure _).toMeasure,
          x.2.1.1 ∈ Set.Icc (0 : ℝ) 1 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd.fst.fst)).2
          (ae_of_all _ fun _ => hp)
      filter_upwards [hpos] with x hx
      have hz : ZeroBackgroundSpec.profiniteResiduePath x.2.2 0 = x.2.2 := by
        simp [ZeroBackgroundSpec.profiniteResiduePath, ResidueSpec.translate, ResidueSpec.diagonal]
      simp [out, toRaw, collectPair, BackgroundJoining.collect, BackgroundJoiningSpec.collect,
        ShiftLimits.ProcessSpec.pairPaths, readBackground, Set.projIcc_of_mem zero_le_one hx, hz]
    rw [hsame]
    change ((iid ρ).prod (ν.prod residueProbability)).map out = _
    rw [← probabilityMapAssoc, probabilityMapComp _ MeasurableEquiv.prodAssoc.measurable hout]
    change (((iid ρ).prod ν).prod residueProbability).map (Prod.map Prod.swap id) = _
    rw [← ProbabilityMeasure.map_prod_map _ _ measurable_swap measurable_id,
      ProbabilityMeasure.prod_swap, probabilityMapId]
    rfl
  rwa [hmodel] at hpush

theorem movingPoweredWordLimit : PoweredWordSpec.movingStatement := by
  intro v N χ w t d β ha hscale hw hrow μ B γ hmarks κ hκ Q J hdis hsum hjump
  let g := movingResidual v χ w t
  let ρ := rotatedNoiseLaw γ J κ Q
  have hm := primeMarkedLimit N g ha.1 hrow.2.2.1 hrow.2.2.2 μ B γ hmarks κ Q J hdis hsum hjump
  have hg := MixedResidual.shiftLimitOfMarginal g N ρ ha.1 hrow.2.2.1 hrow.2.2.2 (by
    simpa only [phaseMarginalPrefix] using hm)
  obtain ⟨C, hC⟩ := ha.2
  let s (j : ℕ) := if |t j| ≤ ((N j : ℕ) : ℝ) ^ C then t j else 0
  have he : s =ᶠ[atTop] t := hC.mono fun j hj => ite_eq_left hj.2
  have hh : TwistLimitsSpec.HasPolynomialHeight N s C := by
    intro j
    unfold s
    split
    · assumption
    · simp only [abs_zero]
      positivity
  have hs : HasPolynomialScale d β N s :=
    ⟨hscale.1.congr' (he.symm.mono fun j hj => by rw [hj]),
      hscale.2.congr' (he.symm.mono fun j hj => by rw [hj])⟩
  have ht := (polynomialTwistLimit N s C d β ha.1 hh hs).congr'
    (he.mono fun j hj => by rw [hj])
  have hr := jointResidualRaw N t g d β ρ ha.1 ht hg
  have hfactor (j : ℕ) (m : Positive) : v (m : ℕ) =
      characterStar χ (m : ℕ) * w (m : ℕ) * ShiftSpec.twist (t j) (m : ℕ) *
        ShiftSpec.extend (fun n => g j (n : ℕ)) (m : ℕ) := by
    have hm : (0 : ℤ) < (m : ℕ) := by exact_mod_cast m.pos
    simp only [ShiftSpec.extend, dite_eq_left hm, Int.toNat_natCast, g, movingResidual]
    change v (m : ℕ) = characterStar χ (m : ℕ) * w (m : ℕ) *
      ShiftSpec.twist (t j) (m : ℕ) * (v (m : ℕ) /
        (characterStar χ (m : ℕ) * w (m : ℕ) * ShiftSpec.twist (t j) (m : ℕ)))
    exact (mul_div_cancel _ _).symm
  refine ⟨ha.1, ?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨η, ms, hms, hc⟩ := SeqCompactSpace.tendsto_subseq
    (fun j => centreRotation w (N (ns j)))
  refine ⟨ms, ?_⟩
  let f := ns ∘ ms
  have hf := hns.comp hms.tendsto_atTop
  have h := assemblePoweredWord v (N ∘ f) χ w (t ∘ f)
    (fun j => ShiftSpec.extend (fun n => g (f j) (n : ℕ)))
    (polynomialPhasePositionLaw d β) ρ η (ha.1.comp hf) hw hc (hr.comp hf)
    (fun j => hfactor (f j))
  rw [rotatedPolynomial] at h
  exact h.2

theorem movingPoweredWordExists : PoweredWordSpec.movingExistsStatement := by
  intro v N χ w t d β ha hscale hw hrow μ B γ hmarks
  obtain ⟨κ, hκ, _, hdis⟩ := noiseDisintegration μ hmarks.1.1
  letI := hκ
  obtain ⟨Q, hsum⟩ := Compensation.compensatedSum μ κ hmarks.1 hdis 1 zero_lt_one le_rfl
  obtain ⟨J, hjump, _⟩ := jumpLawExistsUnique B
  exact ⟨κ, hκ, Q, J, hdis, hsum, hjump,
    movingPoweredWordLimit v N χ w t d β ha hscale hw hrow μ B γ hmarks κ Q J hdis hsum hjump⟩

end
end ComplexShiftLimits
