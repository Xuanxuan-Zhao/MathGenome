import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.JointCounts
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GaussianPoissonLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DivisorCorrections
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EntropyRates
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace ArithmeticShiftLaws

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev countReading := JointCountsSpec.countReading
abbrev countRow := JointCountsSpec.countRow
abbrev jointCountLaw := JointCountsSpec.jointCountLaw
abbrev jointCountTarget := JointCountsSpec.jointCountTarget
abbrev correctionProcess := JointCountsSpec.correctionProcess

open JointCountsSpec GaussianPoissonLawSpec DivisorCorrectionsSpec
open ResidueSpecs ScaleReadingsSpec
open private continuousPrimitiveResidue probMapMap from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DivisorCorrections
open private inverseSqrtCount from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountTruncation

private theorem prodDirac {A : Type*} [MeasurableSpace A] (μ : ProbabilityMeasure A) (r : ℝ) :
    μ.prod (diracProba r) = μ.map (fun x => (x, r)) := by
  apply Subtype.ext
  exact Measure.prod_dirac r

private theorem measurableAttach {A : Type*} [MeasurableSpace A] (r : ℝ) :
    Measurable (fun x : A => (x, r)) := measurable_id.prodMk measurable_const

private abbrev Mark := ℝ × Observation
private abbrev AugmentedCounts := (profiniteIntValue × Mark) × (ℚ → Corrections)

private instance : OpensMeasurableSpace (ℚ → Corrections) :=
  @Pi.opensMeasurableSpace ℚ (fun _ => Corrections) inferInstance
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance : TopologicalSpace (ProbabilityMeasure AugmentedCounts) :=
  @ProbabilityMeasure.instTopologicalSpace AugmentedCounts inferInstance inferInstance inferInstance

private instance : OpensMeasurableSpace (AugmentedCounts × ℝ) :=
  @Prod.opensMeasurableSpace AugmentedCounts ℝ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (secondCountableTopologyEither_of_right _ _)

private instance : TopologicalSpace (ProbabilityMeasure (AugmentedCounts × ℝ)) :=
  @ProbabilityMeasure.instTopologicalSpace (AugmentedCounts × ℝ)
    inferInstance inferInstance inferInstance

private def reassociate (x : MarkedObservation) : profiniteIntValue × Mark :=
  (x.1.1, x.1.2, x.2)

private theorem continuousReassociate : Continuous reassociate :=
  continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)

private def countMark (θ : ℝ) (N : ℕ+) (n : ℕ) : Mark :=
  ((n : ℝ) / N.val, primitiveGaussianPoisson θ N.val n)

private def addCorrections (x : profiniteIntValue × Mark) : AugmentedCounts :=
  (x, fun s => residueCorrections (primitiveResidue s x.1))

private theorem measurableAddCorrections : Measurable addCorrections :=
  measurable_id.prodMk (Measurable.of_eval fun s =>
    measurableCorrections.comp
      ((continuousPrimitiveResidue s).measurable.comp measurable_fst))

private def displayCounts (x : AugmentedCounts × ℝ) : MarkedCounts :=
  ((x.1.1.1, x.1.1.2.1), fun s =>
    let g := x.1.1.2.2.1 s
    let c := x.1.2 s
    (g, g + c.1 * x.2, g + c.2.1 * x.2, x.1.1.2.2.2 s, c))

private theorem continuousDisplayCounts : Continuous displayCounts := by
  apply (continuous_fst.fst.fst.prodMk continuous_fst.fst.snd.fst).prodMk
  apply continuous_pi
  intro s
  have hg : Continuous (fun x : AugmentedCounts × ℝ => x.1.1.2.2.1 s) :=
    (continuous_apply s).comp continuous_fst.fst.snd.snd.fst
  have hq : Continuous (fun x : AugmentedCounts × ℝ => x.1.1.2.2.2 s) :=
    (continuous_apply s).comp continuous_fst.fst.snd.snd.snd
  have hc : Continuous (fun x : AugmentedCounts × ℝ => x.1.2 s) :=
    (continuous_apply s).comp continuous_fst.snd
  exact hg.prodMk ((hg.add (hc.fst.mul continuous_snd)).prodMk
    ((hg.add (hc.snd.fst.mul continuous_snd)).prodMk (hq.prodMk hc)))

private theorem displayCounts_sample (θ : ℝ) (N : ℕ+) (n : ℕ) :
    displayCounts
        (((diagonalValue n, countMark θ N n),
          fun s => affineCorrections (fun _ => (0, 0, 0)) s n),
          (Real.sqrt (CountRowsSpec.countPrimeReciprocalSum N.val))⁻¹) =
      ((diagonalValue n, (n : ℝ) / N.val), countRow zeroCountDefaults θ N.val n) := by
  refine Prod.ext ?_ ?_
  · rfl
  funext s
  by_cases h : 0 < primitiveArgument s n
  · have hn : (primitiveArgument s n).toNat ≠ 0 := by omega
    simp only [displayCounts, countMark, GaussianPoissonLawSpec.primitiveGaussianPoisson,
      DivisorCorrectionsSpec.affineCorrections, JointCountsSpec.countRow, CoreSpec.signedExtension,
      h, JointCountsSpec.countReading, CountRowsSpec.centeredOmega, hn, ↓reduceIte,
      DivisorCorrectionsSpec.integerCorrections]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    · rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
  · simp [displayCounts, countMark, GaussianPoissonLawSpec.primitiveGaussianPoisson,
      DivisorCorrectionsSpec.affineCorrections, JointCountsSpec.countRow, CoreSpec.signedExtension,
      zeroCountDefaults, h]

private theorem jointCountConvergenceZero (θ : ℝ≥0) (hθ : 0 < θ) (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j).val) atTop atTop) :
    Tendsto (fun j => jointCountLaw zeroCountDefaults θ (N j)) atTop (𝓝 (jointCountTarget θ)) := by
  let μ (j : ℕ) := (CoreSpec.uniformPrefix (N j).val (N j).pos).map
    (fun n => (n, countMark θ (N j) n))
  let base (x : ℕ × Mark) : profiniteIntValue × Mark := (diagonalValue x.1, x.2)
  let augment (x : ℕ × Mark) : AugmentedCounts :=
    (base x, fun s => affineCorrections (fun _ => (0, 0, 0)) s x.1)
  have hBase : Measurable base :=
    ((measurable_of_countable (fun n : ℕ => diagonalValue n)).comp measurable_fst).prodMk
      measurable_snd
  have hAugment : Measurable augment :=
    hBase.prodMk (Measurable.of_eval fun s =>
      (measurable_of_countable (affineCorrections (fun _ => (0, 0, 0)) s)).comp measurable_fst)
  have hm j : (μ j).map Prod.fst = CoreSpec.uniformPrefix (N j).val (N j).pos := by
    rw [probMapMap _ (measurable_of_countable _) measurable_fst]
    apply Subtype.ext
    exact Measure.map_id
  have hb j : (μ j).map base = (markedGaussianPoisson θ (N j)).map reassociate := by
    change ((CoreSpec.uniformPrefix (N j).val (N j).pos).map
      (fun n => (n, countMark θ (N j) n))).map base =
      ((CoreSpec.uniformPrefix (N j).val (N j).pos).map _).map reassociate
    rw [probMapMap _ (measurable_of_countable _) continuousReassociate.measurable,
      probMapMap _ (measurable_of_countable _) hBase]
    simp only [Function.comp_def, countMark,
      base, diagonalValue, Int.cast_natCast, reassociate]
  have hbase := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (gaussianPoissonLaw θ hθ N hN) continuousReassociate
  have hj : Tendsto (fun j => (μ j).map augment) atTop
      (𝓝 (((markedGaussianPoissonTarget θ).map reassociate).map addCorrections)) :=
    jointCorrections _ N μ _ hN hm (by
      change Tendsto (fun j => (μ j).map base) atTop _
      simpa only [hb] using hbase)
  let r (j : ℕ) := (Real.sqrt (CountRowsSpec.countPrimeReciprocalSum (N j).val))⁻¹
  have hr : Tendsto r atTop (𝓝 0) := inverseSqrtCount.comp hN
  have hd := continuous_diracProba.continuousAt.tendsto.comp hr
  have hp : Tendsto (fun j => ((μ j).map augment).prod (diracProba (r j))) atTop
      (𝓝 ((((markedGaussianPoissonTarget θ).map reassociate).map addCorrections).prod
        (diracProba 0))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hj.prodMk_nhds hd)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp continuousDisplayCounts
  convert h using 2
  · rename_i j
    dsimp only [μ]
    rw [prodDirac, probMapMap _ (measurableAttach _)
      continuousDisplayCounts.measurable, probMapMap _ hAugment
      (continuousDisplayCounts.measurable.comp (measurableAttach _)),
      probMapMap _ (measurable_of_countable _)
      ((continuousDisplayCounts.measurable.comp (measurableAttach _)).comp
        hAugment)]
    change (CoreSpec.uniformPrefix (N j).val (N j).pos).map _ = _
    congr 1
    funext n
    exact (displayCounts_sample θ (N j) n).symm
  · rw [prodDirac, probMapMap _ (measurableAttach _)
      continuousDisplayCounts.measurable, probMapMap _ measurableAddCorrections
      (continuousDisplayCounts.measurable.comp (measurableAttach _)),
      probMapMap _ continuousReassociate.measurable
        ((continuousDisplayCounts.measurable.comp (measurableAttach _)).comp
          measurableAddCorrections)]
    simp [JointCountsSpec.jointCountTarget, Function.comp_def, displayCounts, addCorrections, reassociate]

section Defaults

set_option synthInstance.maxSize 512

private abbrev MarkedReading := (profiniteIntValue × ℝ) × CountReading

private instance {ι : Type} [Countable ι] : BorelSpace (ι → MarkedReading) :=
  @Pi.borelSpace ι (fun _ => MarkedReading) inferInstance
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private instance {ι : Type} [Countable ι] :
    TopologicalSpace (ProbabilityMeasure (ι → MarkedReading)) :=
  @ProbabilityMeasure.instTopologicalSpace (ι → MarkedReading)
    inferInstance inferInstance inferInstance

private instance : PolishSpace MarkedReading := by
  change PolishSpace ((OrdinaryV89.ProfiniteInt × ℝ) × CountReading)
  infer_instance

private def distributeMark (x : MarkedCounts) (s : ℚ) : MarkedReading := (x.1, x.2 s)

private theorem continuousDistributeMark : Continuous distributeMark :=
  continuous_pi fun s => continuous_fst.prodMk ((continuous_apply s).comp continuous_snd)

set_option maxHeartbeats 800000 in
private theorem finiteDefaultError (default : ℚ → CountReading) (θ : ℝ≥0)
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j).val) atTop atTop) (H : Finset ℚ)
    (h : Tendsto (fun j => (jointCountLaw zeroCountDefaults θ (N j)).map
      (H.restrict ∘ distributeMark)) atTop
      (𝓝 ((jointCountTarget θ).map (H.restrict ∘ distributeMark)))) :
    Tendsto (fun j => (jointCountLaw default θ (N j)).map (H.restrict ∘ distributeMark)) atTop
      (𝓝 ((jointCountTarget θ).map (H.restrict ∘ distributeMark))) := by
  let read (d : ℚ → CountReading) (j n : ℕ) : H → MarkedReading :=
    fun s => ((diagonalValue n, (n : ℝ) / (N j).val), countRow d θ (N j).val n s.val)
  let μ (j : ℕ) := CoreSpec.uniformPrefix (N j).val (N j).pos
  have hmap (d : ℚ → CountReading) (j : ℕ) :
      (jointCountLaw d θ (N j)).map (H.restrict ∘ distributeMark) = (μ j).map (read d j) :=
    probMapMap _ (measurable_of_countable _) (Finset.measurable_restrict H |>.comp
      continuousDistributeMark.measurable)
  simp only [hmap] at h ⊢
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  let E (j : ℕ) : ℝ≥0∞ := ∑ s : H, (s.val.num.natAbs : ℝ≥0∞) / (N j).val
  have hE : Tendsto E atTop (𝓝 0) := by
    simp only [E, ENNReal.div_eq_inv_mul]
    simpa using tendsto_finsetSum Finset.univ fun (s : H) _ =>
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_inv_nat_nhds_zero.comp hN)
        (Or.inr (ENNReal.natCast_ne_top s.val.num.natAbs))
  have hle (j : ℕ) :
      ((μ j).map (read default j) : Measure _) F ≤
        ((μ j).map (read zeroCountDefaults j) : Measure _) F + E j := by
    rw [ProbabilityMeasure.map_apply' _ (measurable_of_countable _).aemeasurable hF.measurableSet,
      ProbabilityMeasure.map_apply' _ (measurable_of_countable _).aemeasurable hF.measurableSet]
    let bad : H → Set ℕ := fun s => {n | primitiveArgument s.val n ≤ 0}
    refine ((measure_mono (t := (read zeroCountDefaults j) ⁻¹' F ∪ ⋃ s, bad s) ?_).trans
      (measure_union_le _ _)).trans (add_le_add_right ?_ _)
    · intro n hn
      by_cases hb : ∃ s : H, n ∈ bad s
      · exact Or.inr (mem_iUnion.mpr hb)
      · refine Or.inl ?_
        have he : read zeroCountDefaults j n = read default j n := by
          funext s
          have hp : 0 < primitiveArgument s.val n := lt_of_not_ge (fun hn => hb ⟨s, hn⟩)
          simp [read, JointCountsSpec.countRow, CoreSpec.signedExtension, hp]
        rwa [mem_preimage, he]
    · exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun s _ =>
        initialArguments s.val (N j))
  let f (j : ℕ) := ((μ j).map (read default j) : Measure _) F
  let g (j : ℕ) := ((μ j).map (read zeroCountDefaults j) : Measure _) F
  change limsup f atTop ≤ _
  have hclosed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF
  calc
    limsup f atTop ≤ limsup (fun j => g j + E j) atTop :=
      limsup_le_limsup (Eventually.of_forall hle)
    _ = limsup g atTop := ENNReal.limsup_add_of_right_tendsto_zero hE g
    _ ≤ _ := hclosed

theorem jointCountConvergence : jointCountConvergenceStatement := by
  intro default θ hθ N hN
  let decode (x : ℚ → MarkedReading) : MarkedCounts := ((x 0).1, fun s => (x s).2)
  have hd : Continuous decode := ((continuous_apply (0 : ℚ)).fst).prodMk
    (continuous_pi fun s => (continuous_apply s).snd)
  have hb : Tendsto (fun j => (jointCountLaw default θ (N j)).map distributeMark)
      atTop (𝓝 ((jointCountTarget θ).map distributeMark)) := by
    apply (ComplexShiftLimits.WindowConvergence.weakConverges_product_iff
      (E := fun _ : ℚ => MarkedReading) _ _).mpr
    intro H
    simp only [probMapMap _ continuousDistributeMark.measurable (Finset.measurable_restrict H)]
    exact finiteDefaultError default θ N hN H
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
        (jointCountConvergenceZero θ hθ N hN)
        ((Finset.continuous_restrict H).comp continuousDistributeMark))
  have hdecode (μ : ProbabilityMeasure MarkedCounts) : (μ.map distributeMark).map decode = μ := by
    rw [probMapMap _ continuousDistributeMark.measurable hd.measurable,
      show decode ∘ distributeMark = id from rfl]
    exact Subtype.ext Measure.map_id
  simpa only [hdecode] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hb hd


end Defaults

open ShiftLimits.ProcessSpec ShiftLimits.EntropySpec in
theorem correctionProcessZeroEntropy : correctionProcessZeroEntropyStatement := by
  let ρ : ProbabilityMeasure profiniteIntValue := ⟨haarValue, inferInstance⟩
  let P (z : profiniteIntValue) : Path profiniteIntValue := fun h => translateValue h z
  let F (x : Path profiniteIntValue) : Path (ℚ → Corrections) :=
    fun h s => residueCorrections (primitiveResidue s (x h))
  have hP : Measurable P := Measurable.of_eval fun h => by
    change Measurable (fun z : profiniteIntValue => z + (h : profiniteIntValue))
    exact measurable_id.add measurable_const
  have hF : Measurable F := Measurable.of_eval fun h => Measurable.of_eval fun s =>
    measurableCorrections.comp
      ((continuousPrimitiveResidue s).measurable.comp (measurable_pi_apply h))
  have hFactor : (ρ.map P).map F = correctionProcess := probMapMap ρ hP hF
  obtain ⟨hstationary, hzero⟩ := EntropyRates.residueRateZero
  change Stationary (ρ.map P) at hstationary
  change processEntropy (ρ.map P) = 0 at hzero
  change Stationary correctionProcess ∧ processEntropy correctionProcess = 0
  rw [← hFactor]
  constructor
  · change (ρ.map P).map shift = ρ.map P at hstationary
    change ((ρ.map P).map F).map shift = (ρ.map P).map F
    rw [probMapMap _ hF ShiftLimits.measurable_shift, show shift ∘ F = F ∘ shift from rfl,
      ← probMapMap _ ShiftLimits.measurable_shift hF, hstationary]
  · exact le_antisymm ((EntropyRates.factorRateLe _ hstationary F hF (Eventually.of_forall fun _ => rfl)).trans
      hzero.le) bot_le

end
end ArithmeticShiftLaws
