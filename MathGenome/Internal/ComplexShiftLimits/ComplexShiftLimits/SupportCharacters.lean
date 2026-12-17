import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SupportCharacters
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTests
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralRadius
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology BigOperators

set_option synthInstance.maxSize 256

namespace ComplexShiftLimits.SupportCharacters

open ShiftSpec (Positive Path ProcessLaw extend jointRow empiricalLaw uniformPrefix IsShiftLimitAlong
  IsOrdinaryShiftLimitAlong IsFullShiftLimit)
open ShiftLimits.ProcessSpec (shiftedRow)
open SupportCharactersSpec
open PowerCorrectionSpec
open GeneralModulusSpec (Alphabet integerObservation residueObservation)
open ResidueSpec
open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private residueObservation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus
open private tendsto_map_parameter from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift

noncomputable section
open Classical

private theorem map_empirical {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    (a : Path E) (b : Path F) (T : Path E → Path F) (hT : Measurable T)
    (h : ∀ n, T (shiftedRow a n) = shiftedRow b n) (N : Positive) :
    (empiricalLaw a N).map T = empiricalLaw b N := by
  change ((uniformPrefix N).map (shiftedRow a)).map T = (uniformPrefix N).map (shiftedRow b)
  rw [probability_map_comp _ (measurable_of_countable _) hT]
  congr 1
  funext n
  exact h n

private def modulusPath (x : Path ℂ) : Path ℝ := fun h => ‖x h‖

private theorem continuous_modulusPath : Continuous modulusPath :=
  continuous_pi fun h => (continuous_apply h).norm

private theorem normRow (f : Positive → ℂ) (N : Positive) :
    (empiricalLaw (extend f) N).map modulusPath =
      empiricalLaw (extend (fun n => ‖f n‖)) N := by
  apply map_empirical _ _ _ continuous_modulusPath.measurable
  intro n
  funext h
  by_cases hh : 0 < (n : ℤ) + h <;>
    simp [modulusPath, shiftedRow, ShiftSpec.extend, hh]

private theorem nonzero_of_retained {s : ℕ} (f : Fin s → Positive → ℂ)
    (i : ↥(retainedCoordinates f)) (hmod : FullModulusWords f)
    (N : ℕ → Positive) (ν : ProcessLaw ℂ) (hν : IsOrdinaryShiftLimitAlong (f i) N ν) :
    ν ≠ BadPrimesSpec.zeroLaw := by
  intro hz
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (tendsto_atTop.mp hν.1 (b : ℕ)).mono fun _ hb => hb
  obtain ⟨η, hη⟩ := hmod i
  have hn := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν.2
    continuous_modulusPath
  change Tendsto (fun j => (empiricalLaw (extend (f i)) (N j)).map modulusPath)
    atTop (𝓝 (ν.map modulusPath)) at hn
  have hzero : BadPrimesSpec.zeroLaw.map modulusPath =
      (⟨Measure.dirac (0 : Path ℝ), Measure.dirac.isProbabilityMeasure⟩ : ProcessLaw ℝ) := by
    apply Subtype.ext
    change ((BadPrimesSpec.zeroLaw.map modulusPath : ProcessLaw ℝ) : Measure (Path ℝ)) = _
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map modulusPath (Measure.dirac (0 : Path ℂ)) = _
    rw [Measure.map_dirac]
    congr 1
    funext h
    exact norm_zero
  rw [hz, hzero] at hn
  simp only [normRow] at hn
  have he := tendsto_nhds_unique (hη.comp hN) hn
  apply (mem_retainedCoordinates f i).mp i.property
  change IsFullShiftLimit (extend (fun n => ‖f i n‖)) _
  rwa [← he]

private def magnitudeAndSupport (f : Positive → ℂ) : Path (ℝ × ℝ) :=
  extend fun n => (‖f n‖, if f n = 0 then 0 else 1)

private theorem measurable_compatible :
    MeasurableSet {x : Path (ℝ × ℝ) | ∀ h, (x h).2 = if (x h).1 = 0 then 0 else 1} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun h =>
    measurableSet_eq_fun ((measurable_pi_apply h).snd)
      (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply h).fst measurable_const)
        measurable_const measurable_const)

private theorem modulusSupportLimit (f : Positive → ℂ) (N : ℕ → Positive)
    (ν : ProcessLaw ℂ) (hm : IsMultiplicative f) (hν : IsOrdinaryShiftLimitAlong f N ν)
    (hnz : ν ≠ BadPrimesSpec.zeroLaw) :
    ∃ ρ : ProcessLaw (ℝ × ℝ), IsShiftLimitAlong (fun _ => magnitudeAndSupport f) N ρ ∧
      ∀ᵐ x ∂(ρ : Measure (Path (ℝ × ℝ))), ∀ h, (x h).2 = if (x h).1 = 0 then 0 else 1 := by
  obtain ⟨hf, ha⟩ := GeneralRadius.admissibility f N ν hm hν hnz
  obtain ⟨c, hc, -⟩ := GeneralRadius.finiteDrift f N ν hm hν hnz
  let J := canonicalCorrection f
  let a := canonicalLogWeight f
  let haar : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let model (z : ProfiniteInt) : ProfiniteInt × Path Alphabet := (z, residueObservation J a z)
  let read (y : ProfiniteInt × Path Alphabet) : Path (ℝ × ℝ) := fun h => (y.2 h).2
  let scale (p : ℝ × Path (ℝ × ℝ)) : Path (ℝ × ℝ) :=
    fun h => (p.1 * (p.2 h).1, (p.2 h).2)
  have hmodel : Measurable model :=
    measurable_id.prodMk (residueObservation_measurable J a)
  have hread : Continuous read :=
    continuous_pi fun h => ((continuous_apply h).comp continuous_snd).snd
  have hscale : Continuous scale := continuous_pi fun h =>
    (continuous_fst.mul ((continuous_apply h).comp continuous_snd).fst).prodMk
      ((continuous_apply h).comp continuous_snd).snd
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (tendsto_atTop.mp hν.1 (b : ℕ)).mono fun _ hb => hb
  have hfull := (GeneralModulus.canonicalLimit f hf hm ha).comp hN
  change Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
    ((n : ProfiniteInt), integerObservation f J a (N j) n))) atTop (𝓝 (haar.map model)) at hfull
  have hout := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hfull hread
  let normalized (j : ℕ) := extend (fun n : Positive =>
    (Real.exp (-correctionCentre a (N j)) * ‖f n‖, if f n = 0 then (0 : ℝ) else 1))
  have heq (j : ℕ) : read ∘ (fun n : ℕ =>
      ((n : ProfiniteInt), integerObservation f J a (N j) n)) = shiftedRow (normalized j) := by
    funext n h
    by_cases hh : 0 < (n : ℤ) + h <;>
      simp [read, normalized, integerObservation, shiftedRow, ShiftSpec.extend, hh]
  simp_rw [probability_map_comp _ (measurable_of_countable _) hread.measurable, heq] at hout
  change Tendsto (fun j => empiricalLaw (normalized j) (N j)) atTop
    (𝓝 ((haar.map model).map read)) at hout
  have hscaled := tendsto_map_parameter hout (Real.continuous_exp.continuousAt.tendsto.comp hc) hscale
  let rows (j : ℕ) := scale (Real.exp (correctionCentre a (N j)), normalized j)
  have hscaledEq (j : ℕ) : ((empiricalLaw (normalized j) (N j)).map (fun x =>
      scale (Real.exp (correctionCentre a (N j)), x))) = empiricalLaw (rows j) (N j) := by
    exact map_empirical _ _ _ (hscale.measurable.comp (measurable_const.prodMk measurable_id))
      (fun _ => rfl) _
  have hrows := hscaled.congr (fun j => hscaledEq j)
  let ρ := ((haar.map model).map read).map (fun x => scale (Real.exp c, x))
  refine ⟨ρ, ?_, ?_⟩
  · apply (ShiftLimits.isShiftLimitAlong_iff_agree_on_prefix rows (fun _ => magnitudeAndSupport f) N ρ ?_).mp
      ⟨hν.1, hrows⟩
    intro j h hh
    have hpos : 0 < h := by have := hh.1; omega
    simp [rows, scale, normalized, magnitudeAndSupport, ShiftSpec.extend, hpos,
      ← mul_assoc, ← Real.exp_add]
  · have hs : Measurable (fun x => scale (Real.exp c, x)) :=
      hscale.measurable.comp (measurable_const.prodMk measurable_id)
    have hmap : ρ = haar.map (fun z => scale (Real.exp c, read (model z))) := by
      dsimp [ρ]
      rw [probability_map_comp _ hmodel hread.measurable,
        probability_map_comp _ (hread.measurable.comp hmodel) hs]
      rfl
    rw [hmap, ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff (μ := (haar : Measure ProfiniteInt))
      (f := fun z => scale (Real.exp c, read (model z)))
      ((hs.comp (hread.measurable.comp hmodel)).aemeasurable) measurable_compatible).mpr
    apply ae_of_all
    intro z h
    change (if residueCorrection J (translate h z) = 0 then (0 : ℝ) else 1) =
      if Real.exp c * (‖residueCorrection J (translate h z)‖ *
        RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights a) (translate h z)) = 0
      then 0 else 1
    simp [(Real.exp_pos c).ne', (unmaskedRadiusPos _ _ _).ne']

private theorem measurable_withSupport {ι : Type} [Countable ι] :
    Measurable (withSupport (ι := ι)) := by
  refine measurable_id.prodMk (Measurable.of_eval fun h => Measurable.of_eval fun i => ?_)
  exact Measurable.ite
    (measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_pi_apply h)) measurable_const)
    measurable_const measurable_const

private theorem withSupport_fst {ι : Type} [Countable ι] (μ : ProcessLaw (ι → ℂ)) :
    (μ.map withSupport).map Prod.fst = μ := by
  rw [probability_map_comp _ measurable_withSupport measurable_fst]
  apply Subtype.ext
  change ((μ.map id : ProcessLaw (ι → ℂ)) : Measure (Path (ι → ℂ))) = _
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_id]
  rfl

private theorem tight_withSupport {ι : Type} [Finite ι] (laws : ℕ → ProcessLaw (ι → ℂ))
    (μ : ProcessLaw (ι → ℂ)) (h : Tendsto laws atTop (𝓝 μ)) :
    IsCompact (closure (range fun j => (laws j).map withSupport)) := by
  let := upgradeIsCompletelyMetrizable (Path (ι → ℂ))
  let := upgradeIsCompletelyMetrizable (Path (ι → ℂ) × Path (ι → Fin 2))
  have hcompact : IsCompact (closure (range laws)) :=
    h.isCompact_insert_range.closure_of_subset (subset_insert _ _)
  let S := range fun j => ((laws j).map withSupport :
    Measure (Path (ι → ℂ) × Path (ι → Fin 2)))
  have hfst : Measure.fst '' S ⊆ ((↑) : ProcessLaw (ι → ℂ) → Measure (Path (ι → ℂ))) ''
      range laws := by
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨laws j, mem_range_self _, ?_⟩
    have hj := congrArg (fun p : ProcessLaw (ι → ℂ) => (p : Measure (Path (ι → ℂ))))
      (withSupport_fst (laws j))
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.fst] using hj.symm
  have htight : IsTightMeasureSet S := IsTightMeasureSet.prodMk
    ((isTightMeasureSet_of_isCompact_closure hcompact).subset hfst)
    IsTightMeasureSet.of_compactSpace
  apply isCompact_closure_of_isTightMeasureSet
  convert htight using 1
  ext η
  exact ⟨fun ⟨_, ⟨j, rfl⟩, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨_, mem_range_self j, hj⟩⟩

private def readCoordinate {ι : Type} (i : ι)
    (x : Path (ι → ℂ) × Path (ι → Fin 2)) : Path (ℝ × ℝ) :=
  fun h => (‖x.1 h i‖, (x.2 h i).val)

private theorem continuous_readCoordinate {ι : Type} (i : ι) :
    Continuous (readCoordinate i) := by
  exact continuous_pi fun h =>
    (((continuous_apply i).comp ((continuous_apply h).comp continuous_fst)).norm).prodMk
      ((continuous_of_discreteTopology : Continuous fun j : Fin 2 => (j.val : ℝ)).comp
        ((continuous_apply i).comp ((continuous_apply h).comp continuous_snd)))

private theorem readCoordinate_empirical {ι : Type} [Countable ι] (f : ι → Positive → ℂ)
    (i : ι) (N : Positive) :
    ((empiricalLaw (jointRow f) N).map withSupport).map (readCoordinate i) =
      empiricalLaw (magnitudeAndSupport (f i)) N := by
  erw [probability_map_comp _ measurable_withSupport (continuous_readCoordinate i).measurable]
  apply map_empirical _ _ _
    ((continuous_readCoordinate i).measurable.comp measurable_withSupport)
  intro n
  funext h
  change (‖extend (f i) ((n : ℤ) + h)‖, ((if extend (f i) ((n : ℤ) + h) = 0 then
    (0 : Fin 2) else 1).val : ℝ)) = magnitudeAndSupport (f i) ((n : ℤ) + h)
  by_cases hh : 0 < (n : ℤ) + h
  · simp only [magnitudeAndSupport, ShiftSpec.extend, hh, dite_true]
    split <;> simp_all
  · simp [magnitudeAndSupport, ShiftSpec.extend, hh]

private theorem identify_support {ι : Type} [Countable ι]
    (κ : ProbabilityMeasure (Path (ι → ℂ) × Path (ι → Fin 2)))
    (h : ∀ i, ∀ᵐ x ∂((κ.map (readCoordinate i) : ProcessLaw (ℝ × ℝ)) :
      Measure (Path (ℝ × ℝ))), ∀ h, (x h).2 = if (x h).1 = 0 then 0 else 1) :
    κ = (κ.map Prod.fst).map withSupport := by
  have heach (i : ι) : ∀ᵐ x ∂(κ : Measure (Path (ι → ℂ) × Path (ι → Fin 2))), ∀ h,
      x.2 h i = if x.1 h i = 0 then 0 else 1 := by
    have hi := h i
    rw [ProbabilityMeasure.toMeasure_map,
      ae_map_iff (continuous_readCoordinate i).measurable.aemeasurable measurable_compatible] at hi
    filter_upwards [hi] with x hx k
    have hk := hx k
    change ((x.2 k i).val : ℝ) = (if ‖x.1 k i‖ = 0 then 0 else 1) at hk
    by_cases hz : x.1 k i = 0
    · simp [hz] at hk ⊢
      exact hk
    · simp [hz] at hk ⊢
      exact Fin.ext (Nat.cast_eq_one.mp hk)
  erw [probability_map_comp _ measurable_fst measurable_withSupport]
  apply Subtype.ext
  change (κ : Measure (Path (ι → ℂ) × Path (ι → Fin 2))) =
    ((κ.map (withSupport ∘ Prod.fst)) : Measure (Path (ι → ℂ) × Path (ι → Fin 2)))
  rw [ProbabilityMeasure.toMeasure_map]
  calc
    _ = Measure.map id (κ : Measure (Path (ι → ℂ) × Path (ι → Fin 2))) :=
      Measure.map_id.symm
    _ = _ := Measure.map_congr ?_
  filter_upwards [ae_all_iff.mpr heach] with x hx
  exact Prod.ext rfl (funext fun h => funext fun i => hx i h)

theorem supportAlong : supportAlongStatement := by
  intro s f N μ hmul hmod hμ
  let ι := ↥(retainedCoordinates f)
  let a := jointRow (retainedTuple f)
  let laws (j : ℕ) := empiricalLaw a (N j)
  have hlim : Tendsto laws atTop (𝓝 μ) := hμ.2
  have hcoord (i : ι) :
      ∃ ρ : ProcessLaw (ℝ × ℝ),
        Tendsto (fun j => ((laws j).map withSupport).map (readCoordinate i)) atTop (𝓝 ρ) ∧
        ∀ᵐ x ∂(ρ : Measure (Path (ℝ × ℝ))), ∀ h,
          (x h).2 = if (x h).1 = 0 then 0 else 1 := by
    let component : Path (ι → ℂ) → Path ℂ := fun x h => x h i
    have hcomp : Continuous component :=
      continuous_pi fun h => (continuous_apply i).comp (continuous_apply h)
    have hc := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hcomp
    have he (j : ℕ) : (laws j).map component = empiricalLaw (extend (f i)) (N j) :=
      map_empirical a _ component hcomp.measurable (fun _ => rfl) _
    simp only [he] at hc
    have hsingle : IsOrdinaryShiftLimitAlong (f i) N (μ.map component) := ⟨hμ.1, hc⟩
    obtain ⟨ρ, hρ, hcompat⟩ := modulusSupportLimit (f i) N (μ.map component)
      (hmul i) hsingle (nonzero_of_retained f i hmod N _ hsingle)
    refine ⟨ρ, ?_, hcompat⟩
    have hr := hρ.2
    change Tendsto (fun j => empiricalLaw (magnitudeAndSupport (f i)) (N j)) atTop (𝓝 ρ) at hr
    simp only [laws, a, readCoordinate_empirical]
    exact hr
  have hcompact := tight_withSupport laws μ hlim
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun j =>
    subset_closure (mem_range_self j))
  intro κ _ hκ
  obtain ⟨ψ, hψ, hsub⟩ := hκ.tendsto_subseq
  have hfst := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hsub continuous_fst
  have hfsteq : κ.map Prod.fst = μ := by
    simp only [Function.comp_apply, withSupport_fst] at hfst
    exact tendsto_nhds_unique hfst (hlim.comp hψ.tendsto_atTop)
  rw [← hfsteq]
  apply identify_support
  intro i
  obtain ⟨ρ, hρ, hcompat⟩ := hcoord i
  have hread := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hsub
    (continuous_readCoordinate i)
  rw [tendsto_nhds_unique hread (hρ.comp hψ.tendsto_atTop)]
  exact hcompat

-- Portmanteau applied to the closure of each inverse image gives the mapping
-- theorem when the exceptional discontinuities have limit measure zero.
private theorem tendsto_map_of_ae_continuousAt {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    {laws : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {F : X → Y}
    (h : Tendsto laws atTop (𝓝 μ)) (hm : Measurable F)
    (hc : ∀ᵐ x ∂(μ : Measure X), ContinuousAt F x) :
    Tendsto (fun j => (laws j).map F) atTop (𝓝 (μ.map F)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro A hA
  let B := F ⁻¹' A
  have hB : MeasurableSet B := hm hA.measurableSet
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm hA.measurableSet]
  have heq : (μ : Measure X) (closure B) = (μ : Measure X) B := by
    apply measure_congr
    filter_upwards [hc] with x hx
    exact propext ⟨fun hxB =>
      closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact hy) hA (mem_closure_image hx hxB),
      fun hxB => subset_closure hxB⟩
  exact (limsup_le_limsup (Eventually.of_forall fun j =>
    measure_mono (μ := (laws j : Measure X)) (subset_closure : B ⊆ closure B))).trans
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure).trans_eq heq)

private def characterOnSupport {ι : Type} [Fintype ι] (v : ι → ℤ)
    (x : Path (ι → ℂ) × Path (ι → Fin 2)) : Path ℂ :=
  fun h => if ∀ i, x.2 h i = 1 then
    ∏ i, (x.1 h i / (‖x.1 h i‖ : ℂ)) ^ v i
  else 0

private theorem characterOnSupport_comp {ι : Type} [Fintype ι] (v : ι → ℤ) :
    characterOnSupport v ∘ withSupport = characterWord v := by
  funext x h
  simp [characterOnSupport, characterWord, withSupport, ite_eq_right_iff]

private theorem measurable_characterOnSupport {ι : Type} [Fintype ι] (v : ι → ℤ) :
    Measurable (characterOnSupport v) := by
  apply Measurable.of_eval
  intro h
  let B : Set (ι → Fin 2) := {b | ∀ i, b i = 1}
  have hB : Measurable (fun x : Path (ι → ℂ) × Path (ι → Fin 2) => x.2 h) :=
    (measurable_pi_apply h).comp measurable_snd
  refine Measurable.ite (hB (t := B) (isOpen_discrete B).measurableSet) ?_ measurable_const
  apply Finset.measurable_prod
  intro i _
  have hm : Measurable (fun x : Path (ι → ℂ) × Path (ι → Fin 2) => x.1 h i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply h).comp measurable_fst)
  have hd : Measurable (fun x : Path (ι → ℂ) × Path (ι → Fin 2) =>
      x.1 h i / (‖x.1 h i‖ : ℂ)) := hm.div (Complex.continuous_ofReal.measurable.comp hm.norm)
  exact hd.pow_const (v i)

private theorem continuousAt_characterOnSupport {ι : Type} [Fintype ι] (v : ι → ℤ)
    (x : Path (ι → ℂ)) : ContinuousAt (characterOnSupport v) (withSupport x) := by
  apply continuousAt_pi.mpr
  intro h
  let T := Path (ι → ℂ) × Path (ι → Fin 2)
  have hb : ∀ᶠ y : T in 𝓝 (withSupport x), y.2 h = (withSupport x).2 h :=
    ((continuous_apply h).comp continuous_snd).continuousAt <|
      (isOpen_discrete _).mem_nhds (mem_singleton _)
  have hgate : ∀ᶠ y : T in 𝓝 (withSupport x),
      (∀ i, y.2 h i = 1) ↔ ∀ i, x h i ≠ 0 := by
    filter_upwards [hb] with y hy
    rw [hy]
    simp [withSupport, ite_eq_right_iff]
  by_cases hx : ∀ i, x h i ≠ 0
  · have hp : ContinuousAt (fun y : T =>
        ∏ i, (y.1 h i / (‖y.1 h i‖ : ℂ)) ^ v i) (withSupport x) := by
      apply tendsto_finsetProd
      intro i _
      have hi : Continuous (fun y : T => y.1 h i) :=
        (continuous_apply i).comp ((continuous_apply h).comp continuous_fst)
      have hnorm : (‖x h i‖ : ℂ) ≠ 0 := by simpa using hx i
      have hc : ContinuousAt (fun y : T => y.1 h i / (‖y.1 h i‖ : ℂ)) (withSupport x) :=
        hi.continuousAt.div (Complex.continuous_ofReal.comp hi.norm).continuousAt hnorm
      exact ContinuousAt.comp_of_eq
        (continuousAt_zpow₀ (x h i / (‖x h i‖ : ℂ)) (v i)
          (Or.inl (div_ne_zero (hx i) hnorm))) hc rfl
    apply hp.congr
    filter_upwards [hgate] with y hy
    simp [characterOnSupport, hy.mpr hx]
  · apply ContinuousAt.congr (f := fun _ : T => (0 : ℂ)) continuousAt_const
    filter_upwards [hgate] with y hy
    have hn : ¬∀ i, y.2 h i = 1 := fun h' => hx (hy.mp h')
    simp [characterOnSupport, hn]

private theorem character_empirical {ι : Type} [Fintype ι] (f : ι → Positive → ℂ)
    (v : ι → ℤ) (N : Positive) :
    ((empiricalLaw (jointRow f) N).map withSupport).map (characterOnSupport v) =
      empiricalLaw (extend (maskedCharacter f v)) N := by
  rw [probability_map_comp _ measurable_withSupport (measurable_characterOnSupport v),
    characterOnSupport_comp]
  have hc : Measurable (characterWord v) := by
    rw [← characterOnSupport_comp]
    exact (measurable_characterOnSupport v).comp measurable_withSupport
  apply map_empirical _ _ _ hc
  intro n
  funext h
  let k : ℤ := (n : ℤ) + h
  by_cases hk : 0 < k
  · let m : Positive := ⟨k.toNat, by omega⟩
    have he (i : ι) : shiftedRow (jointRow f) n h i = f i m := by
      change extend (f i) k = _
      simp [ShiftSpec.extend, hk, m]
    have he' : shiftedRow (extend (maskedCharacter f v)) n h = maskedCharacter f v m := by
      change extend (maskedCharacter f v) k = _
      simp [ShiftSpec.extend, hk, m]
    rw [he']
    simp only [characterWord, he]
    by_cases hf : ∀ i, f i m ≠ 0
    · simpa only [ite_eq_left hf] using (maskedCharacter_of_common_live f v m hf).symm
    · simp [maskedCharacter, JointTestSpec.maskedCharacter, hf]
  · have he (i : ι) : shiftedRow (jointRow f) n h i = 1 := by
      change extend (f i) k = _
      simp [ShiftSpec.extend, hk]
    change characterWord v (shiftedRow (jointRow f) n) h = extend (maskedCharacter f v) k
    simp [characterWord, he, ShiftSpec.extend, hk]

theorem charactersAlong : charactersAlongStatement := by
  intro s f N μ hm hmod hμ v
  refine ⟨hμ.1, ?_⟩
  have h := supportAlong f N μ hm hmod hμ
  have hm' := measurable_characterOnSupport v
  let ι := ↥(retainedCoordinates f)
  let T := Path (ι → ℂ) × Path (ι → Fin 2)
  have hcont : ∀ᵐ x ∂((μ.map withSupport) : Measure T), ContinuousAt (characterOnSupport v) x := by
    have heq : ∀ᵐ x ∂((μ.map withSupport) : Measure T), x = withSupport x.1 := by
      rw [ProbabilityMeasure.toMeasure_map]
      have hgraph : MeasurableSet {x : T | x = withSupport x.1} :=
        measurableSet_eq_fun measurable_id (measurable_withSupport.comp measurable_fst)
      exact (ae_map_iff (μ := (μ : Measure (Path (ι → ℂ))))
        measurable_withSupport.aemeasurable hgraph).mpr (ae_of_all _ fun _ => rfl)
    exact heq.mono fun x hx => hx.symm ▸ continuousAt_characterOnSupport v x.1
  have ht := tendsto_map_of_ae_continuousAt h hm' hcont
  rw [probability_map_comp _ measurable_withSupport hm', characterOnSupport_comp] at ht
  change Tendsto (fun j => empiricalLaw (extend (maskedCharacter (retainedTuple f) v)) (N j))
    atTop (𝓝 (μ.map (characterWord v)))
  simpa only [character_empirical] using ht

theorem fullCharacters : fullCharactersStatement := by
  intro s f hm hmod hfull v
  obtain ⟨μ, hμ⟩ := hfull
  let R : Path (Fin s → ℂ) → Path (↥(retainedCoordinates f) → ℂ) := fun x h i => x h i
  have hR : Continuous R := continuous_pi fun h =>
    continuous_pi fun i => (continuous_apply i.val).comp (continuous_apply h)
  have hret := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hR
  have he (N : Positive) :
      (empiricalLaw (jointRow f) N).map R = empiricalLaw (jointRow (retainedTuple f)) N :=
    map_empirical _ _ _ hR.measurable (fun _ => rfl) _
  simp only [he] at hret
  have hseq : map Nat.succPNat atTop = atTop := OrderIso.pnatIsoNat.symm.map_atTop
  have hN : Tendsto (fun j => (Nat.succPNat j : ℕ)) atTop atTop :=
    tendsto_PNat_val_atTop_atTop.comp hseq.le
  have hlim : IsShiftLimitAlong (fun _ => jointRow (retainedTuple f)) Nat.succPNat (μ.map R) :=
    ⟨hN, hret.comp hseq.le⟩
  refine ⟨(μ.map R).map (characterWord v), ?_⟩
  change Tendsto (empiricalLaw (extend (maskedCharacter (retainedTuple f) v))) atTop _
  rw [← hseq, tendsto_map'_iff]
  exact (charactersAlong f Nat.succPNat (μ.map R) hm hmod hlim v).2

end
end ComplexShiftLimits.SupportCharacters
