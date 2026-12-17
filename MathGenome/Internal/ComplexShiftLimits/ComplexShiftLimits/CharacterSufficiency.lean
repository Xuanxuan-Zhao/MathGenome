import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CharacterSufficiency
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FullLattice
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralRadius
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.IidErgodicProduct
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Module
open scoped Topology

namespace ComplexShiftLimits

noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ShiftSpec (Positive Phase Path ProcessLaw MarkedLaw IsMarkedShiftLimitAlong
  IsOrdinaryShiftLimitAlong IsFullShiftLimit jointRow markedEmpiricalLaw)
open NoiseSpec (Torus)
open LatticeSpec (ExponentVector characterLattice)
open LatticeKernelSpec LatticeLiftSpec
open JointTestSpec ExactVectorSpec ResidueSpec ResidueSamplingSpec CharacterSufficiencySpec
open ResidueSampling
open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open ShiftLimits.ProcessSpec (iid Stationary firstProcessMarginal secondProcessMarginal)
open BackgroundJoiningSpec (markedShift)
open private marked_subsequence stationarity_from_marked entropy_markedBackground
  markedBackground measurable_markedBackground from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointNecessity
open private map_comp fstPath sndPath measurable_fstPath measurable_sndPath continuous_translate
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
open private measurable_tagWord from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift
open private shifted_phaseTuple from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FullLattice
open private measurableExactResidueWord from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactVectors

abbrev characterLiftLaw := @CharacterSufficiencySpec.characterLiftLaw

private theorem translate_translate (h k : ℤ) (z : ProfiniteInt) :
    translate h (translate k z) = translate (h + k) z := by
  simp only [ResidueSpec.translate, ResidueSpec.diagonal, Int.cast_add]
  abel

private theorem phaseMarginalLimit {s : ℕ} (g : Fin s → Phase) (N : ℕ → Positive)
    (μ : MarkedLaw (Torus s))
    (hμ : IsMarkedShiftLimitAlong (fun _ => jointRow (fun i n => g i n.val)) N μ) :
    IsOrdinaryShiftLimitAlong (fun n i => g i n.val) N (μ.map fun x => x.2.2) := by
  refine ⟨hμ.1, ?_⟩
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2
    (continuous_snd.snd : Continuous (fun p : ProfiniteInt × ℝ × Path (Torus s) => p.2.2))
  have he (j : ℕ) :
      (ShiftSpec.markedEmpiricalLaw (ShiftSpec.jointRow (fun i n => g i n.val)) (N j)).map
        (fun p => p.2.2) = ShiftSpec.empiricalLaw (ShiftSpec.extend (fun n i => g i n.val)) (N j) := by
    rw [ComplexShiftLimits.markedMarginal, ComplexShiftLimits.jointExtension]
  change Tendsto (fun j => (ShiftSpec.markedEmpiricalLaw
    (ShiftSpec.jointRow (fun i n => g i n.val)) (N j)).map (fun p => p.2.2)) atTop _ at ht
  simpa only [ShiftLimits.ProcessSpec.WeakConverges, he] using ht

private theorem phaseMarkMarginal {s : ℕ} (g : Fin s → Phase) (N : ℕ → Positive)
    (μ : MarkedLaw (Torus s))
    (hμ : IsMarkedShiftLimitAlong (fun _ => jointRow (fun i n => g i n.val)) N μ) :
    (μ.map fun p => (p.1, p.2.1)) = residuePositionLaw := by
  apply tendsto_nhds_unique _ (residuePosition N hμ.1)
  have hcont : Continuous (fun p : ProfiniteInt × ℝ × Path (Torus s) => (p.1, p.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hcont
  change Tendsto (fun j => ((ShiftSpec.uniformPrefix (N j)).map (fun n : ℕ =>
    ((n : ProfiniteInt), (n : ℝ) / (N j : ℕ),
      ShiftLimits.ProcessSpec.shiftedRow (ShiftSpec.jointRow (fun i p => g i p.val)) n))).map
      (fun p => (p.1, p.2.1))) atTop _ at ht
  simpa only [probability_map_comp _ (measurable_of_countable _) hcont.measurable,
    residuePositionEmpirical, Function.comp_def] using ht

private theorem projectedWordOverResidue {s m : ℕ} (g : Fin s → Phase)
    {L : Submodule ℤ (ExponentVector s)} (B : Basis (Fin m) ℤ L)
    (N : ℕ → Positive) (μ : MarkedLaw (Torus s))
    (hμ : IsMarkedShiftLimitAlong (fun _ => jointRow (fun i n => g i n.val)) N μ)
    (χ : Fin m → ModelCharacter) (w : Fin m → Phase) (η : Fin m → Circle)
    (hχ : ∀ i, phaseCharacter g (B i : ExponentVector s) = characterStar (χ i) * w i)
    (hw : ∀ i, AdmissiblePhase (w i))
    (hη : ∀ i, Tendsto (fun N : Positive => centreRotation (w i) N.val) atTop (𝓝 (η i))) :
    ∀ᵐ p ∂(μ : Measure (ProfiniteInt × ℝ × Path (Torus s))), projectWord B p.2.2 =
      (fun h i => exactResidueWord (χ i) (w i) (η i) p.1 h) := by
  let F (p : ProfiniteInt × ℝ × Path (Torus s)) := (p.2.2, p.1)
  have hF : Continuous F := continuous_snd.snd.prodMk continuous_fst
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hF
  let row := ShiftSpec.jointRow (fun i n => g i n.val)
  change Tendsto (fun j => ((ShiftSpec.uniformPrefix (N j)).map (fun n : ℕ =>
    ((n : ProfiniteInt), (n : ℝ) / (N j : ℕ), ShiftLimits.ProcessSpec.shiftedRow row n))).map F)
    atTop _ at ht
  have hr : row = ShiftSpec.extend (fun n i => g i n.val) := ComplexShiftLimits.jointExtension _
  simp_rw [probability_map_comp _ (measurable_of_countable _) hF.measurable, hr,
    shifted_phaseTuple g] at ht
  have he (i : Fin m) := exactWordInJointLimit g (B i : ExponentVector s)
    N (μ.map F) (χ i) (w i) (η i) (hχ i) (hw i) (hη i) hμ.1 ht
  have hae (i : Fin m) : ∀ᵐ p ∂(μ : Measure (ProfiniteInt × ℝ × Path (Torus s))),
      ExactVectorSpec.wordCharacter (B i : ExponentVector s) p.2.2 =
        exactResidueWord (χ i) (w i) (η i) p.1 := by
    have hh := he i
    rw [ProbabilityMeasure.toMeasure_map] at hh
    exact ae_of_ae_map hF.measurable.aemeasurable hh
  filter_upwards [ae_all_iff.mpr hae] with p hp
  funext h i
  exact congrFun (hp i) h
private theorem tagsIndependentOfMarks {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (B : Basis (Fin m) ℤ L) (μ : MarkedLaw (Torus s))
    (hμ : μ.map markedShift = μ)
    (hL : characterLattice (μ.map fun p => p.2.2) ≤ L) :
    (μ : Measure (ProfiniteInt × ℝ × Path (Torus s))).map (fun p => ((p.1, p.2.1),
      tagWord B (torusSection B) (canonicalTorusSection B) p.2.2)) =
      ((μ : Measure (ProfiniteInt × ℝ × Path (Torus s))).map (fun p => (p.1, p.2.1))).prod
        (iid (torusKernelHaar B) : Measure (Path (torusKernel B))) := by
  let C := tagWord B (torusSection B) (canonicalTorusSection B)
  let T (p : ProfiniteInt × ℝ × Path (Torus s)) := C p.2.2
  let A := markedBackground (fun _ : Path (Torus s) => (1 : Path (Torus 0)))
  let J (p : ProfiniteInt × ℝ × Path (Torus s)) := fun h => (T p h, A p h)
  have hT : Measurable T :=
    (measurable_tagWord B (canonicalTorusSection B)).comp measurable_snd.snd
  have hA : Measurable A := measurable_markedBackground measurable_const
  have hJ : Measurable J := measurable_pi_iff.mpr fun h =>
    ((measurable_pi_apply h).comp hT).prodMk ((measurable_pi_apply h).comp hA)
  have heA (p : ProfiniteInt × ℝ × Path (Torus s)) :
      A (markedShift p) = ShiftSpec.shift (A p) := by
    funext h
    exact Prod.ext rfl (Prod.ext (translate_translate h 1 p.1) rfl)
  have hs := stationarity_from_marked μ hμ A hA (ae_of_all _ heA)
  have hz := entropy_markedBackground μ hμ _ measurable_const hs (by
    change EntropySpec.processEntropy
      ((μ.map (fun x => x.2.2)).map (fun _ => (1 : Path (Torus 0)))) = 0
    let ν : ProbabilityMeasure (Torus 0) := diracProba 1
    have he : ((μ.map (fun x => x.2.2)).map (fun _ => (1 : Path (Torus 0)))) =
        ν.map (fun z => fun _ : ℤ => z) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, Measure.map_const,
        measure_univ, one_smul]
      change Measure.dirac _ = (Measure.dirac (1 : Torus 0)).map _
      have hconst : Measurable (fun z : Torus 0 => fun _ : ℤ => z) :=
        measurable_pi_iff.mpr fun _ => measurable_id
      exact (Measure.map_dirac' hconst (1 : Torus 0)).symm
    rw [he]
    exact constantPathEntropyZero ν)
  let Q := μ.map J
  have hQs : Stationary Q := stationarity_from_marked μ hμ J hJ
    (ae_of_all _ fun p => funext fun h => Prod.ext rfl (congrFun (heA p) h))
  have hQA : secondProcessMarginal Q = μ.map A := map_comp _ hJ measurable_sndPath
  have hQT : firstProcessMarginal Q = iid (torusKernelHaar B) := by
    rw [show firstProcessMarginal Q = μ.map T from map_comp _ hJ measurable_fstPath]
    let X : ProcessLaw (Torus s) := μ.map fun p => p.2.2
    have ht : ((X : Measure _).map (fun x => (projectWord B x, C x))) =
        (projectedLaw B X : Measure _).prod (iid (torusKernelHaar B) : Measure _) := by
      conv_lhs => rw [torusLawReconstruction B X hL]
      exact torusLiftTagLaw B (canonicalTorusSection B) (projectedLaw B X)
    have hu := congrArg (Measure.map Prod.snd) ht
    have hc := measurable_tagWord B (canonicalTorusSection B)
    rw [Measure.map_map measurable_snd ((LatticeLiftSpec.measurable_projectWord B).prodMk hc),
      ← Measure.snd, Measure.snd_prod] at hu
    rw [show μ.map T = X.map C from (map_comp _ measurable_snd.snd hc).symm]
    apply ProbabilityMeasure.toMeasure_injective
    exact hu
  have hprod := iidZeroEntropyJoining Q (torusKernelHaar B) (μ.map A) ⟨hQs, hQT, hQA⟩ hz
  have hsplit : (μ : Measure _).map (fun p => (T p, A p)) =
      (iid (torusKernelHaar B) : Measure _).prod (μ.map A : Measure _) := by
    change (μ : Measure _).map ((fun x => (fstPath x, sndPath x)) ∘ J) = _
    rw [← Measure.map_map (measurable_fstPath.prodMk measurable_sndPath) hJ]
    exact hprod
  let G (a : Path (Torus 0 × (ProfiniteInt × ℝ))) := (a 0).2
  have hG : Measurable G := measurable_snd.comp (measurable_pi_apply 0)
  have hGA : G ∘ A = fun p => (p.1, p.2.1) := by
    funext p
    simp [G, A, markedBackground, ResidueSpec.translate, ResidueSpec.diagonal]
  have hh := congrArg (Measure.map (Prod.map G id ∘ Prod.swap)) hsplit
  rw [Measure.map_map ((hG.prodMap measurable_id).comp measurable_swap) (hT.prodMk hA),
    ← Measure.map_map (hG.prodMap measurable_id) measurable_swap, Measure.prod_swap,
    ← Measure.map_prod_map _ _ hG measurable_id, Measure.map_id,
    ProbabilityMeasure.toMeasure_map, Measure.map_map hG hA, hGA] at hh
  have he : (Prod.map G id ∘ Prod.swap) ∘ (fun p => (T p, A p)) =
      fun p => ((p.1, p.2.1), T p) := by
    funext p
    exact Prod.ext (congrFun hGA p) rfl
  rw [he] at hh
  exact hh

private theorem markedLimit_eq_characterLift {s m : ℕ} (g : Fin s → Phase)
    {L : Submodule ℤ (ExponentVector s)} (B : Basis (Fin m) ℤ L)
    (hLex : ∀ v, v ∈ L ↔ HasExactCharacterCentre (phaseCharacter g v))
    (halt : ∀ v, HasExactCharacterCentre (phaseCharacter g v) ∨
      StronglyAperiodicPhase (phaseCharacter g v))
    (χ : Fin m → ModelCharacter) (w : Fin m → Phase) (η : Fin m → Circle)
    (hχ : ∀ i, phaseCharacter g (B i : ExponentVector s) = characterStar (χ i) * w i)
    (hw : ∀ i, AdmissiblePhase (w i))
    (hη : ∀ i, Tendsto (fun N : Positive => centreRotation (w i) N.val) atTop (𝓝 (η i)))
    (N : ℕ → Positive) (μ : MarkedLaw (Torus s))
    (hμ : IsMarkedShiftLimitAlong (fun _ => jointRow (fun i n => g i n.val)) N μ) :
    μ = characterLiftLaw B (fun z h i => exactResidueWord (χ i) (w i) (η i) z h) := by
  let : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  have hL : characterLattice (μ.map fun p => p.2.2) ≤ L := fun v hv =>
    (hLex v).mpr ((fullCharacterLattice g halt N _ (phaseMarginalLimit g N μ hμ) v).mp hv)
  have hs := BackgroundJoining.markedStationary _ _ μ hμ
  have ht := tagsIndependentOfMarks B μ hs hL
  have hm := congrArg ProbabilityMeasure.toMeasure (phaseMarkMarginal g N μ hμ)
  rw [ProbabilityMeasure.toMeasure_map] at hm
  rw [hm] at ht
  let W (z : ProfiniteInt) : Path (Torus m) := fun h i =>
    exactResidueWord (χ i) (w i) (η i) z h
  have hW : Measurable W := measurable_pi_iff.mpr fun h =>
    measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply h).comp (measurableExactResidueWord (χ i) (w i) (η i))
  let lift (p : (ProfiniteInt × ℝ) × Path (torusKernel B)) :
      ProfiniteInt × ℝ × Path (Torus s) :=
    (p.1.1, p.1.2, fun h => torusSection B (W p.1.1 h) * (p.2 h : Torus s))
  have hlift : Measurable lift := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
    (measurable_pi_iff.mpr fun h =>
      ((measurable_torusSection B).comp
        ((measurable_pi_apply h).comp (hW.comp measurable_fst.fst))).mul
        (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd))))
  let F (p : ProfiniteInt × ℝ × Path (Torus s)) :=
    ((p.1, p.2.1), tagWord B (torusSection B) (canonicalTorusSection B) p.2.2)
  have hF : Measurable F := (measurable_fst.prodMk measurable_snd.fst).prodMk
    ((measurable_tagWord B (canonicalTorusSection B)).comp measurable_snd.snd)
  apply ProbabilityMeasure.toMeasure_injective
  change (μ : Measure _) = Measure.map lift ((ResidueSamplingSpec.residuePositionLaw.toMeasure).prod _)
  rw [← ht, Measure.map_map hlift hF]
  have he : id =ᵐ[(μ : Measure (ProfiniteInt × ℝ × Path (Torus s)))] lift ∘ F := by
    filter_upwards [projectedWordOverResidue g B N μ hμ χ w η hχ hw hη] with p hp
    refine Prod.ext rfl (Prod.ext rfl (funext fun h => ?_))
    change p.2.2 h = torusSection B (W p.1 h) *
      ((torusSection B (projectWord B p.2.2 h))⁻¹ * p.2.2 h)
    rw [hp]
    exact (mul_inv_cancel_left _ _).symm
  exact Measure.map_id.symm.trans (Measure.map_congr he)

theorem characterPhaseSufficiency : characterPhaseSufficiencyStatement := by
  intro s m g L B hLex halt χ w η hχ hw hη
  let row := jointRow (fun i n => g i n.val)
  let limit := characterLiftLaw B (fun z h i => exactResidueWord (χ i) (w i) (η i) z h)
  change Tendsto (markedEmpiricalLaw row) atTop (𝓝 limit)
  apply Filter.tendsto_of_subseq_tendsto
  intro N hN
  have hN' : Tendsto (fun j => (N j : ℕ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact ((tendsto_atTop.mp hN ⟨max 1 b, by omega⟩).mono
      (fun _ hn => (le_max_right 1 b).trans hn))
  obtain ⟨μ, τ, _, hμ⟩ := marked_subsequence row N hN'
  rw [markedLimit_eq_characterLift g B hLex halt χ w η hχ hw hη _ μ hμ] at hμ
  exact ⟨τ, hμ.2⟩


open ShiftSpec (extend uniformPrefix empiricalLaw IsMultiplicative)
open PowerCorrectionSpec (canonicalLogWeight canonicalPhase canonicalCorrection
  correctionCentre correctionMultiplier)
open private weak_of_truncations from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal

private def positiveCutoff (n : ℕ) : Positive := ⟨n + 1, Nat.succ_pos n⟩

private theorem positiveCutoff_tendsto : Tendsto positiveCutoff atTop atTop :=
  tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b.val, fun n hn =>
    show b.val ≤ n + 1 from hn.trans (Nat.le_succ _)⟩

private theorem cutoff_values_tendsto (N : ℕ → Positive) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (N n).val) atTop atTop :=
  tendsto_atTop.mpr fun b => ((tendsto_atTop.mp hN ⟨b + 1, Nat.succ_pos b⟩).mono
    fun _ hn => (Nat.le_succ b).trans hn)

private theorem magnitudeData (f : Positive → ℂ) (hf : IsMultiplicative f)
    (hmod : ∃ μ, IsFullShiftLimit (extend fun n => ‖f n‖) μ)
    (hnz : ¬ ModulusWordTendsToZero f) :
    f 1 = 1 ∧ GeneralModulusSpec.admissibleModulus f ∧
      ∃ ℓ, Tendsto (correctionCentre (canonicalLogWeight f)) atTop (𝓝 ℓ) := by
  classical
  obtain ⟨μ, hμ⟩ := hmod
  let F : Positive → ℂ := fun n => (‖f n‖ : ℂ)
  let C (x : Path ℝ) : Path ℂ := fun h => (x h : ℂ)
  have hC : Continuous C := continuous_pi fun h => Complex.continuous_ofReal.comp (continuous_apply h)
  have he (N : Positive) : (empiricalLaw (extend fun n => ‖f n‖) N).map C =
      empiricalLaw (extend F) N := by
    change ((uniformPrefix N).map (ShiftLimits.ProcessSpec.shiftedRow (ShiftSpec.extend fun n => ‖f n‖))).map C =
      (uniformPrefix N).map (ShiftLimits.ProcessSpec.shiftedRow (ShiftSpec.extend F))
    rw [probability_map_comp _ (measurable_of_countable _) hC.measurable]
    congr 1
    funext n h
    by_cases hh : 0 < (n : ℤ) + h <;>
      simp [ShiftLimits.ProcessSpec.shiftedRow, C, F, ShiftSpec.extend, hh]
  have hlim : IsFullShiftLimit (extend F) (μ.map C) := by
    simpa only [ShiftSpec.IsFullShiftLimit, he] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hC
  have hnonzero : μ.map C ≠ BadPrimesSpec.zeroLaw := by
    intro hz
    let R (x : Path ℂ) : Path ℝ := fun h => (x h).re
    have hR : Measurable R := measurable_pi_iff.mpr fun h =>
      Complex.continuous_re.measurable.comp (measurable_pi_apply h)
    have h := congrArg (fun ν : ProcessLaw ℂ => ν.map R) hz
    rw [probability_map_comp _ hC.measurable hR] at h
    have hRC : R ∘ C = id := by funext x h; simp [R, C]
    have hm : μ.map id = μ := ProbabilityMeasure.toMeasure_injective (by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_id])
    rw [hRC, hm] at h
    apply hnz
    have hzero : BadPrimesSpec.zeroLaw.map R =
        ⟨Measure.dirac (0 : Path ℝ), Measure.dirac.isProbabilityMeasure⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change (Measure.dirac (0 : Path ℂ)).map R = Measure.dirac (0 : Path ℝ)
      rw [Measure.map_dirac' hR]
      rfl
    rw [hzero] at h
    change IsFullShiftLimit _ _
    rwa [← h]
  have hmulF : IsMultiplicative F := by
    intro m n hmn
    simp [F, hf m n hmn]
  have hlim' : IsOrdinaryShiftLimitAlong F positiveCutoff (μ.map C) :=
    ⟨cutoff_values_tendsto _ positiveCutoff_tendsto, hlim.comp positiveCutoff_tendsto⟩
  obtain ⟨hone, ha⟩ := GeneralRadius.admissibility F positiveCutoff _ hmulF hlim' hnonzero
  have hnorm (n : Positive) : ‖F n‖ = ‖f n‖ := by
    simp [F, Complex.norm_real]
  have hbad : PowerCorrectionSpec.badPrimes F = PowerCorrectionSpec.badPrimes f := by
    ext p
    simp [PowerCorrectionSpec.badPrimes, F]
  have ha' : GeneralModulusSpec.admissibleModulus f := by
    change RadialSpec.AdmissibleRadial (PowerCorrectionSpec.badPrimes F)
      (fun p => Real.log ‖F ⟨p.val.val, p.val.property.pos⟩‖) at ha
    change RadialSpec.AdmissibleRadial (PowerCorrectionSpec.badPrimes f)
      (fun p => Real.log ‖f ⟨p.val.val, p.val.property.pos⟩‖)
    rw [hbad] at ha
    have heq : (fun p : {p : Nat.Primes // p ∉ PowerCorrectionSpec.badPrimes f} =>
      Real.log ‖F ⟨p.val.val, p.val.property.pos⟩‖) =
        (fun p => Real.log ‖f ⟨p.val.val, p.val.property.pos⟩‖) := by
      funext p
      exact congrArg Real.log (hnorm _)
    rwa [heq] at ha
  have ha'' : canonicalLogWeight F = canonicalLogWeight f := by
    funext p
    let q : Positive := ⟨p.val, p.property.pos⟩
    change (if p ∈ PowerCorrectionSpec.badPrimes F then 0 else Real.log ‖F q‖) =
      (if p ∈ PowerCorrectionSpec.badPrimes f then 0 else Real.log ‖f q‖)
    rw [hbad, hnorm q]
  have hf1 : f 1 = 1 := by
    have hne : f 1 ≠ 0 := by
      intro hz
      simp [F, hz] at hone
    have hh := hf 1 1 (by simp)
    rw [mul_one] at hh
    exact mul_left_cancel₀ hne (hh.symm.trans (mul_one _).symm)
  obtain ⟨ℓ, hℓ, _⟩ := GeneralRadius.finiteDrift F positiveCutoff _ hmulF hlim' hnonzero
  change Tendsto (fun j => correctionCentre (canonicalLogWeight F) (positiveCutoff j)) atTop (𝓝 ℓ) at hℓ
  rw [ha''] at hℓ
  have hnat : Tendsto (fun p : Positive => p.val - 1) atTop atTop :=
    tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨⟨b+1, Nat.succ_pos b⟩, fun n hn =>
      show b ≤ n.val - 1 from by have : b + 1 ≤ n.val := hn; omega⟩
  refine ⟨hf1, ha', ℓ, ?_⟩
  have heq (p : Positive) : positiveCutoff (p.val - 1) = p := by
    apply Subtype.ext
    have := p.pos
    change p.val - 1 + 1 = p.val
    omega
  simpa only [Function.comp_def, heq] using hℓ.comp hnat

private theorem finiteExactPhaseData {s : ℕ} (g : Fin s → Phase) :
    ∃ (L : Submodule ℤ (ExponentVector s)) (m : ℕ) (B : Basis (Fin m) ℤ L)
      (χ : Fin m → ModelCharacter) (w : Fin m → Phase) (η : Fin m → Circle),
      (∀ v, v ∈ L ↔ HasExactCharacterCentre (phaseCharacter g v)) ∧
      (∀ i, phaseCharacter g (B i : ExponentVector s) = characterStar (χ i) * w i) ∧
      (∀ i, AdmissiblePhase (w i)) ∧
      (∀ i, Tendsto (fun N : Positive => centreRotation (w i) N.val) atTop (𝓝 (η i))) := by
  classical
  obtain ⟨A, hA⟩ := exactVectorsSubgroup g
  let L : Submodule ℤ (ExponentVector s) := A.toIntSubmodule
  obtain ⟨m, ⟨B⟩⟩ := finiteLatticeBasis L
  have h (i : Fin m) := (hA (B i : ExponentVector s)).mp (B i).property
  choose χ w η he hw hη using h
  exact ⟨L, m, B, χ, w, η, hA, he, hw, hη⟩

open Classical in
private theorem paddedPhaseTests {s : ℕ} (f : Fin s → Positive → ℂ)
    (ht : JointPrimeCharacterTests f) :
    let g : Fin s → Phase := fun j =>
      if ModulusWordTendsToZero (f j) then 1 else canonicalPhase (f j)
    ∀ v, HasExactCharacterCentre (phaseCharacter g v) ∨
      StronglyAperiodicPhase (phaseCharacter g v) := by
  classical
  intro g v
  let I := retainedCoordinates f
  have h := ht (fun j : I => v j.val)
  have he : phaseCharacter g v =
      phaseCharacter (fun j : I => canonicalPhase (retainedTuple f j)) (fun j => v j.val) := by
    change (∏ j, g j ^ v j) = ∏ j : I, canonicalPhase (f j.val) ^ v j.val
    rw [Finset.prod_coe_sort I (fun j : Fin s => canonicalPhase (f j) ^ v j)]
    change _ = ∏ j ∈ Finset.univ.filter (fun j => ¬ ModulusWordTendsToZero (f j)),
      canonicalPhase (f j) ^ v j
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : ModulusWordTendsToZero (f i) <;> simp [g, hi]
  rwa [he]


private theorem translateResWord {m : ℕ} (χ : Fin m → ModelCharacter)
    (w : Fin m → Phase) (η : Fin m → Circle) (z : ProfiniteInt) (h : ℤ) :
    (fun i => exactResidueWord (χ i) (w i) (η i) (translate 1 z) h) =
      (fun i => exactResidueWord (χ i) (w i) (η i) z (h + 1)) := by
  funext i
  simp only [ExactVectorSpec.exactResidueWord, ResidueSpec.localFactorPath, translate_translate]

private theorem exactPhaseFactorErgodic {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    (B : Basis (Fin m) ℤ L) (χ : Fin m → ModelCharacter) (w : Fin m → Phase)
    (η : Fin m → Circle) (M : Fin s → ProfiniteInt → ℂ) (hM : ∀ i, Measurable (M i)) :
    Ergodic ShiftSpec.shift
      (((characterLiftLaw B (fun z h i => exactResidueWord (χ i) (w i) (η i) z h)).map
        (fun p => fun h i => M i (translate h p.1) * (p.2.2 h i : ℂ))) : Measure (Path (Fin s → ℂ))) := by
  let U := torusKernel B
  let W (z : ProfiniteInt) (h : ℤ) : Torus m := fun i => exactResidueWord (χ i) (w i) (η i) z h
  have hW (h : ℤ) : Measurable (fun z => W z h) := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply h).comp (measurableExactResidueWord (χ i) (w i) (η i))
  let lift (p : (ProfiniteInt × ℝ) × Path U) : ProfiniteInt × ℝ × Path (Torus s) :=
    (p.1.1, p.1.2, fun h => torusSection B (W p.1.1 h) * (p.2 h : Torus s))
  let observe (p : ProfiniteInt × ℝ × Path (Torus s)) : Path (Fin s → ℂ) :=
    fun h i => M i (translate h p.1) * (p.2.2 h i : ℂ)
  let drop (p : (ProfiniteInt × ℝ) × Path U) := (p.1.1, p.2)
  let F (p : ProfiniteInt × Path U) : Path (Fin s → ℂ) :=
    fun h i => M i (translate h p.1) *
      ((torusSection B (W p.1 h) * (p.2 h : Torus s)) i : ℂ)
  have hLift : Measurable lift := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk
    (measurable_pi_iff.mpr fun h =>
      ((measurable_torusSection B).comp ((hW h).comp measurable_fst.fst)).mul
        (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd))))
  have hObserve : Measurable observe := measurable_pi_iff.mpr fun h =>
    measurable_pi_iff.mpr fun i =>
      ((hM i).comp ((continuous_translate h).measurable.comp measurable_fst)).mul
        (measurable_subtype_coe.comp ((measurable_pi_apply i).comp
          ((measurable_pi_apply h).comp measurable_snd.snd)))
  have hF : Measurable F := measurable_pi_iff.mpr fun h =>
    measurable_pi_iff.mpr fun i =>
      ((hM i).comp ((continuous_translate h).measurable.comp measurable_fst)).mul
        (measurable_subtype_coe.comp ((measurable_pi_apply i).comp
          (((measurable_torusSection B).comp ((hW h).comp measurable_fst)).mul
            (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd)))))
  have hdrop : Measurable drop := measurable_fst.fst.prodMk measurable_snd
  have hbase : (ResidueSamplingSpec.residuePositionLaw.toMeasure).map Prod.fst = residueHaar := by
    have : IsProbabilityMeasure positionMeasure := ⟨by simp [positionMeasure]⟩
    change (residueHaar.prod positionMeasure).map Prod.fst = residueHaar
    exact Measure.fst_prod
  let ν : Measure U := torusKernelHaar B
  have hpush : (IidErgodicProduct.Specs.law residueHaar ν).map F =
      (((characterLiftLaw B W).map observe) : Measure _) := by
    let input : ProbabilityMeasure ((ProfiniteInt × ℝ) × Path U) :=
      residuePositionLaw.prod (iid (torusKernelHaar B))
    change _ = ((input.map lift).map observe).toMeasure
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hObserve hLift, show observe ∘ lift = F ∘ drop from rfl,
      ← Measure.map_map hF hdrop]
    congr 1
    change _ = Measure.map (Prod.map Prod.fst id) ((ResidueSamplingSpec.residuePositionLaw.toMeasure).prod _)
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, hbase, Measure.map_id]
    rfl
  apply IidErgodicProduct.ergodicFactor (ν := ν) ResidueHaar.translationOneErgodic
    ⟨hF, hpush⟩ ShiftLimits.measurable_shift
  exact ae_of_all _ fun p => funext fun h => funext fun i => by
    change M i (translate h (translate 1 p.1)) *
      ((torusSection B (W (translate 1 p.1) h) * (p.2 (h + 1) : Torus s)) i : ℂ) = _
    exact congrArg₂ (· * ·)
      (congrArg (M i) (translate_translate h 1 p.1))
      (congrArg (fun y => ((torusSection B y * (p.2 (h + 1) : Torus s)) i : ℂ))
        (translateResWord χ w η p.1 h))

open scoped BigOperators
open ShiftLimits.ProcessSpec (shiftedRow)
open PowerCorrectionSpec (PrimePowerTable allPrimeLogWeights)
open private adjoin_correction correctionValue correctionPath_measurable arithmeticRadius
  arithmeticRadius_mul arithmeticRadius_data primeRadius admissible_unmasked unmasked_eq
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralModulus

private theorem phase_factorization (g : Phase) (n : Positive) :
    (g n.val : ℂ) = n.val.factorization.prod (fun p k => (g p : ℂ) ^ k) := by
  have he : ShiftLimits.Phase.ofPrimeValues (fun p => g p) = g :=
    ShiftLimits.Phase.ext_on_primes (ShiftLimits.Phase.ofPrimeValues_apply_prime _)
  calc
    _ = (ShiftLimits.Phase.ofPrimeValues (fun p => g p) n.val : ℂ) := by rw [he]
    _ = _ := by
      change Circle.coeHom (n.val.factorization.prod (fun p k => g p ^ k)) = _
      simp [Finsupp.prod, map_prod]

private theorem factorCorrection (f : Positive → ℂ) (hf : f 1 = 1) (hm : IsMultiplicative f)
    (n : Positive) :
    f n = PowerCorrectionSpec.extendPrimePowers (canonicalCorrection f) n *
      (arithmeticRadius (canonicalLogWeight f) n : ℂ) * (canonicalPhase f n.val : ℂ) := by
  conv_lhs => rw [primePowerReconstruction f hf hm]
  rw [phase_factorization]
  simp only [PowerCorrectionSpec.extendPrimePowers, arithmeticRadius, Finsupp.prod,
    Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  simp only [dite_eq_left hprime, primeRadius, PowerCorrectionSpec.radialPhasePower]
  ring

private theorem adjoinDeterministic {A D : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace D] [PolishSpace D]
    [MeasurableSpace D] [BorelSpace D] (ν : ℕ → ProbabilityMeasure ℕ)
    (x : ℕ → ℕ → A) (μ : ProbabilityMeasure A) (d : ℕ → D) (d₀ : D)
    (hx : Tendsto (fun j => (ν j).map (x j)) atTop (𝓝 μ))
    (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun j => (ν j).map (fun n => (x j n, d j))) atTop
      (𝓝 (μ.map fun y => (y, d₀))) := by
  have he (α : ProbabilityMeasure A) (c : D) :
      α.prod (diracProba c) = α.map (fun y => (y, c)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map]
    exact Measure.prod_dirac c
  have h := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hx.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hd))
  simpa only [Function.comp_def, he, probability_map_comp _ (measurable_of_countable _)
    measurable_prodMk_right] using h


private theorem adjoinUnmaskedCorrection {A : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (f : Positive → ℂ) (hf : f 1 = 1) (ha : GeneralModulusSpec.admissibleModulus f)
    (hN : Tendsto (fun j => (N j).val) atTop atTop)
    (hx : Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 μ)) :
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      ((x j n, (n : ProfiniteInt)), fun h : ℤ =>
        CorrectionLimitSpec.shiftedCorrection (canonicalCorrection f) h n *
          ((RadialLimitSpec.normalizedObservation (arithmeticRadius (canonicalLogWeight f))
            ∅ (allPrimeLogWeights (canonicalLogWeight f)) (N j) ((n : ℤ) + h)).2 : ℂ))))
      atTop (𝓝 (μ.map fun p => (p, fun h : ℤ =>
        PowerCorrectionSpec.residueCorrection (canonicalCorrection f) (translate h p.2) *
          (RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights (canonicalLogWeight f))
            (translate h p.2) : ℂ)))) := by
  let a := canonicalLogWeight f
  let J := canonicalCorrection f
  let C := Path (ℂ × ℝ)
  let c (n : ℕ) : C := fun h => correctionValue (CorrectionLimitSpec.shiftedCorrection J h n)
  let c₀ (z : ProfiniteInt) : C := fun h => correctionValue (PowerCorrectionSpec.residueCorrection J (translate h z))
  let S (y : (A × ProfiniteInt) × C) : (A × C) × ProfiniteInt := ((y.1.1, y.2), y.1.2)
  let G (y : A × ProfiniteInt) := ((y.1, c₀ y.2), y.2)
  have hS : Continuous S := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have hc₀ : Measurable c₀ := correctionPath_measurable J
  have hattach : Measurable (fun y : A × ProfiniteInt => (y, c₀ y.2)) :=
    measurable_id.prodMk (hc₀.comp measurable_snd)
  have hG : Measurable G := hS.measurable.comp hattach
  have hc := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (adjoin_correction N x μ (PowerCorrectionSpec.badPrimes f) J
      (canonicalCorrectionConditions f hf) ha.1 hN hx) hS
  simp_rw [probability_map_comp _ (measurable_of_countable _) hS.measurable] at hc
  rw [probability_map_comp _ hattach hS.measurable] at hc
  have hca : Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      ((x j n, c n), (n : ProfiniteInt)))) atTop (𝓝 (μ.map G)) := hc
  have hgood (p : {p : Nat.Primes // p ∉ PowerCorrectionSpec.badPrimes f}) :
      a p.val = Real.log ‖f ⟨p.val.val, p.val.property.pos⟩‖ := ite_eq_right p.property
  have ha' : RadialSpec.AdmissibleRadial (PowerCorrectionSpec.badPrimes f) (fun p => a p.val) :=
    ⟨ha.1, by simpa only [hgood] using ha.2⟩
  have hr := RadialLimit.adjoinRadial N (fun j n => (x j n, c n)) (μ.map G)
    (arithmeticRadius a) ∅ (allPrimeLogWeights a) (arithmeticRadius_mul a) (arithmeticRadius_data a)
    (admissible_unmasked (canonicalLogWeightBad f) ha') hN hca
  let F (y : ((A × C) × ProfiniteInt) × Path (ℝ × ℝ)) : (A × ProfiniteInt) × Path ℂ :=
    ((y.1.1.1, y.1.2), fun h => (y.1.1.2 h).1 * ((y.2 h).2 : ℂ))
  have hF : Continuous F := (continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk
    (continuous_pi fun h => ((continuous_apply h).comp continuous_fst.fst.snd).fst.mul
      (Complex.continuous_ofReal.comp (((continuous_apply h).comp continuous_snd).snd)))
  have hL : Measurable (fun p : (A × C) × ProfiniteInt =>
      (p, RadialLimitSpec.radialObservation ∅ (allPrimeLogWeights a) p.2)) :=
    measurable_id.prodMk (measurable_pi_iff.mpr fun h =>
      ((measurableRadialMask ∅).prodMk (measurableRadialRadius ∅ (allPrimeLogWeights a))).comp
        ((continuous_translate h).measurable.comp measurable_snd))
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hr hF
  simp_rw [probability_map_comp _ (measurable_of_countable _) hF.measurable] at hh
  rw [probability_map_comp _ hL hF.measurable,
    probability_map_comp _ hG (hF.measurable.comp hL)] at hh
  have hval (z : ℂ) : (correctionValue z).1 = z := rfl
  simpa only [F, G, c, c₀, Function.comp_def, RadialLimitSpec.radialObservation,
    unmasked_eq, hval, a, J, Prod.eta] using hh

private theorem attachZeroWord {A : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] (N : ℕ → Positive) (x : ℕ → ℕ → A)
    (μ : ProbabilityMeasure A) (f : Positive → ℂ) (hzero : ModulusWordTendsToZero f)
    (hN : Tendsto N atTop atTop)
    (hx : Tendsto (fun j => (uniformPrefix (N j)).map (x j)) atTop (𝓝 μ)) :
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      (x j n, shiftedRow (extend f) n))) atTop
      (𝓝 (μ.map fun p => (p, (0 : Path ℂ)))) := by
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  let P (y : A × Path ℂ) := (y.1, H.restrict y.2)
  have hP : Continuous P := continuous_fst.prodMk ((Finset.continuous_restrict H).comp continuous_snd)
  change Tendsto (fun j => ((uniformPrefix (N j)).map (fun n : ℕ =>
    (x j n, shiftedRow (extend f) n))).map P) atTop
      (𝓝 ((μ.map fun p => (p, (0 : Path ℂ))).map P))
  simp_rw [probability_map_comp _ (measurable_of_countable _) hP.measurable]
  have hm : Measurable (fun p : A => (p, (0 : Path ℂ))) :=
    measurable_id.prodMk measurable_const
  rw [probability_map_comp _ hm hP.measurable]
  change Tendsto (fun j => (uniformPrefix (N j)).map
    (fun n : ℕ => (x j n, H.restrict (shiftedRow (extend f) n)))) atTop
      (𝓝 (μ.map fun p => (p, (0 : H → ℂ))))
  refine weak_of_truncations _ μ x (fun _ n => H.restrict (shiftedRow (extend f) n))
    (fun _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) measurable_const
    (fun _ => measurable_const) (fun _ => ?_) ?_ ?_
  · have hc : Continuous (fun p : A => (p, (0 : H → ℂ))) :=
      continuous_id.prodMk continuous_const
    simpa only [probability_map_comp _ (measurable_of_countable _) hc.measurable,
      Function.comp_def] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx hc
  · intro ε hε
    simp [hε.not_ge]
  · intro ε hε δ hδ
    let D (y : Path ℝ) : H → ℝ := H.restrict y
    let E : Set (Path ℝ) := {y | ε ≤ ‖D y‖}
    have hE : IsClosed E := isClosed_le continuous_const (Finset.continuous_restrict H).norm
    have hnot : (0 : Path ℝ) ∉ E := by
      change ¬ ε ≤ ‖(0 : H → ℝ)‖
      simpa using hε
    have hnull : (Measure.dirac (0 : Path ℝ)) (frontier E) = 0 := by
      rw [Measure.dirac_apply]
      have hn : (0 : Path ℝ) ∉ frontier E := fun hh =>
        hnot (hE.closure_eq ▸ frontier_subset_closure hh)
      simp [hn]
    have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (hzero.comp hN) hnull
    change Tendsto (fun j => (empiricalLaw (extend fun n => ‖f n‖) (N j) : Measure _) E)
      atTop (𝓝 (Measure.dirac (0 : Path ℝ) E)) at hh
    rw [show Measure.dirac (0 : Path ℝ) E = 0 by simp [Measure.dirac_apply, hnot]] at hh
    have htail := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hh
    have ht := htail.eventually_lt_const (show (0 : ℝ) < δ from hδ)
    refine Eventually.of_forall fun _ => ht.mono fun j hj => ?_
    change ((empiricalLaw (extend fun n => ‖f n‖) (N j) : Measure (Path ℝ)) E).toReal < δ at hj
    change (((uniformPrefix (N j)).map
      (shiftedRow (extend fun n => ‖f n‖)) : Measure (Path ℝ)) E).toReal < δ at hj
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _) hE.measurableSet] at hj
    refine (measureReal_mono ?_).trans_lt hj
    intro n hn
    change ε < dist (H.restrict (shiftedRow (extend f) n)) 0 at hn
    rw [dist_zero_right] at hn
    have he (i : ℤ) : |extend (fun m => ‖f m‖) i| = ‖extend f i‖ := by
      by_cases hi : 0 < i <;> simp [ShiftSpec.extend, hi, abs_of_nonneg (norm_nonneg _)]
    change ε ≤ ‖D (shiftedRow (extend fun n => ‖f n‖) n)‖
    apply le_of_lt
    by_contra! h
    have hc : ‖H.restrict (shiftedRow (extend f) n)‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).mpr (fun i : H => by
      rw [show ‖H.restrict (shiftedRow (extend f) n) i‖ =
        ‖D (shiftedRow (extend fun n => ‖f n‖) n) i‖ from (he ((n : ℤ) + i.val)).symm]
      exact (norm_le_pi_norm (D (shiftedRow (extend fun n => ‖f n‖) n)) i).trans h)
    exact (not_le_of_gt hn) hc


private def integerMultiplier (f : Positive → ℂ) (N : Positive) : Path ℂ :=
  fun h => if hh : 0 < h then
    PowerCorrectionSpec.extendPrimePowers (canonicalCorrection f) ⟨h.toNat, by omega⟩ *
      (arithmeticRadius (canonicalLogWeight f) ⟨h.toNat, by omega⟩ : ℂ)
  else (Real.exp (correctionCentre (canonicalLogWeight f) N) : ℂ)

private theorem adjoinMultiplier {A : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (f : Positive → ℂ) (hf : f 1 = 1) (ha : GeneralModulusSpec.admissibleModulus f)
    (ℓ : ℝ) (hℓ : Tendsto (correctionCentre (canonicalLogWeight f)) atTop (𝓝 ℓ))
    (hN : Tendsto N atTop atTop)
    (hx : Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 μ)) :
    Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
      ((x j n, (n : ProfiniteInt)), shiftedRow (integerMultiplier f (N j)) n))) atTop
      (𝓝 (μ.map fun p => (p, fun h => correctionMultiplier (canonicalLogWeight f)
        (canonicalCorrection f) ℓ (translate h p.2)))) := by
  let a := canonicalLogWeight f
  let J := canonicalCorrection f
  let Y (j n : ℕ) : (A × ProfiniteInt) × Path ℂ := ((x j n, (n : ProfiniteInt)), fun h =>
    CorrectionLimitSpec.shiftedCorrection J h n *
      ((RadialLimitSpec.normalizedObservation (arithmeticRadius a)
        ∅ (allPrimeLogWeights a) (N j) ((n : ℤ) + h)).2 : ℂ))
  let G (p : A × ProfiniteInt) : (A × ProfiniteInt) × Path ℂ := (p, fun h =>
    PowerCorrectionSpec.residueCorrection J (translate h p.2) *
      (RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights a) (translate h p.2) : ℂ))
  have hG : Measurable G := measurable_id.prodMk (measurable_pi_iff.mpr fun h =>
    (((measurableResidueCorrection J).comp (continuous_translate h).measurable).mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurableUnmaskedRadius ∅ (allPrimeLogWeights a)).comp
          (continuous_translate h).measurable))).comp measurable_snd)
  have hh := adjoinDeterministic (fun j => uniformPrefix (N j)) Y (μ.map G)
    (fun j => correctionCentre a (N j)) ℓ
    (adjoinUnmaskedCorrection N x μ f hf ha (cutoff_values_tendsto _ hN) hx) (hℓ.comp hN)
  let F (p : ((A × ProfiniteInt) × Path ℂ) × ℝ) : (A × ProfiniteInt) × Path ℂ :=
    (p.1.1, fun h => p.1.2 h * (Real.exp p.2 : ℂ))
  have hF : Continuous F := continuous_fst.fst.prodMk
    (continuous_pi fun h => ((continuous_apply h).comp continuous_fst.snd).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)))
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh hF
  simp_rw [probability_map_comp _ (measurable_of_countable _) hF.measurable] at ht
  have hm : Measurable (fun p : (A × ProfiniteInt) × Path ℂ => (p, ℓ)) :=
    measurable_id.prodMk measurable_const
  rw [probability_map_comp _ hm hF.measurable,
    probability_map_comp _ hG (hF.measurable.comp hm)] at ht
  have hlim (p : A × ProfiniteInt) : F (G p, ℓ) = (p, fun h =>
      correctionMultiplier a J ℓ (translate h p.2)) := by
    refine Prod.ext rfl (funext fun h => ?_)
    change (_ * _) * _ = (_ * _) * _
    exact mul_right_comm _ _ _
  have hint (j n : ℕ) : F (Y j n, correctionCentre a (N j)) =
      ((x j n, (n : ProfiniteInt)), shiftedRow (integerMultiplier f (N j)) n) := by
    refine Prod.ext rfl (funext fun h => ?_)
    by_cases hpos : 0 < (n : ℤ) + h
    · let k : Positive := ⟨((n : ℤ) + h).toNat, by omega⟩
      simp only [F, Y, shiftedRow, CorrectionLimitSpec.shiftedCorrection,
        RadialLimitSpec.normalizedObservation, integerMultiplier, ShiftSpec.extend, hpos, dite_true]
      change PowerCorrectionSpec.extendPrimePowers J k *
        ((Real.exp (-correctionCentre a (N j)) * arithmeticRadius a k : ℝ) : ℂ) *
          (Real.exp (correctionCentre a (N j)) : ℂ) =
        PowerCorrectionSpec.extendPrimePowers J k * (arithmeticRadius a k : ℂ)
      have he : (Real.exp (-correctionCentre a (N j)) * arithmeticRadius a k) *
          Real.exp (correctionCentre a (N j)) = arithmeticRadius a k := by
        rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [mul_assoc, ← Complex.ofReal_mul, he]
    · simp [F, Y, shiftedRow, CorrectionLimitSpec.shiftedCorrection,
        RadialLimitSpec.normalizedObservation, integerMultiplier, ShiftSpec.extend, hpos, a]
  simpa only [Function.comp_def, hlim, hint] using ht

private theorem adjoinFiniteWords {A E : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Zero E] {s : ℕ}
    (ν : ℕ → ProbabilityMeasure ℕ) (y : Fin s → ℕ → ℕ → Path E)
    (Y : Fin s → ProfiniteInt → Path E) (hY : ∀ i, Measurable (Y i))
    (ha : ∀ (B : Type) [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]
      (x : ℕ → ℕ → B) (μ : ProbabilityMeasure (B × ProfiniteInt)) (i : Fin s),
      Tendsto (fun j => (ν j).map (fun n : ℕ => (x j n, (n : ProfiniteInt)))) atTop (𝓝 μ) →
      Tendsto (fun j => (ν j).map (fun n : ℕ => ((x j n, (n : ProfiniteInt)), y i j n))) atTop
        (𝓝 (μ.map fun p => (p, Y i p.2))))
    (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (hx : Tendsto (fun j => (ν j).map (fun n : ℕ => (x j n, (n : ProfiniteInt)))) atTop (𝓝 μ)) :
    Tendsto (fun j => (ν j).map (fun n : ℕ => ((x j n, (n : ProfiniteInt)), fun h i => y i j n h))) atTop
      (𝓝 (μ.map fun p => (p, fun h i => Y i p.2 h))) := by
  classical
  let Z (S : Finset (Fin s)) (j n : ℕ) : Path (Fin s → E) :=
    fun h i => if i ∈ S then y i j n h else 0
  let Z₀ (S : Finset (Fin s)) (z : ProfiniteInt) : Path (Fin s → E) :=
    fun h i => if i ∈ S then Y i z h else 0
  have hz (S : Finset (Fin s)) : Measurable (Z₀ S) := measurable_pi_iff.mpr fun h =>
    measurable_pi_iff.mpr fun i => by
      by_cases hi : i ∈ S
      · simpa only [Z₀, ite_eq_left hi, Function.comp_def] using (measurable_pi_apply h).comp (hY i)
      · simpa only [Z₀, ite_eq_right hi] using (measurable_const (a := (0 : E)))
  suffices ∀ S : Finset (Fin s), Tendsto (fun j => (ν j).map
      (fun n : ℕ => ((x j n, (n : ProfiniteInt)), Z S j n))) atTop
        (𝓝 (μ.map fun p => (p, Z₀ S p.2))) by
    simpa [Z, Z₀] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hc : Continuous (fun p : A × ProfiniteInt => (p, (0 : Path (Fin s → E)))) :=
      continuous_id.prodMk continuous_const
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx hc
    simp only [Z, Z₀, Finset.notMem_empty, ite_false]
    rw [show (fun (_ : ℤ) (_ : Fin s) => (0 : E)) = 0 from rfl]
    simpa only [probability_map_comp _ (measurable_of_countable _) hc.measurable,
      Function.comp_def] using h
  | insert i S hi ih =>
    let R (p : (A × ProfiniteInt) × Path (Fin s → E)) := ((p.1.1, p.2), p.1.2)
    let K (p : A × ProfiniteInt) := ((p.1, Z₀ S p.2), p.2)
    have hR : Continuous R := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
    have hgraph : Measurable (fun p : A × ProfiniteInt => (p, Z₀ S p.2)) :=
      measurable_id.prodMk ((hz S).comp measurable_snd)
    have hK : Measurable (fun p : A × ProfiniteInt => ((p.1, Z₀ S p.2), p.2)) :=
      hR.measurable.comp hgraph
    have hr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ih hR
    simp_rw [probability_map_comp _ (measurable_of_countable _) hR.measurable] at hr
    rw [probability_map_comp _ hgraph hR.measurable] at hr
    have hh := @ha (A × Path (Fin s → E)) _ _ _ _
      (fun j n => (x j n, Z S j n)) (μ.map fun p => ((p.1, Z₀ S p.2), p.2)) i hr
    let F (p : ((A × Path (Fin s → E)) × ProfiniteInt) × Path E) :
        (A × ProfiniteInt) × Path (Fin s → E) :=
      ((p.1.1.1, p.1.2), fun h k => if k = i then p.2 h else p.1.1.2 h k)
    have hF : Continuous F := (continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk
      (continuous_pi fun h => continuous_pi fun k => by
        by_cases hk : k = i
        · simpa only [hk, F, ite_true, Function.comp_def] using (continuous_apply h).comp continuous_snd
        · simpa only [F, hk, ite_false, Function.comp_def] using (continuous_apply k).comp
            ((continuous_apply h).comp continuous_fst.fst.snd))
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh hF
    simp_rw [probability_map_comp _ (measurable_of_countable _) hF.measurable] at ht
    have hYgraph : Measurable (fun p : (A × Path (Fin s → E)) × ProfiniteInt => (p, Y i p.2)) :=
      measurable_id.prodMk ((hY i).comp measurable_snd)
    rw [probability_map_comp _ hYgraph hF.measurable,
      probability_map_comp _ hK (hF.measurable.comp hYgraph)] at ht
    have he₁ (j n : ℕ) : F (((x j n, Z S j n), (n : ProfiniteInt)), y i j n) =
        ((x j n, (n : ProfiniteInt)), Z (insert i S) j n) := by
      refine Prod.ext rfl (funext fun h => funext fun k => ?_)
      by_cases hk : k = i <;> simp [F, Z, hk]
    have he₂ (p : A × ProfiniteInt) : F (((p.1, Z₀ S p.2), p.2), Y i p.2) =
        (p, Z₀ (insert i S) p.2) := by
      refine Prod.ext rfl (funext fun h => funext fun k => ?_)
      by_cases hk : k = i <;> simp [F, Z₀, hk]
    simpa only [Function.comp_def, he₁, he₂] using ht

theorem characterSufficiency : characterSufficiencyStatement := by
  classical
  intro s f hmul hmod ht
  let : PolishSpace Circle := (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  let zero (i : Fin s) := ModulusWordTendsToZero (f i)
  let g : Fin s → Phase := fun i => if zero i then 1 else canonicalPhase (f i)
  have hg := paddedPhaseTests f ht
  obtain ⟨L, m, B, χ, w, η, hL, hχ, hw, hη⟩ := finiteExactPhaseData g
  let W (z : ProfiniteInt) : Path (Torus m) := fun h i => exactResidueWord (χ i) (w i) (η i) z h
  let ρ := characterLiftLaw B W
  have hphase := characterPhaseSufficiency g B hL hg χ w η hχ hw hη
  have hdata (i : Fin s) (hi : ¬ zero i) :=
    magnitudeData (f i) (hmul i) (hmod i) hi
  let ℓ (i : Fin s) : ℝ := if hi : ¬ zero i then (hdata i hi).2.2.choose else 0
  have hℓ (i : Fin s) (hi : ¬ zero i) :
      Tendsto (correctionCentre (canonicalLogWeight (f i))) atTop (𝓝 (ℓ i)) := by
    simpa only [ℓ, dite_eq_left hi] using (hdata i hi).2.2.choose_spec
  let M (i : Fin s) (z : ProfiniteInt) : ℂ := if zero i then 0 else
    correctionMultiplier (canonicalLogWeight (f i)) (canonicalCorrection (f i)) (ℓ i) z
  have hM (i : Fin s) : Measurable (M i) := by
    by_cases hi : zero i
    · simpa only [M, ite_eq_left hi] using (measurable_const (a := (0 : ℂ)))
    · simp only [M, ite_eq_right hi, PowerCorrectionSpec.correctionMultiplier]
      have hc : Measurable (fun z : ProfiniteInt =>
          PowerCorrectionSpec.residueCorrection (canonicalCorrection (f i)) z *
            (Real.exp (ℓ i) : ℂ)) :=
        (measurableResidueCorrection _).mul measurable_const
      have hr : Measurable (fun z : ProfiniteInt =>
          (RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights (canonicalLogWeight (f i))) z : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurableUnmaskedRadius _ _)
      exact hc.mul hr
  let multiplier (N : Positive) (i : Fin s) : Path ℂ :=
    if zero i then extend (f i) else integerMultiplier (f i) N
  let F (p : ProfiniteInt × ℝ × Path (Torus s)) : Path (Fin s → ℂ) :=
    fun h i => M i (translate h p.1) * (p.2.2 h i : ℂ)
  let μ := ρ.map F
  refine ⟨μ, ?_, exactPhaseFactorErgodic B χ w η M hM⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro N hN
  refine ⟨id, ?_⟩
  let x (_ : ℕ) (n : ℕ) := shiftedRow (jointRow fun i p => g i p.val) n
  let S (p : ProfiniteInt × ℝ × Path (Torus s)) := (p.2.2, p.1)
  have hS : Continuous S := continuous_snd.snd.prodMk continuous_fst
  have hbase := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (hphase.comp hN) hS
  change Tendsto (fun j => ((uniformPrefix (N j)).map (fun n : ℕ =>
    ((n : ProfiniteInt), (n : ℝ) / (N j : ℕ), x j n))).map S) atTop _ at hbase
  simp_rw [probability_map_comp _ (measurable_of_countable _) hS.measurable,
    Function.comp_def] at hbase
  have hbase' : Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 (ρ.map S)) := hbase
  let Y (i : Fin s) (z : ProfiniteInt) : Path ℂ := fun h => M i (translate h z)
  have hY (i : Fin s) : Measurable (Y i) := measurable_pi_iff.mpr fun h =>
    (hM i).comp (continuous_translate h).measurable
  have ha (A : Type) [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
      (u : ℕ → ℕ → A) (α : ProbabilityMeasure (A × ProfiniteInt)) (i : Fin s)
      (hu : Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ => (u j n, (n : ProfiniteInt))))
        atTop (𝓝 α)) :
      Tendsto (fun j => (uniformPrefix (N j)).map (fun n : ℕ =>
        ((u j n, (n : ProfiniteInt)), shiftedRow (multiplier (N j) i) n))) atTop
        (𝓝 (α.map fun p => (p, Y i p.2))) := by
    by_cases hi : zero i
    · have hzeroWord : (fun _ : ℤ => (0 : ℂ)) = (0 : Path ℂ) := rfl
      simpa only [multiplier, Y, M, ite_eq_left hi, hzeroWord] using
        attachZeroWord N (fun j n => (u j n, (n : ProfiniteInt))) α (f i) hi hN hu
    · simpa only [multiplier, Y, M, ite_eq_right hi] using
        adjoinMultiplier N u α (f i) (hdata i hi).1 (hdata i hi).2.1 (ℓ i) (hℓ i hi) hN hu
  have hh := adjoinFiniteWords (fun j => uniformPrefix (N j))
    (fun i j n => shiftedRow (multiplier (N j) i) n) Y hY @ha x (ρ.map S) hbase'
  let T (p : (Path (Torus s) × ProfiniteInt) × Path (Fin s → ℂ)) : Path (Fin s → ℂ) :=
    fun h i => p.2 h i * (p.1.1 h i : ℂ)
  have hT : Continuous T := by
    refine continuous_pi fun h => continuous_pi fun i => ?_
    change Continuous (fun p : (Path (Torus s) × ProfiniteInt) × Path (Fin s → ℂ) =>
      p.2 h i * (p.1.1 h i : ℂ))
    have hc : Continuous (fun p : (Path (Torus s) × ProfiniteInt) × Path (Fin s → ℂ) =>
        p.1.1 h i) := (continuous_apply i).comp ((continuous_apply h).comp continuous_fst.fst)
    have hcoe : Continuous (fun z : Circle => (z : ℂ)) := by
      unfold Circle
      exact continuous_subtype_val
    have h1 : Continuous (fun p : (Path (Torus s) × ProfiniteInt) × Path (Fin s → ℂ) =>
        p.2 h i) := (continuous_apply i).comp ((continuous_apply h).comp continuous_snd)
    have h2 : Continuous (fun p : (Path (Torus s) × ProfiniteInt) × Path (Fin s → ℂ) =>
        (p.1.1 h i : ℂ)) := hcoe.comp hc
    exact h1.mul h2
  have hGraph : Measurable (fun p : Path (Torus s) × ProfiniteInt =>
      (p, fun h i => Y i p.2 h)) := measurable_id.prodMk
    (measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply h).comp ((hY i).comp measurable_snd))
  have hr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh hT
  simp_rw [probability_map_comp _ (measurable_of_countable _) hT.measurable] at hr
  rw [probability_map_comp _ hGraph hT.measurable,
    probability_map_comp _ hS.measurable (hT.measurable.comp hGraph)] at hr
  let rows (j : ℕ) (h : ℤ) : Fin s → ℂ := fun i =>
    multiplier (N j) i h * ((jointRow (fun k p => g k p.val) h i) : ℂ)
  have hrows : IsShiftLimitAlong rows N μ := by
    refine ⟨cutoff_values_tendsto _ hN, ?_⟩
    change Tendsto (fun j => (uniformPrefix (N j)).map (shiftedRow (rows j))) atTop (𝓝 μ)
    exact hr
  have hagree (j : ℕ) (h : ℤ) (hj : h ∈ Set.Icc (1 : ℤ) ((N j : ℕ) : ℤ)) :
      rows j h = jointRow f h := by
    have hp : 0 < h := lt_of_lt_of_le Int.zero_lt_one hj.1
    funext i
    let n : Positive := ⟨h.toNat, by omega⟩
    have hF : jointRow f h i = f i n := by
      change ShiftSpec.jointRow f h i = _
      rw [ComplexShiftLimits.jointExtension]
      simp only [ShiftSpec.extend, hp, dite_true, n]
    have hG : jointRow (fun k p => g k p.val) h i = g i n.val := by
      change ShiftSpec.jointRow (fun k p => g k p.val) h i = _
      rw [ComplexShiftLimits.jointExtension]
      simp only [ShiftSpec.extend, hp, dite_true, n]
    change multiplier (N j) i h * ((jointRow (fun k p => g k p.val) h i) : ℂ) = _
    rw [hF, hG]
    by_cases hi : zero i
    · simp [multiplier, hi, g, ShiftSpec.extend, hp, n]
    · simpa [multiplier, hi, g, hp, n, integerMultiplier] using
        (factorCorrection (f i) (hdata i hi).1 (hmul i) n).symm
  exact ((ShiftLimits.isShiftLimitAlong_iff_agree_on_prefix rows (fun _ => jointRow f) N μ)
    hagree).mp hrows |>.2

end
end ComplexShiftLimits
