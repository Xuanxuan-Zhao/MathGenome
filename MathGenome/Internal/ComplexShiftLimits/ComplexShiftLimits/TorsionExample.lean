import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TorsionExample
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RandomFibres

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false

namespace ComplexShiftLimits.TorsionExample

open ShiftSpec NoiseSpec LatticeSpec LatticeKernelSpec TorusFibreSpec
open ResidueSpec ResidueSamplingSpec TorsionExampleSpec

noncomputable section

private theorem basis_apply (k : ℤ) (hk : k ≠ 0) (i : Fin 1) :
    ((differenceBasis k hk) i : ExponentVector 2) = differenceRow k := by
  unfold differenceBasis
  exact Module.Basis.coe_span_apply _ i

private theorem projection_apply (k : ℤ) (hk : k ≠ 0) (z : Torus 2) (i : Fin 1) :
    torusProjection (differenceBasis k hk) z i = (z 0 / z 1) ^ k := by
  change torusCharacter _ z = _
  rw [basis_apply]
  simp [NoiseSpec.torusCharacter, differenceRow, Fin.prod_univ_two, mul_zpow, div_eq_mul_inv]

private theorem mem_kernel (k : ℤ) (hk : k ≠ 0) (z : Torus 2) :
    z ∈ torusKernel (differenceBasis k hk) ↔ (z 0 / z 1) ^ k = 1 := by
  change torusProjection (differenceBasis k hk) z = 1 ↔ _
  constructor
  · intro h
    simpa only [projection_apply, Pi.one_apply] using congrFun h (0 : Fin 1)
  · intro h
    funext i
    simpa only [projection_apply, Pi.one_apply] using h

private theorem differenceLattice_eq (k : ℤ) :
    differenceLattice k = Submodule.span ℤ {differenceRow k} := by
  rw [differenceLattice, Set.range_const]

theorem saturation : saturationStatement := by
  intro w
  rw [differenceLattice_eq 1, differenceLattice_eq 2]
  constructor
  · intro hw
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    refine ⟨2, by decide, Submodule.mem_span_singleton.mpr ⟨a, ?_⟩⟩
    rw [← ha]
    ext i
    fin_cases i <;> simp [differenceRow] <;> ring
  · rintro ⟨k, hk, hw⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    have h0 : a * 2 = k * w 0 := congrFun ha 0
    have h1 : a * (-2) = k * w 1 := congrFun ha 1
    have hz : k * (w 0 + w 1) = 0 := by linarith [mul_add k (w 0) (w 1)]
    have hs := (mul_eq_zero.mp hz).resolve_left hk
    refine Submodule.mem_span_singleton.mpr ⟨w 0, ?_⟩
    ext i
    fin_cases i
    · simp [differenceRow]
    · suffices -w 0 = w 1 by simpa [differenceRow] using this
      linarith


local notation "b₂" => differenceBasis 2 (by decide)
local notation "b₁" => differenceBasis 1 (by decide)
local notation "haarCircle" => (ShiftLimits.ProcessSpec.circleHaar)

private theorem sign_cases (a : Signs) : a = 1 ∨ a = negativeSign := by
  have ha : (a.val : ℂ) ^ 2 = 1 := by
    have h : a.val ^ (2 : ℕ) = 1 := a.property
    simpa using congrArg (fun z : Circle => (z : ℂ)) h
  exact (sq_eq_one_iff.mp ha).imp
    (fun h => Subtype.ext (Subtype.ext h))
    (fun h => Subtype.ext (Subtype.ext h))

private theorem negativeSign_ne_one : negativeSign ≠ 1 := by
  intro h
  have h' := congrArg (fun a : Signs => (a.val : ℂ)) h
  norm_num [negativeSign] at h'

private theorem negativeSign_mul_self : negativeSign * negativeSign = 1 := by
  apply Subtype.ext
  change (-1 : Circle) * (-1) = 1
  simp

private instance : fairSigns.toMeasure.IsMulLeftInvariant := by
  constructor
  intro a
  rcases sign_cases a with rfl | rfl
  · simp
  · have hm : Measurable (negativeSign * ·) := measurable_const_mul _
    change ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac negativeSign)).map
        (negativeSign * ·) = _
    rw [Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm]
    simp [Measure.map_dirac' hm, fairSigns, negativeSign_mul_self, add_comm]

private instance : ((haarCircle).toMeasure).IsHaarMeasure := by
  change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
  unfold OrdinaryV89.AffineRecords.circleLaw
  infer_instance

private theorem signedLetter_zero (p : Signs × Circle) :
    signedLetter p 0 = (p.1 : Circle) * p.2 := rfl

private theorem signedLetter_one (p : Signs × Circle) : signedLetter p 1 = p.2 := rfl

private theorem measurable_signedLetter : Measurable signedLetter := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact (measurable_subtype_coe.comp measurable_fst).mul measurable_snd
  · exact measurable_snd

private def signedKernel : Signs × Circle →* torusKernel b₂ where
  toFun p := ⟨signedLetter p, by
    rw [mem_kernel, signedLetter_zero, signedLetter_one, mul_div_cancel_right]
    exact zpow_natCast p.1.val 2 ▸ p.1.property⟩
  map_one' := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [signedLetter]
  map_mul' p q := by
    apply Subtype.ext
    funext i
    fin_cases i <;>
      simp [signedLetter, mul_mul_mul_comm, Pi.mul_apply]

private theorem measurable_signedKernel : Measurable signedKernel :=
  measurable_signedLetter.subtype_mk

private theorem surjective_signedKernel : Function.Surjective signedKernel := by
  intro x
  have hx := (mem_kernel 2 (by decide) x.val).mp x.property
  let a : Signs := ⟨x.val 0 / x.val 1, by
    change (x.val 0 / x.val 1) ^ (2 : ℕ) = 1
    exact hx⟩
  refine ⟨(a, x.val 1), Subtype.ext ?_⟩
  funext i
  fin_cases i
  · exact div_mul_cancel _ _
  · rfl

private theorem signedKernel_map :
    (fairSigns.toMeasure.prod (haarCircle).toMeasure).map signedKernel =
      (torusKernelHaar b₂).toMeasure := by
  let μ := (fairSigns.toMeasure.prod (haarCircle).toMeasure).map signedKernel
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff measurable_signedKernel.aemeasurable).2 inferInstance
  let : μ.IsMulLeftInvariant :=
    isMulLeftInvariant_map (μ := fairSigns.toMeasure.prod (haarCircle).toMeasure)
      signedKernel.toMulHom measurable_signedKernel surjective_signedKernel
  let : CompactSpace (torusKernel b₂) := isCompact_iff_compactSpace.mp
    (ComplexShiftLimits.isClosed_torusKernel b₂).isCompact
  let K : TopologicalSpace.PositiveCompacts (torusKernel b₂) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  change μ = Measure.haarMeasure K
  simpa [K] using Measure.haarMeasure_unique μ K

private def kernelWord {k : ℤ} {hk : k ≠ 0} :
    Path (torusKernel (differenceBasis k hk)) → Path (Torus 2) :=
  fun e h => (e h).val

private theorem measurable_kernelWord {k : ℤ} {hk : k ≠ 0} :
    Measurable (kernelWord (k := k) (hk := hk)) :=
  Measurable.of_eval fun h => measurable_subtype_coe.comp (measurable_pi_apply h)

private theorem kernelWord_map :
    (ShiftLimits.ProcessSpec.iid (torusKernelHaar b₂)).toMeasure.map kernelWord =
      signedWord.toMeasure := by
  change (Measure.infinitePi (fun _ : ℤ => (torusKernelHaar b₂).toMeasure)).map
    (fun e h => (e h).val) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_subtype_coe)]
  change Measure.infinitePi _ = Measure.infinitePi _
  congr 1
  funext h
  rw [← signedKernel_map, Measure.map_map measurable_subtype_coe measurable_signedKernel]
  rfl

private theorem lift_dirac (k : ℤ) (hk : k ≠ 0) :
    (torusLiftLaw (differenceBasis k hk)
      (⟨Measure.dirac (1 : Path (Torus 1)), inferInstance⟩ : ProcessLaw (Torus 1))).toMeasure =
      (ShiftLimits.ProcessSpec.iid (torusKernelHaar (differenceBasis k hk))).toMeasure.map kernelWord := by
  classical
  let b := differenceBasis k hk
  let hσ : IsMeasurableTorusSection b (fun y => if y = 1 then 1 else torusSection b y) := by
    classical
    refine ⟨Measurable.ite (measurableSet_singleton _) measurable_const
      (measurable_torusSection b), ?_⟩
    intro y
    by_cases hy : y = 1
    · simp [hy]
    · simp [hy, (ComplexShiftLimits.canonicalTorusSection b).2 y]
  change Measure.bind (Measure.dirac (1 : Path (Torus 1))) (torusLiftKernel b) = _
  rw [Measure.dirac_bind (torusLiftKernel b).measurable]
  change LatticeKernelSpec.torusLiftKernel b 1 = _
  rw [← ComplexShiftLimits.torusLiftSectionIndependent b hσ]
  change (ShiftLimits.ProcessSpec.iid (torusKernelHaar b)).toMeasure.map
    (fun e h => (if (1 : Path (Torus 1)) h = 1 then 1 else torusSection b ((1 : Path (Torus 1)) h))
      * (e h).val) = _
  simp
  rfl

theorem signedLift : signedLiftStatement :=
  Subtype.ext ((lift_dirac 2 (by decide)).trans kernelWord_map)

theorem marginal : marginalStatement := by
  intro i
  apply Subtype.ext
  change (ProbabilityMeasure.map signedWord (fun x h => x h i)).toMeasure = _
  rw [ProbabilityMeasure.toMeasure_map]
  change (Measure.infinitePi _).map (fun (x : Path (Torus 2)) h => x h i) = Measure.infinitePi _
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_pi_apply i)]
  congr 1
  funext h
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_pi_apply i) measurable_signedLetter]
  fin_cases i
  · have hm : MeasurePreserving (fun p : Signs × Circle => (p.1 : Circle) * p.2)
        (fairSigns.toMeasure.prod (haarCircle).toMeasure) (haarCircle).toMeasure := by
      -- Integrate the Haar-preserving translations over the sign.
      refine ⟨(measurable_subtype_coe.comp measurable_fst).mul measurable_snd, ?_⟩
      ext s hs
      have hf : Measurable (fun p : Signs × Circle => (p.1 : Circle) * p.2) :=
        (measurable_subtype_coe.comp measurable_fst).mul measurable_snd
      rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs)]
      have he : ∀ a : Signs, (haarCircle).toMeasure ((fun b : Circle => ((a : Circle) * b)) ⁻¹' s) =
          (haarCircle).toMeasure s := fun a => measure_preimage_mul _ _ s
      change (∫⁻ a : Signs, (haarCircle).toMeasure ((fun b : Circle => (a : Circle) * b) ⁻¹' s)
        ∂fairSigns.toMeasure) = _
      simp [he]
    exact hm.map_eq
  · exact (measurePreserving_snd (μ := fairSigns.toMeasure) (ν := (haarCircle).toMeasure)).map_eq


theorem diagonalComparison : diagonalComparisonStatement := by
  constructor
  · rw [lift_dirac 1 (by decide), ae_map_iff
      (measurable_kernelWord (k := 1) (hk := by decide)).aemeasurable]
    · exact ae_of_all _ fun e h => div_eq_one.mp (by
        simpa only [kernelWord, zpow_one] using (mem_kernel 1 (by decide) (e h).val).mp (e h).property)
    · simpa only [Set.ofPred_forall, Function.comp_apply] using
        (MeasurableSet.iInter fun h : ℤ => measurableSet_eq_fun
        ((measurable_pi_apply 0).comp (measurable_pi_apply (X := fun _ : ℤ => Torus 2) h))
        ((measurable_pi_apply 1).comp (measurable_pi_apply (X := fun _ : ℤ => Torus 2) h)))
  · intro h
    let D : Set (Torus 2) := {z | z 0 = z 1}
    have hD : MeasurableSet D := measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)
    change signedWord.toMeasure ((fun x => x h) ⁻¹' D) = _
    rw [← Measure.map_apply (measurable_pi_apply h) hD]
    change ((Measure.infinitePi _).map (fun (x : Path (Torus 2)) => x h)) D = _
    rw [Measure.infinitePi_map_eval, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply measurable_signedLetter hD]
    have hpre : signedLetter ⁻¹' D = ({1} : Set Signs) ×ˢ (Set.univ : Set Circle) := by
      ext p
      change (signedLetter p 0 = signedLetter p 1) ↔ p.1 = 1 ∧ p.2 ∈ Set.univ
      simp only [signedLetter_zero, signedLetter_one, mul_eq_right, Set.mem_univ, and_true]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    change (fairSigns.toMeasure.prod (haarCircle).toMeasure) (signedLetter ⁻¹' D) = _
    rw [hpre, Measure.prod_prod]
    simp [fairSigns, Measure.add_apply, Measure.smul_apply, negativeSign_ne_one]

theorem exactCharacterLattice : characterLatticeStatement := by
  change characterLattice signedWord = _
  have hl := signedLift
  change torusLiftLaw b₂ _ = signedWord at hl
  rw [← hl]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨F, u, j, hj, hn, rfl⟩
    by_contra huv
    exact hn (ComplexShiftLimits.torusLiftOffLatticeMoment b₂ _ F u ⟨j, hj, huv⟩)
  · conv_lhs => rw [differenceLattice_eq]
    apply Submodule.span_le.mpr
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst v
    apply Submodule.subset_span
    refine ⟨{0}, fun _ => latticeRowMap b₂ (fun _ => 1), 0, by simp, ?_, ?_⟩
    · rw [ComplexShiftLimits.torusLiftOnLatticeMoment]
      simp [LatticeSpec.mixedTorusMoment, NoiseSpec.torusCharacter, integral_dirac]
    · rw [ComplexShiftLimits.latticeRowMap_apply]
      simp [basis_apply]

private def addWord {m : ℕ} (w : Path (Torus m)) (p : ProfiniteInt × ℝ) :
    ProfiniteInt × ℝ × Path (Torus m) := (p.1, p.2, w)

private def projectedMarkedWord : MarkedLaw (Torus 1) :=
  ProbabilityMeasure.map residuePositionLaw (addWord (1 : Path (Torus 1)))

private theorem constant_markedLimit (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    IsMarkedShiftLimitAlong (fun _ => ShiftSpec.extend constantPhase) N projectedMarkedWord := by
  have he : ShiftSpec.extend constantPhase = 1 := by
    funext h
    simp [ShiftSpec.extend, constantPhase]
  have hc : Continuous (addWord (1 : Path (Torus 1))) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  refine ⟨hN, ?_⟩
  have ht := (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp
    (ComplexShiftLimits.ResidueSampling.residuePosition N hN)
  change Tendsto _ atTop (𝓝 (ProbabilityMeasure.map residuePositionLaw (addWord (1 : Path (Torus 1)))))
  convert ht using 1
  funext j
  apply Subtype.ext
  let μ := (ShiftSpec.uniformPrefix (N j)).toMeasure
  let f (n : ℕ) : ProfiniteInt × ℝ := (n, (n : ℝ) / (N j : ℕ))
  change μ.map (fun n : ℕ => ((f n).1, (f n).2,
    ShiftLimits.ProcessSpec.shiftedRow (ShiftSpec.extend constantPhase) n)) =
    (μ.map f).map (addWord (1 : Path (Torus 1)))
  rw [Measure.map_map hc.measurable (measurable_of_countable _)]
  rw [he]
  rfl

private theorem canonical_at_one_mem :
    torusSection b₂ 1 ∈ torusKernel b₂ :=
  (ComplexShiftLimits.canonicalTorusSection b₂).2 1

private def translatedKernelWord (e : Path (torusKernel b₂)) : Path (Torus 2) :=
  fun h => torusSection b₂ 1 * (e h).val

private theorem translatedKernelWord_map :
    (ShiftLimits.ProcessSpec.iid (torusKernelHaar b₂)).toMeasure.map translatedKernelWord =
      signedWord.toMeasure := by
  let a : torusKernel b₂ := ⟨_, canonical_at_one_mem⟩
  let T : Path (torusKernel b₂) → Path (torusKernel b₂) := fun e h => a * e h
  have hT : Measurable T := Measurable.of_eval fun h => (measurable_const_mul a).comp
    (measurable_pi_apply h)
  have hm : (ShiftLimits.ProcessSpec.iid (torusKernelHaar b₂)).toMeasure.map T =
      (ShiftLimits.ProcessSpec.iid (torusKernelHaar b₂)).toMeasure := by
    change (Measure.infinitePi _).map (fun e h => a * e h) = Measure.infinitePi _
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_const_mul a)]
    simp [map_mul_left_eq_self]
  have he : translatedKernelWord = kernelWord ∘ T := rfl
  rw [he, ← Measure.map_map measurable_kernelWord hT, hm, kernelWord_map]

private theorem measurable_translatedKernelWord : Measurable translatedKernelWord :=
  Measurable.of_eval fun h => measurable_const.mul
    (measurable_subtype_coe.comp (measurable_pi_apply h))

private theorem markedLift_eq :
    RandomFibresSpec.markedLift b₂ projectedMarkedWord = signedMarkedWord := by
  let M := (ShiftLimits.ProcessSpec.iid (torusKernelHaar b₂)).toMeasure
  let R := residuePositionLaw.toMeasure
  let A (p : (ProfiniteInt × ℝ) × Path (Torus 2)) : ProfiniteInt × ℝ × Path (Torus 2) :=
    (p.1.1, p.1.2, p.2)
  have hA : Measurable A := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hB : Measurable (addWord (1 : Path (Torus 1))) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hC : Measurable (fun (p : (ProfiniteInt × ℝ × Path (Torus 1)) × Path (torusKernel b₂)) =>
      (p.1.1, p.1.2.1, fun h => torusSection b₂ (p.1.2.2 h) * (p.2 h).val)) := by
    refine (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        (Measurable.of_eval fun h => ?_))
    exact ((measurable_torusSection b₂).comp ((measurable_pi_apply h).comp
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))).mul
      (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd))
  apply Subtype.ext
  unfold RandomFibresSpec.markedLift projectedMarkedWord signedMarkedWord
  simp only [ProbabilityMeasure.toMeasure_map]
  change ((R.map (addWord (1 : Path (Torus 1)))).prod M).map _ = (R.prod signedWord.toMeasure).map A
  have hl : (R.map (addWord (1 : Path (Torus 1)))).prod M = (R.prod M).map (Prod.map (addWord (1 : Path (Torus 1))) id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map R M hB measurable_id
  have hr : R.prod signedWord.toMeasure = (R.prod M).map (Prod.map id translatedKernelWord) := by
    rw [← translatedKernelWord_map]
    simpa only [Measure.map_id] using
      Measure.map_prod_map R M measurable_id measurable_translatedKernelWord
  rw [hl, hr, Measure.map_map hC (hB.prodMap measurable_id),
    Measure.map_map hA (measurable_id.prodMap measurable_translatedKernelWord)]
  rfl

private theorem signedMarkedWord_marginal :
    ProbabilityMeasure.map signedMarkedWord (fun p => p.2.2) = signedWord := by
  apply Subtype.ext
  change ((residuePositionLaw.toMeasure.prod signedWord.toMeasure).map
    (fun p => (p.1.1, p.1.2, p.2))).map (fun p => p.2.2) = _
  have h₁ : Measurable (fun p : ProfiniteInt × ℝ × Path (Torus 2) => p.2.2) :=
    measurable_snd.comp measurable_snd
  have h₂ : Measurable (fun p : (ProfiniteInt × ℝ) × Path (Torus 2) => (p.1.1, p.1.2, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (Measure.map_map h₁ h₂).trans
    (measurePreserving_snd (μ := residuePositionLaw.toMeasure) (ν := signedWord.toMeasure)).map_eq

theorem realization : realizationStatement := by
  intro N hN
  dsimp only
  have hm : IsCompletelyMultiplicative constantPhase := by
    intro n k
    simp [constantPhase]
  filter_upwards [ComplexShiftLimits.RandomFibres.primeLiftMarkedConvergence b₂ constantPhase
    N projectedMarkedWord hm (constant_markedLimit N hN)] with e he
  obtain ⟨hmul, hproj⟩ :=
    ComplexShiftLimits.RandomFibres.primeLiftProjection b₂ constantPhase hm e
  rw [markedLift_eq] at he
  refine ⟨hmul, hproj, he, hN, ?_⟩
  have ht := (ProbabilityMeasure.continuous_map
    (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp he.2
  have hmarg (j : ℕ) := ComplexShiftLimits.markedMarginal
    (ShiftSpec.extend (RandomFibresSpec.primeLift b₂ constantPhase e)) (N j)
  change Tendsto (fun j => ShiftSpec.empiricalLaw
    (ShiftSpec.extend (RandomFibresSpec.primeLift b₂ constantPhase e)) (N j)) atTop (𝓝 signedWord)
  simpa only [Function.comp_def, signedMarkedWord_marginal, hmarg] using ht

end

end ComplexShiftLimits.TorsionExample
