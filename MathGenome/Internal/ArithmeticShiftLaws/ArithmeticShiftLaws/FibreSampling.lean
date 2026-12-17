import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FibreSampling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TorusFibre
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeKernel
import Mathlib.MeasureTheory.Group.Integral
import Batteries.Tactic.OpenPrivate

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

namespace ArithmeticShiftLaws.FibreSampling

open ComplexShiftLimits FibreSamplingSpec

noncomputable section

open private circleRootEquiv kernelProductEquiv tailIndex character_mul character_continuous
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TorusFibre

private instance compactHaar_haar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] :
    (compactHaar (G := G)).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

private instance compactHaar_probability {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] :
    IsProbabilityMeasure (compactHaar (G := G)) :=
  ⟨Measure.haarMeasure_self⟩

private theorem compactHaar_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    [SecondCountableTopology G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    compactHaar = μ := by
  unfold compactHaar
  exact (Measure.haarMeasure_eq_iff _ μ).mpr (measure_univ (μ := μ))

private instance rootHaar_haar (r : ℕ+) : (rootHaar r).IsHaarMeasure := by
  unfold rootHaar
  infer_instance

private instance rootHaar_probability (r : ℕ+) : IsProbabilityMeasure (rootHaar r) := by
  unfold rootHaar
  infer_instance

private theorem rootHaar_eq_sum (r : ℕ+) :
    rootHaar r = (↑(r : ℕ) : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (circleRootEquiv r j) := by
  classical
  let e := circleRootEquiv r
  let := Fintype.ofEquiv (Fin (r : ℕ)) e
  have hc : Fintype.card (circleRoots r) = (r : ℕ) := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  apply Measure.ext_of_singleton
  intro x
  have hmass : (↑(r : ℕ) : ℝ≥0∞) * rootHaar r {x} = 1 := calc
    _ = ∑ _ : circleRoots r, rootHaar r {x} := by simp [hc]
    _ = ∑ y : circleRoots r, rootHaar r {y} :=
      Finset.sum_congr rfl fun y _ => (Measure.haar_singleton _ x).trans (Measure.haar_singleton _ y).symm
    _ = 1 := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  have hn : (↑(r : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast r.ne_zero
  have hx : rootHaar r {x} = (↑(r : ℕ) : ℝ≥0∞)⁻¹ := calc
    _ = (↑(r : ℕ) : ℝ≥0∞)⁻¹ * ((↑(r : ℕ) : ℝ≥0∞) * rootHaar r {x}) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hn (by simp), one_mul]
    _ = _ := by rw [hmass, mul_one]
  have hd : (∑ j, Measure.dirac (e j)) {x} = 1 := by
    rw [Measure.finsetSum_apply, Finset.sum_eq_single (e.symm x)]
    · simp
    · intro j _ hj
      have hne : e j ≠ x := fun he => hj (e.injective (he.trans (e.apply_symm_apply x).symm))
      simp [Measure.dirac_apply', hne]
    · simp
  change rootHaar r {x} = ((↑(r : ℕ) : ℝ≥0∞)⁻¹ • ∑ j, Measure.dirac (e j)) {x}
  rwa [Measure.smul_apply, smul_eq_mul, hd, mul_one]

/-- Translation by the principal root identifies the root subgroup with
the entire target root set, and carries counting probability to counting probability. -/
theorem uniformRoots : uniformRootsStatement := by
  intro r w
  let p := ShiftLimits.LiftingSpec.rootSection r w
  have hp : p ^ (r : ℕ) = w := ShiftLimits.rootSection_pow r w
  let e : circleRoots r ≃ {z : Circle // z ^ (r : ℕ) = w} :=
    { toFun := fun z => ⟨p * (z : Circle), by
        rw [mul_pow, hp, show (z : Circle) ^ (r : ℕ) = 1 from z.prop, mul_one]⟩
      invFun := fun z => ⟨p⁻¹ * (z : Circle), by
        change (p⁻¹ * (z : Circle)) ^ (r : ℕ) = 1
        rw [mul_pow, inv_pow, hp, z.prop, inv_mul_cancel]⟩
      left_inv := fun z => Subtype.ext (inv_mul_cancel_left p (z : Circle))
      right_inv := fun z => Subtype.ext (mul_inv_cancel_left p (z : Circle)) }
  refine ⟨(circleRootEquiv r).trans e, ?_⟩
  have hf : Measurable (fun z : circleRoots r => p * (z : Circle)) :=
    measurable_const.mul measurable_subtype_coe
  change (rootHaar r).map (fun z : circleRoots r => p * (z : Circle)) = _
  rw [rootHaar_eq_sum, Measure.map_smul _ hf.aemeasurable, Measure.map_finset_sum' hf.aemeasurable]
  simp only [Measure.map_dirac' hf]
  rfl

theorem measurableSection : measurableSectionStatement := by
  intro s m L b
  obtain ⟨_, _, _, _, _, _, σ, _, _, _, _, _, _, hσ, hright⟩ := torusProjectionDiagonal b
  exact ⟨torusProjectionSurjective b, measurable_torusSection b,
    (torusSection_isSection b ⟨σ, hσ, hright⟩).2⟩

variable {s m : ℕ} {L : Submodule ℤ (ExponentVector s)} (b : Basis (Fin m) ℤ L)

private theorem translate_measurable (x : Torus s) :
    Measurable (fun z : torusKernel b => x * (z : Torus s)) :=
  measurable_const.mul measurable_subtype_coe

private theorem fibre_apply (y : Torus m) :
    torusFibreKernel b y = (torusKernelHaar b : Measure (torusKernel b)).map
      (fun z : torusKernel b => torusSection b y * (z : Torus s)) :=
  rfl

private theorem fibre_eq_section (σ : Torus m → Torus s) (hσ : Measurable σ)
    (hright : Function.RightInverse σ (torusProjection b)) (y : Torus m) :
    torusFibreKernel b y = torusFibreKernelWithSection b σ hσ y := by
  let x := torusSection b y
  have hx : torusProjection b x = y := (measurableSection b).2.2 y
  let d : torusKernel b := ⟨x⁻¹ * σ y, by
    change torusProjection b (x⁻¹ * σ y) = 1
    rw [map_mul, map_inv, hx, hright y, inv_mul_cancel]⟩
  let μ := (torusKernelHaar b : Measure (torusKernel b))
  rw [fibre_apply, torusFibreKernelWithSection_apply]
  change μ.map (fun z : torusKernel b => x * (z : Torus s)) = _
  conv_lhs => rw [← map_mul_left_eq_self μ d]
  rw [Measure.map_map (translate_measurable b x) (measurable_const_mul d)]
  congr 1
  funext z
  change x * ((x⁻¹ * σ y) * (z : Torus s)) = σ y * (z : Torus s)
  rw [← mul_assoc, mul_inv_cancel_left]

private theorem tagLaw_map {r : Fin m → ℕ+}
    (F : torusKernel b ≃ₜ* ((∀ i, circleRoots (r i)) × Torus (s - m))) :
    (diagonalTagLaw (s := s) r).map F.symm = (torusKernelHaar b : Measure (torusKernel b)) := by
  let μ := diagonalTagLaw (s := s) r
  let : IsProbabilityMeasure μ := by unfold μ diagonalTagLaw; infer_instance
  let : μ.IsMulLeftInvariant := by unfold μ diagonalTagLaw; infer_instance
  let : (μ.map F.symm).IsMulLeftInvariant :=
    isMulLeftInvariant_map (μ := μ) F.symm.toMulEquiv.toMonoidHom.toMulHom
      F.symm.continuous.measurable F.symm.surjective
  let : IsProbabilityMeasure (μ.map F.symm) :=
    inferInstance
  let : CompactSpace (torusKernel b) :=
    isCompact_iff_compactSpace.mp (isClosed_torusKernel b).isCompact
  change μ.map F.symm = compactHaar
  exact (compactHaar_eq _).symm

theorem productFibreSampling : productFibreSamplingStatement := by
  intro s m L b
  obtain ⟨h, r, c, a, E, D, σ, _, hE, hD, hp, hroot, hfree, hσ, hright⟩ :=
    torusProjectionDiagonal b
  let F := kernelProductEquiv hp
  refine ⟨h, r, c, a, E, D, σ, hσ, F, hright, hE, hD, hp, ?_, ?_, ?_⟩
  · intro y p i
    change E (σ y * ((F.symm p : torusKernel b) : Torus s)) (Fin.castLE h i) = _
    rw [map_mul, Pi.mul_apply, hroot]
    exact congrArg (fun z : Circle => ShiftLimits.LiftingSpec.rootSection (r i) (D y i) * z)
      (congrArg (fun q => (q.1 i : Circle)) (F.apply_symm_apply p))
  · intro y p j
    change E (σ y * ((F.symm p : torusKernel b) : Torus s)) (tailIndex h j) = _
    have hj : m ≤ (tailIndex h j).val := by simp [tailIndex]
    rw [map_mul, Pi.mul_apply, hfree _ _ hj, one_mul]
    exact congrArg (fun q => q.2 j) (F.apply_symm_apply p)
  · intro y
    have heq := fibre_eq_section b σ hσ hright y
    refine ⟨heq, ?_⟩
    have hF : Measurable (F.symm : _ → torusKernel b) := F.symm.continuous.measurable
    rw [heq, torusFibreKernelWithSection_apply, ← tagLaw_map b F,
      Measure.map_map (translate_measurable b (σ y)) hF]
    rfl

theorem fibreSupport : fibreSupportStatement := by
  intro s m L b y
  refine ⟨inferInstance, ?_⟩
  rw [fibre_apply]
  have hm : MeasurableSet {z : Torus s | torusProjection b z = y} :=
    (isClosed_singleton.preimage (continuous_torusProjection b)).measurableSet
  rw [ae_map_iff (translate_measurable b _).aemeasurable hm]
  filter_upwards with z
  have hz : torusProjection b (z : Torus s) = 1 := z.prop
  rw [map_mul, (measurableSection b).2.2 y, hz, mul_one]

theorem fibreCharacter : fibreCharacterStatement := by
  intro s m L b y
  constructor
  · intro u
    calc
      _ = ∫ _ : Torus s, (torusCharacter u y : ℂ) ∂torusFibreKernel b y := by
        apply integral_congr_ae
        filter_upwards [(fibreSupport b y).2] with z hz
        change (torusCharacter (latticeRowMap b u) z : ℂ) = _
        rw [torusCharacter_latticeRowMap, hz]
      _ = _ := by
        let := (fibreSupport b y).1
        simp
  · intro v hv
    obtain ⟨w, hw, hne⟩ := not_forall₂.mp (mt (torusKernelAnnihilator b v).mp hv)
    let k : torusKernel b := ⟨w, hw⟩
    let μ := (torusKernelHaar b : Measure (torusKernel b))
    let x := torusSection b y
    let f (z : torusKernel b) : ℂ := (torusCharacter v (x * (z : Torus s)) : ℂ)
    have htrans := integral_mul_left_eq_self (μ := μ) f k
    have hfactor (z : torusKernel b) : f (k * z) = (torusCharacter v w : ℂ) * f z := by
      change (torusCharacter v (x * (w * (z : Torus s))) : ℂ) = _
      rw [← mul_left_comm w x, character_mul, Circle.coe_mul]
    simp only [hfactor, integral_const_mul] at htrans
    have hc : (torusCharacter v w : ℂ) ≠ 1 := fun h => hne (Subtype.ext h)
    have hzero : (∫ z, f z ∂μ) = 0 := by
      by_contra hn
      exact hc (mul_right_cancel₀ hn (htrans.trans (one_mul _).symm))
    rw [fibre_apply]
    change (∫ z : Torus s, (torusCharacter v z : ℂ)
      ∂μ.map (fun z : torusKernel b => x * (z : Torus s))) = 0
    have hcont : Continuous (fun z : Torus s => (torusCharacter v z : ℂ)) :=
      continuous_subtype_val.comp (character_continuous v)
    rw [integral_map (translate_measurable b x).aemeasurable hcont.aestronglyMeasurable]
    exact hzero

end

end ArithmeticShiftLaws.FibreSampling
