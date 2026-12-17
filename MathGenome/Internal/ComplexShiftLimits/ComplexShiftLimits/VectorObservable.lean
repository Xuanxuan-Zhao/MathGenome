import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.VectorObservable
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorFinite
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.HaarDisplacement
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StationaryCoupling
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace ComplexShiftLimits.VectorObservable

noncomputable section

open VectorObservableSpec VectorAmbiguitySpec JointMaskedSpec MaskedKernelSpec
open NoiseSpec (Torus torusCharacter torusFourierMoment)
open LatticeSpec (ExponentVector latticeRowMap)
open ResidueSpec (ProfiniteInt translate residueHaar)
open ShiftSpec (Path shift)
open TopCoordinatesSpec ApproximateSelectorSpec
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

open private measurable_localFactors measurable_radius measurable_signal measurable_active
  continuous_character disc_continuous disc_zero_iff cost_nonneg minimum_nonneg minimum_le
  char_mul fiber_mul fiber_inv from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.VectorAmbiguity
open private baseLaw rawBackground applySignal backgroundLaw_eq measurable_rawBackground
  measurable_applySignal firstMarginal joint_stationary from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedKernel
open private measurable_kernel measurable_probEval from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

variable {s b l : ℕ}

set_option maxHeartbeats 850000

private theorem measurable_word : Measurable (@observation s b l) :=
  Measurable.of_eval fun h => measurable_snd.comp (measurable_pi_apply h)

private theorem measurable_residue : Measurable (@VectorObservableSpec.residue s b l) :=
  measurable_fst.comp (measurable_fst.comp (measurable_pi_apply 0))

private theorem measurable_poly (d : JointMaskedModelData s b l) (i : Fin (b + l)) :
    Measurable (polynomialPath d · i) := by
  apply Measurable.of_eval
  intro h
  have hh : Measurable (fun x : Sample s b l => (x h).1) :=
    measurable_fst.comp (measurable_pi_apply h)
  have hs : Measurable (fun x : Sample s b l => (x h).1.2.2 i) :=
    (measurable_pi_apply i).comp ((measurable_snd.comp measurable_snd).comp hh)
  have hc : Measurable (fun x : Sample s b l => localFactors d (x h).1.1 i) :=
    (measurable_pi_apply i).comp ((measurable_localFactors d).comp (measurable_fst.comp hh))
  exact hs.div hc

private theorem measurable_difference : Measurable unitPhaseDifference :=
  Measurable.of_eval fun h => (measurable_pi_apply (h + 1)).div (measurable_pi_apply h)

private theorem measurable_top (d : JointMaskedModelData s b l) : Measurable (topVector d) :=
  Measurable.of_eval fun i =>
    (measurable_pi_apply 0).comp ((measurable_difference.iterate _).comp (measurable_poly d i))

private theorem moving_polynomial (d : ShiftSpec.Positive) (β u : ℝ)
    (θ : Fin (d : ℕ) → ℝ) :
    IsPhasePolynomial (if β = 0 then (d : ℕ) - 1 else (d : ℕ))
      (PolynomialSpec.polynomialPhasePath d β u θ) := by
  classical
  let p : Polynomial ℝ := (∑ a : Fin (d : ℕ), Polynomial.C (θ a) * Polynomial.X ^ (a : ℕ)) +
    Polynomial.C (PolynomialSpec.leadingPhaseCoefficient d β u) * Polynomial.X ^ (d : ℕ)
  have he : (fun h : ℤ => Circle.exp (p.eval (h : ℝ))) =
      PolynomialSpec.polynomialPhasePath d β u θ := by
    funext h
    simp [p, PolynomialSpec.polynomialPhasePath, Polynomial.eval_finsetSum]
  rw [← he]
  apply (realPolynomialPhase _ p ?_).2.1
  have hs : (∑ a : Fin (d : ℕ), Polynomial.C (θ a) * Polynomial.X ^ (a : ℕ)).natDegree ≤
      (d : ℕ) - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := a.isLt; omega)
  split_ifs with h
  · simpa [p, PolynomialSpec.leadingPhaseCoefficient, h] using hs
  · exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hs.trans (Nat.sub_le _ _)) (Polynomial.natDegree_C_mul_X_pow_le _ _))

private theorem model_polynomial (d : JointMaskedModelData s b l) (x : JointMaskedBackground d)
    (i : Fin (b + l)) :
    IsPhasePolynomial (degrees d i) (fun h => JointModelSpec.jointPhaseWord d.phase x.2.1 x.2.2 h i) := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [degrees, JointModelSpec.jointPhaseWord, Fin.append_left]
    funext h
    change (d.phase.η j * Circle.exp (d.phase.t j * Real.log x.2.1)) / _ = 1
    exact div_self' _
  · intro j
    simpa only [degrees, JointModelSpec.jointPhaseWord, Fin.append_right] using
      moving_polynomial (d.phase.degree j) (d.phase.β j) x.2.1 (x.2.2 j)

private theorem sample_geometry (d : JointMaskedModelData s b l) :
    ∀ᵐ x ∂(jointLaw d : Measure (Sample s b l)),
      (∀ h, (x h).1.1 = translate h (VectorObservableSpec.residue x)) ∧
      (∀ i, IsPhasePolynomial (degrees d i) (polynomialPath d x i)) := by
  let bg : Sample s b l → Path (BackgroundLetter b l) := fun x h => (x h).1
  have hbg : Measurable bg := Measurable.of_eval fun h => measurable_fst.comp (measurable_pi_apply h)
  let P : Path (BackgroundLetter b l) → Prop := fun y =>
    (∀ h, (y h).1 = translate h (y 0).1) ∧
    (∀ i, IsPhasePolynomial (degrees d i)
      (fun h => (y h).2.2 i / localFactors d (y h).1 i))
  have hP : MeasurableSet {y | P y} := by
    simp only [P, TopCoordinatesSpec.IsPhasePolynomial, TopCoordinatesSpec.iteratedPhaseDifference, Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.iInter fun h => ?_).inter (MeasurableSet.iInter fun i => ?_)
    · exact measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply h))
        ((measurable_id.add measurable_const).comp (measurable_fst.comp (measurable_pi_apply 0)))
    · have hm : Measurable (fun y : Path (BackgroundLetter b l) =>
          fun h => (y h).2.2 i / localFactors d (y h).1 i) := by
        apply Measurable.of_eval
        intro h
        have hh : Measurable (fun y : Path (BackgroundLetter b l) => y h) := measurable_pi_apply h
        have hs : Measurable (fun y : Path (BackgroundLetter b l) => (y h).2.2 i) :=
          (measurable_pi_apply i).comp ((measurable_snd.comp measurable_snd).comp hh)
        have hc : Measurable (fun y : Path (BackgroundLetter b l) => localFactors d (y h).1 i) :=
          (measurable_pi_apply i).comp ((measurable_localFactors d).comp (measurable_fst.comp hh))
        exact hs.div hc
      exact measurableSet_eq_fun ((measurable_difference.iterate _).comp hm) measurable_const
  change ∀ᵐ x ∂(jointLaw d : Measure (Sample s b l)), P (bg x)
  rw [← ae_map_iff hbg.aemeasurable hP]
  change ∀ᵐ y ∂((ShiftLimits.ProcessSpec.firstProcessMarginal (jointLaw d)) : Measure _), P y
  rw [firstMarginal, backgroundLaw_eq, ProbabilityMeasure.toMeasure_map,
    ae_map_iff (measurable_applySignal d).aemeasurable hP, ProbabilityMeasure.toMeasure_map]
  have hPa : MeasurableSet {y | P (applySignal d y)} := (measurable_applySignal d) hP
  apply (ae_map_iff (measurable_rawBackground d).aemeasurable hPa).2
  exact Eventually.of_forall fun x => by
    refine ⟨fun h => ?_, fun i => ?_⟩
    · have hzero : translate 0 x.1 = x.1 := by
        change x.1 + ((0 : ℤ) : ProfiniteInt) = x.1
        simp
      change translate h x.1 = translate h (translate 0 x.1)
      rw [hzero]
    · simpa [applySignal, rawBackground, VectorAmbiguitySpec.localFactors,
        div_eq_mul_inv, mul_left_comm] using model_polynomial d x i

private theorem iterated_shift (k : ℕ) (p : Path Circle) :
    iteratedPhaseDifference k (shift p) = shift (iteratedPhaseDifference k p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change unitPhaseDifference^[k + 1] (shift p) = shift (unitPhaseDifference^[k + 1] p)
    change unitPhaseDifference^[k] (shift p) = shift (unitPhaseDifference^[k] p) at ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rfl

private theorem top_shift (d : JointMaskedModelData s b l) (x : Sample s b l)
    (hx : ∀ i, IsPhasePolynomial (degrees d i) (polynomialPath d x i)) :
    topVector d (shift x) = topVector d x := by
  funext i
  change iteratedPhaseDifference (degrees d i) (shift (polynomialPath d x i)) 0 = _
  rw [iterated_shift]
  have hi := hx i
  change unitPhaseDifference^[degrees d i + 1] (polynomialPath d x i) = 1 at hi
  rw [Function.iterate_succ_apply'] at hi
  have h₀ := congrFun hi 0
  exact div_eq_one.mp h₀

private theorem measurable_minimum_joint (d : JointMaskedModelData s b l) (n : ℕ) :
    Measurable (fun x : (ProfiniteInt × Torus (b + l)) × ProfiniteInt =>
      minimumCost (cost d (Multiplicative.ofAdd x.1.1, x.1.2) n) x.2) := by
  classical
  let C := fun (x : (ProfiniteInt × Torus (b + l)) × ProfiniteInt)
      (q : LowerCoefficients (degrees d)) => cost d (Multiplicative.ofAdd x.1.1, x.1.2) n x.2 q
  obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq (LowerCoefficients (degrees d))
  exact (ComplexShiftLimits.measurableMinimum C seq hseq
    (fun x q => cost_nonneg d _ _ _ _) (fun q => by
      simp only [C, cost]
      refine Finset.measurable_sum _ fun j _ => ?_
      have hz : Measurable (fun x : (ProfiniteInt × Torus (b + l)) × ProfiniteInt => translate j.1 x.2) :=
        (measurable_id.add measurable_const).comp measurable_snd
      have hw : Measurable (fun x : (ProfiniteInt × Torus (b + l)) × ProfiniteInt =>
          translate j.1 (x.2 + x.1.1)) :=
        (measurable_id.add measurable_const).comp (measurable_snd.add (measurable_fst.comp measurable_fst))
      have hp : Continuous (fun t : Torus (b + l) => fun i => fixedTopPaths t q i j.1) := by
        apply continuous_pi
        intro i
        simp only [ApproximateSelectorSpec.fixedTopPaths, TopCoordinatesSpec.binomialPhase]
        refine continuous_finsetProd _ fun k _ => ?_
        apply Continuous.zpow _ _
        induction k using Fin.lastCases with
        | last => simpa only [Fin.lastCases_last] using
            (continuous_apply i : Continuous (fun t : Torus (b + l) => t i))
        | cast k => simpa only [Fin.lastCases_castSucc] using
            (continuous_const : Continuous (fun _ : Torus (b + l) => q i k))
      unfold discrepancy
      exact Measurable.ite ((measurable_active d j.2).preimage hz)
        (((measurable_subtype_coe.comp ((measurable_signal d j.2).comp hz)).sub
          (measurable_subtype_coe.comp (((measurable_signal d j.2).comp hw).mul
            (((continuous_character j.2).comp hp).measurable.comp
              (measurable_snd.comp measurable_fst))))).norm) measurable_const)
    (fun x => continuous_finsetSum _ fun j _ => disc_continuous d _ j _)).1


private theorem agreement_of_completed {Ω V Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Y] [CountablySeparated Y]
    (μ : Measure Ω) (π : Measure (Ω × Ω)) (v : Ω → V) (y : Ω → Y)
    (h₁ : π.map Prod.fst = μ) (h₂ : π.map Prod.snd = μ)
    (hv : ∀ᵐ p ∂π, v p.1 = v p.2)
    (hy : Measurable[EntropySpec.completedField μ (MeasurableSpace.comap v inferInstance)] y) :
    ∀ᵐ p ∂π, y p.1 = y p.2 := by
  obtain ⟨F, hF, hsep⟩ := measurable_injection_nat_bool_of_countablySeparated (α := Y)
  have hh (n : ℕ) : ∀ᵐ p ∂π, F (y p.1) n = F (y p.2) n := by
    have hm := ((measurable_pi_apply n).comp hF).comp hy
    obtain ⟨_, ⟨t, _, rfl⟩, ht⟩ := hm (MeasurableSet.singleton true)
    have ha := ae_of_ae_map measurable_fst.aemeasurable (h₁.symm ▸ ht)
    have hb := ae_of_ae_map measurable_snd.aemeasurable (h₂.symm ▸ ht)
    filter_upwards [ha, hb, hv] with p ha hb hv
    change (F (y p.1) n = true) = (v p.1 ∈ t) at ha
    change (F (y p.2) n = true) = (v p.2 ∈ t) at hb
    rw [hv] at ha
    exact Bool.eq_iff_iff.mpr (Iff.of_eq (ha.trans hb.symm))
  filter_upwards [ae_all_iff.mpr hh] with p hp
  exact hsep (funext hp)

private theorem kernel_agreement (d : JointMaskedModelData s b l) (hd : IsAdmissibleJointMaskedModel d)
    (π : Measure (Sample s b l × Sample s b l))
    (h₁ : π.map Prod.fst = (jointLaw d : Measure _))
    (h₂ : π.map Prod.snd = (jointLaw d : Measure _))
    (hv : ∀ᵐ p ∂π, observation p.1 = observation p.2) :
    ∀ᵐ p ∂π, kernelPath d p.1 = kernelPath d p.2 := by
  let μ : Measure (Sample s b l) := jointLaw d
  have hk : @Measurable _ _ (EntropySpec.kernelField μ (kernelPath d)) inferInstance
      (kernelPath d) := measurable_kernel μ (kernelPath d)
  obtain ⟨hr, -⟩ := MaskedKernel.recovery d hd
  change EntropySpec.kernelField μ (kernelPath d) =
    EntropySpec.remotePast μ (@observation s b l) at hr
  rw [hr] at hk
  have hs (I : Set ℤ) : EntropySpec.observedField μ (@observation s b l) I ≤
      EntropySpec.completedField μ (MeasurableSpace.comap (@observation s b l) inferInstance) := by
    intro t ht
    obtain ⟨w, ⟨u, hu, rfl⟩, he⟩ := ht
    let restrict : Path (Fin s → ℂ) → (I → Fin s → ℂ) := fun z i => z (i : ℤ)
    have hm : Measurable restrict :=
      Measurable.of_eval fun i => measurable_pi_apply (i : ℤ)
    exact ⟨_, ⟨restrict ⁻¹' u, hm hu, rfl⟩, he⟩
  have hKG : Measurable[EntropySpec.completedField μ
      (MeasurableSpace.comap (@observation s b l) inferInstance)] (kernelPath d) :=
    hk.mono ((iInf_le _ (1 : ShiftSpec.Positive)).trans (hs _)) le_rfl
  let C := generateSetAlgebra (countableGeneratingSet (Fin s → ℂ))
  have hC : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hgen : generateFrom C = (inferInstance : MeasurableSpace (Fin s → ℂ)) :=
    generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet
  let : Countable C := hC.to_subtype
  have hEval (h : ℤ) (B : C) :
      ∀ᵐ p ∂π, (kernelPath d p.1 h : Measure (Fin s → ℂ)) B =
        (kernelPath d p.2 h : Measure (Fin s → ℂ)) B := by
    have hB : MeasurableSet (B : Set (Fin s → ℂ)) :=
      hgen.le _ (measurableSet_generateFrom B.prop)
    exact agreement_of_completed μ π observation _ h₁ h₂ hv
      (@measurable_probEval _ _ (EntropySpec.completedField μ
        (MeasurableSpace.comap (@observation s b l) inferInstance)) _ _
        ((measurable_pi_apply h).comp hKG) _ hB)
  filter_upwards [ae_all_iff.mpr fun h => ae_all_iff.mpr (hEval h)] with p hp
  funext h
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_generate_finite C hgen.symm
    (fun _ ht _ hu _ => isSetAlgebra_generateSetAlgebra.inter_mem ht hu)
    (fun B hB => hp h ⟨B, hB⟩) (by simp)

open private measurable_observation from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedKernel
open private measurableLetterPhase from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointMasked
open private character_of_agree character_lift from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskedKernel

attribute [local irreducible] JointMaskedSpec.jointMaskedMultiplier

private theorem measurable_site_observation (d : JointMaskedModelData s b l) (a : BackgroundLetter b l) :
    Measurable (siteObservation d a) := by
  have hh : Measurable (fun x : BackgroundLetter b l × JointMaskedSiteNoise d =>
      siteObservation d x.1 x.2) := measurable_observation d
  exact hh.comp (measurable_prodMk_left (x := a))

private theorem letter_radii (d : JointMaskedModelData s b l) (a : BackgroundLetter b l) :
    ∀ᵐ w ∂(siteLaw d a : Measure (Fin s → ℂ)), ∀ j, ‖w j‖ = jointMaskedRadius d a.1 j := by
  have hobs := measurable_site_observation d a
  rw [siteLaw, ProbabilityMeasure.toMeasure_map, ae_map_iff hobs.aemeasurable]
  · exact Eventually.of_forall fun g j => ComplexShiftLimits.jointMaskedLetterRadius d _ _ j
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (measurable_pi_apply j).norm measurable_const

private theorem letter_fourier (d : JointMaskedModelData s b l) (a : BackgroundLetter b l)
    (u : ExponentVector (b + l)) (hv : SupportedOn (jointMaskedLive d a.1)
      (latticeRowMap d.phase.basis u)) :
    torusFourierMoment ((siteLaw d a).map (fun (w : Fin s → ℂ) j => unitPart (w j)))
        (latticeRowMap d.phase.basis u) =
      (torusCharacter (latticeRowMap d.phase.basis u) (jointMaskedPhase d a.1) : ℂ) *
      (torusCharacter u a.2.2 : ℂ) * torusFourierMoment (JointModelSpec.jointNoiseLaw d.phase) u := by
  classical
  let v := latticeRowMap d.phase.basis u
  let Y (g : JointMaskedSiteNoise d) :=
    LatticeKernelSpec.torusSection d.phase.basis (a.2.2 * g.1) * (g.2 : Torus s)
  have hobs := measurable_site_observation d a
  have hm : Continuous (fun y : Torus s => (torusCharacter v y : ℂ)) :=
    continuous_subtype_val.comp (continuous_character v)
  have hphase (g : JointMaskedSiteNoise d) :
      torusCharacter v (fun j => unitPart (siteObservation d a g j)) =
        torusCharacter v (jointMaskedPhase d a.1 * Y g) := by
    apply character_of_agree
    intro j
    by_cases hj : j ∈ jointMaskedLive d a.1
    · exact Or.inr ⟨rfl, (ComplexShiftLimits.jointMaskedLetterPhase d a.1 (Y g) j).trans (ite_eq_left hj)⟩
    · exact Or.inl ⟨hv j hj, hv j hj⟩
  let phase : (Fin s → ℂ) → Torus s := fun w j => unitPart (w j)
  have hphm : Measurable phase := measurableLetterPhase
  change (∫ w, (torusCharacter v w : ℂ) ∂
    (((siteLaw d a).map phase) : Measure (Torus s))) = _
  rw [ProbabilityMeasure.toMeasure_map, integral_map hphm.aemeasurable hm.aestronglyMeasurable]
  change (∫ w, (torusCharacter v (phase w) : ℂ) ∂(siteLaw d a : Measure (Fin s → ℂ))) = _
  rw [siteLaw, ProbabilityMeasure.toMeasure_map]
  have hs := integral_map (μ := (jointMaskedSiteNoiseLaw d : Measure (JointMaskedSiteNoise d)))
    hobs.aemeasurable (hm.measurable.comp hphm).aestronglyMeasurable
  refine hs.trans ?_
  change (∫ g, (torusCharacter v (fun j => unitPart (siteObservation d a g j)) : ℂ)
    ∂(jointMaskedSiteNoiseLaw d : Measure (JointMaskedSiteNoise d))) = _
  simp_rw [hphase, char_mul v, Circle.coe_mul, integral_const_mul]
  simp_rw [Y, v, character_lift, char_mul u, Circle.coe_mul, integral_const_mul]
  have hfst : MeasurePreserving (Prod.fst : JointMaskedSiteNoise d → Torus (b + l))
      (jointMaskedSiteNoiseLaw d : Measure _)
      (JointModelSpec.jointNoiseLaw d.phase : Measure _) :=
    measurePreserving_fst
      (μ := (JointModelSpec.jointNoiseLaw d.phase : Measure (Torus (b + l))))
      (ν := (LatticeKernelSpec.torusKernelHaar d.phase.basis : Measure (LatticeSpec.torusKernel d.phase.basis)))
  rw [← mul_assoc]
  congr 1
  have hi := integral_map (μ := (jointMaskedSiteNoiseLaw d : Measure (JointMaskedSiteNoise d)))
    hfst.measurable.aemeasurable
    (continuous_subtype_val.comp (continuous_character u)).aestronglyMeasurable
  rw [hfst.map_eq] at hi
  exact hi.symm

private theorem equal_letter_radii (d : JointMaskedModelData s b l) {a c : BackgroundLetter b l}
    (he : siteLaw d a = siteLaw d c) : ∀ j, jointMaskedRadius d a.1 j = jointMaskedRadius d c.1 j := by
  have ha := letter_radii d a
  rw [he] at ha
  exact ((ha.and (letter_radii d c)).mono fun w ⟨ha, hc⟩ j => (ha j).symm.trans (hc j)).exists.elim (fun _ h => h)

private theorem equal_letter_signal (d : JointMaskedModelData s b l)
    {a c : BackgroundLetter b l} (he : siteLaw d a = siteLaw d c) (u : ExponentVector (b+l))
    (hu : active d a.1 u) :
    torusCharacter (latticeRowMap d.phase.basis u) (jointMaskedPhase d a.1) *
        torusCharacter u a.2.2 =
      torusCharacter (latticeRowMap d.phase.basis u) (jointMaskedPhase d c.1) *
        torusCharacter u c.2.2 := by
  have hs₁ : SupportedOn (jointMaskedLive d a.1) (latticeRowMap d.phase.basis u) :=
    fun j hj => by by_contra hn; exact hj (hu.2 j hn)
  have hs₂ : SupportedOn (jointMaskedLive d c.1) (latticeRowMap d.phase.basis u) :=
    fun j hj => hs₁ j (fun hl => hj (show 0 < jointMaskedRadius d c.1 j from
      equal_letter_radii d he j ▸ hl))
  have ha := letter_fourier d a u hs₁
  rw [he, letter_fourier d c u hs₂] at ha
  apply Circle.coe_injective
  simp only [Circle.coe_mul]
  exact mul_right_cancel₀ hu.1 ha.symm

private theorem signal_decompose (d : JointMaskedModelData s b l) (x : Sample s b l)
    (h : ℤ) (u : ExponentVector (b + l)) :
    torusCharacter (latticeRowMap d.phase.basis u) (jointMaskedPhase d (x h).1.1) *
      torusCharacter u (x h).1.2.2 =
        signal d u (x h).1.1 * torusCharacter u (fun i => polynomialPath d x i h) := by
  have he : (x h).1.2.2 = localFactors d (x h).1.1 * (fun i => polynomialPath d x i h) := by
    funext i
    change _ = localFactors d (x h).1.1 i * ((x h).1.2.2 i / localFactors d (x h).1.1 i)
    simp [div_eq_mul_inv]
  rw [he, char_mul, ← mul_assoc]
  rfl

private theorem polynomial_ratio (d : JointMaskedModelData s b l) (x y : Sample s b l)
    (hx : ∀ i, IsPhasePolynomial (degrees d i) (polynomialPath d x i))
    (hy : ∀ i, IsPhasePolynomial (degrees d i) (polynomialPath d y i))
    (i : Fin (b + l)) :
    (polynomialPath d y i / polynomialPath d x i) ∈
      phasePolynomialFiber (degrees d i) ((topVector d y / topVector d x) i) := by
  have hp (z : Sample s b l) (hz : IsPhasePolynomial (degrees d i) (polynomialPath d z i)) :
      polynomialPath d z i ∈ phasePolynomialFiber (degrees d i) (topVector d z i) :=
    (phasePolynomialFiberIff _ _ _).2 ⟨hz, rfl⟩
  simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
    fiber_mul (hp y (hy i)) (fiber_inv (hp x (hx i)))

private theorem pointwise_compare (d : JointMaskedModelData s b l) (x y : Sample s b l)
    (hx : ∀ h, (x h).1.1 = translate h (VectorObservableSpec.residue x))
    (hy : ∀ h, (y h).1.1 = translate h (VectorObservableSpec.residue y))
    (hpx : ∀ i, IsPhasePolynomial (degrees d i) (polynomialPath d x i))
    (hpy : ∀ i, IsPhasePolynomial (degrees d i) (polynomialPath d y i))
    (he : kernelPath d x = kernelPath d y) :
    (∀ j, jointMaskedRadius d (VectorObservableSpec.residue x) j =
      jointMaskedRadius d (VectorObservableSpec.residue x + (VectorObservableSpec.residue y - VectorObservableSpec.residue x)) j) ∧
    (∀ n, minimumCost (cost d (displacementAndRatio d (x,y)) n) (VectorObservableSpec.residue x) = 0) := by
  have hyx : VectorObservableSpec.residue x + (VectorObservableSpec.residue y - VectorObservableSpec.residue x) = VectorObservableSpec.residue y := by abel
  constructor
  · rw [hyx]
    exact equal_letter_radii d (congrFun he 0)
  · let Q : Fin (b + l) → Path Circle := fun i => polynomialPath d y i / polynomialPath d x i
    obtain ⟨q, hq⟩ := (fixedTopPathsRange (degrees d) (topVector d y / topVector d x) Q).2
      (polynomial_ratio d x y hpx hpy)
    intro n
    apply le_antisymm _ (minimum_nonneg d _ _ _)
    refine (minimum_le d _ _ _ q).trans_eq ?_
    change (∑ j ∈ window (b + l) n, discrepancy d
      (displacementAndRatio d (x,y)).1.toAdd j (VectorObservableSpec.residue x)
      (fixedTopPaths (displacementAndRatio d (x,y)).2 q)) = 0
    apply Finset.sum_eq_zero
    intro j _
    change discrepancy d (displacementAndRatio d (x,y)).1.toAdd j
      (VectorObservableSpec.residue x)
      (ApproximateSelectorSpec.fixedTopPaths (topVector d y / topVector d x) q) = 0
    rw [hq]
    apply (disc_zero_iff d _ j _ _).2
    intro hu
    change signal d j.2 (translate j.1 (VectorObservableSpec.residue x)) =
      signal d j.2 (translate j.1 (VectorObservableSpec.residue x + (VectorObservableSpec.residue y - VectorObservableSpec.residue x))) *
        torusCharacter j.2 (fun i => Q i j.1)
    rw [hyx, ← hx j.1, ← hy j.1]
    have hh := equal_letter_signal d (congrFun he j.1) j.2 (by rwa [hx j.1])
    rw [signal_decompose, signal_decompose] at hh
    have hc : torusCharacter j.2 (fun i => Q i j.1) *
        torusCharacter j.2 (fun i => polynomialPath d x i j.1) =
          torusCharacter j.2 (fun i => polynomialPath d y i j.1) := by
      rw [← char_mul]
      congr 1
      funext i
      change (polynomialPath d y i j.1 / polynomialPath d x i j.1) *
        polynomialPath d x i j.1 = polynomialPath d y i j.1
      exact div_mul_cancel _ _
    apply mul_right_cancel (b := torusCharacter j.2 (fun i => polynomialPath d x i j.1))
    rwa [mul_assoc, hc]

theorem stationaryCouplingAdmissible : stationaryCouplingAdmissibleStatement := by
  intro s b l d hd π hπ h₁ h₂ hT hword
  let a : Sample s b l × Sample s b l → ProfiniteInt := fun x => VectorObservableSpec.residue x.2 - VectorObservableSpec.residue x.1
  let t : Sample s b l × Sample s b l → Torus (b + l) := fun x => topVector d x.2 / topVector d x.1
  let p := fun x => (a x, t x)
  let F := fun x => (p x, VectorObservableSpec.residue x.1)
  have ht : Measurable t := ((measurable_top d).comp measurable_snd).div
    ((measurable_top d).comp measurable_fst)
  have hF : Measurable F :=
    (((measurable_residue.comp measurable_snd).sub (measurable_residue.comp measurable_fst)).prodMk ht).prodMk
      (measurable_residue.comp measurable_fst)
  have g₁ := ae_of_ae_map measurable_fst.aemeasurable (h₁.symm ▸ sample_geometry d)
  have g₂ := ae_of_ae_map measurable_snd.aemeasurable (h₂.symm ▸ sample_geometry d)
  have hstep₁ : ∀ᵐ x ∂π, VectorObservableSpec.residue (shift x.1) = translate 1 (VectorObservableSpec.residue x.1) :=
    g₁.mono fun x hx => hx.1 1
  have hstep₂ : ∀ᵐ x ∂π, VectorObservableSpec.residue (shift x.2) = translate 1 (VectorObservableSpec.residue x.2) :=
    g₂.mono fun x hx => hx.1 1
  have hinv : ∀ᵐ x ∂π, t (Prod.map shift shift x) = t x := by
    filter_upwards [g₁, g₂] with x h₁ h₂
    change topVector d (shift x.2) / topVector d (shift x.1) = _
    rw [top_shift d _ h₁.2, top_shift d _ h₂.2]

  have hprod : π.map F = (π.map p).prod residueHaar := by
    have hh := HaarDisplacement.displacementConditionalHaar π (Prod.map shift shift)
      (VectorObservableSpec.residue ∘ Prod.fst) (VectorObservableSpec.residue ∘ Prod.snd) t hT
      (measurable_residue.comp measurable_fst).aemeasurable
      (measurable_residue.comp measurable_snd).aemeasurable ht.aemeasurable
      hstep₁ hstep₂ hinv
    change π.map p ⊗ₘ Kernel.const _ residueHaar = π.map F at hh
    let : IsProbabilityMeasure (π.map p) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp hF).aemeasurable).2 hπ
    rw [Measure.compProd_const] at hh
    exact hh.symm
  have hall : ∀ᵐ x ∂π,
      (∀ j, jointMaskedRadius d (VectorObservableSpec.residue x.1) j = jointMaskedRadius d (VectorObservableSpec.residue x.1 + a x) j) ∧
      (∀ n, minimumCost (cost d (displacementAndRatio d x) n) (VectorObservableSpec.residue x.1) = 0) := by
    filter_upwards [g₁, g₂, kernel_agreement d hd π h₁ h₂ hword] with x hx hy he
    exact pointwise_compare d x.1 x.2 hx.1 hy.1 hx.2 hy.2 he
  let good : (ProfiniteInt × Torus (b+l)) × ProfiniteInt → Prop := fun x =>
    (∀ j, jointMaskedRadius d x.2 j = jointMaskedRadius d (x.2 + x.1.1) j) ∧
    (∀ n, minimumCost (cost d (Multiplicative.ofAdd x.1.1, x.1.2) n) x.2 = 0)
  have hgood : MeasurableSet {x | good x} := by
    simp only [good, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun j => measurableSet_eq_fun
      ((measurable_radius d j).comp measurable_snd)
      ((measurable_radius d j).comp (measurable_snd.add (measurable_fst.comp measurable_fst)))).inter
        (MeasurableSet.iInter fun n => measurableSet_eq_fun (measurable_minimum_joint d n) measurable_const)
  have hgoodAE := (ae_map_iff hF.aemeasurable hgood).2 hall
  rw [hprod] at hgoodAE
  have ha : ∀ᵐ v ∂π.map p, admissible d (Multiplicative.ofAdd v.1, v.2) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hgoodAE] with v hv
    refine (VectorAmbiguity.finiteCostTest d _).2 ⟨hv.mono fun _ h => h.1, fun n => ?_⟩
    exact (integral_congr_ae (hv.mono fun _ h => h.2 n)).trans (integral_zero _ _)
  exact ae_of_ae_map (measurable_fst.comp hF).aemeasurable ha

private theorem ambiguity_group_eq (d : JointMaskedModelData s b l) (hd : IsAdmissibleJointMaskedModel d) :
    (ambiguityGroup d : Set (Torus (b + l))) = ambiguity d := by
  obtain ⟨H, hH⟩ := VectorAmbiguity.admissibleSubgroup d
  let E := H.map (MonoidHom.snd (Multiplicative ProfiniteInt) (Torus (b + l)))
  have he : (E : Set (Torus (b + l))) = ambiguity d := by
    change Prod.snd '' (H : Set (Pair (b + l))) = _
    rw [hH]
    rfl
  have hc : IsClosed (E : Set (Torus (b + l))) := by
    rw [he]
    exact (VectorFinite.finiteAmbiguity d hd).isClosed
  change ↑((Subgroup.closure (ambiguity d)).topologicalClosure) = ambiguity d
  rw [← he, Subgroup.closure_eq, Subgroup.topologicalClosure_coe, hc.closure_eq]

theorem observableQuotient : observableQuotientStatement := by
  intro s b l d hd
  let μ : Measure (Sample s b l) := jointLaw d
  let : StandardBorelSpace (BackgroundLetter b l × (Fin s → ℂ)) :=
    @StandardBorelSpace.prod _ _ _ _ (inferInstanceAs (StandardBorelSpace (BackgroundLetter b l))) inferInstance
  let : StandardBorelSpace (Sample s b l) :=
    StandardBorelSpace.pi_countable (ι := ℤ) (α := fun _ => BackgroundLetter b l × (Fin s → ℂ))
  let : StandardBorelSpace (Path (Fin s → ℂ)) :=
    StandardBorelSpace.pi_countable (ι := ℤ) (α := fun _ => Fin s → ℂ)
  let X := @observation s b l
  let S : Path (Fin s → ℂ) → Path (Fin s → ℂ) := shift
  let S_inv : Path (Fin s → ℂ) → Path (Fin s → ℂ) := fun x h => x (h - 1)
  have hx : Measurable X := measurable_word
  have hT : MeasurePreserving shift μ μ :=
    (ShiftLimits.stationary_iff_measurePreserving _).1 (joint_stationary d)
  have hS : MeasurePreserving S (μ.map X) (μ.map X) :=
    (hx.measurePreserving μ).of_semiconj hT (fun _ => rfl) ShiftLimits.measurable_shift
  have hSi : Measurable S_inv := Measurable.of_eval fun h => measurable_pi_apply (h - 1)
  have hinv : S_inv ∘ S =ᵐ[μ.map X] id := Eventually.of_forall fun x => by
    funext h
    change x (h - 1 + 1) = x h
    rw [sub_add_cancel]
  have heq : X ∘ shift =ᵐ[μ] S ∘ X := EventuallyEq.rfl
  obtain ⟨κ, η, hκ, hη, hk, hn, hπ, hstat⟩ := StationaryCoupling.stationaryCoupling
    μ μ X X shift shift S S_inv hx.aemeasurable hx.aemeasurable rfl hT hT hS hSi hinv heq heq
  let π := StationaryCoupling.Specs.relativeProduct (μ.map X) κ η
  obtain ⟨hp, hfst, hsnd, hword, -⟩ := hπ
  have hAdm := @stationaryCouplingAdmissible s b l d hd π hp hfst hsnd hstat hword
  have he := ambiguity_group_eq d hd
  refine ⟨he, ?_⟩
  have htop : Measurable (quotientTop d) :=
    QuotientGroup.continuous_mk.measurable.comp (measurable_top d)
  have hclosed : IsClosed (ambiguityGroup d : Set (Torus (b + l))) :=
    Subgroup.isClosed_topologicalClosure _
  let : IsClosed (ambiguityGroup d : Set (Torus (b + l))) := hclosed
  let : MetricSpace (TopQuotient d) := TopologicalSpace.metrizableSpaceMetric _
  have hagree : ∀ᵐ x ∂π, quotientTop d x.1 = quotientTop d x.2 := by
    filter_upwards [hAdm] with x hx
    symm
    apply QuotientGroup.eq_iff_div_mem.mpr
    change (displacementAndRatio d x).2 ∈ (ambiguityGroup d : Set (Torus (b + l)))
    rw [he]
    exact ⟨displacementAndRatio d x, hx, rfl⟩
  have hsame : κ =ᵐ[μ.map X] η :=
    Kernel.ae_eq_of_compProd_eq (hk.trans hn.symm)
  have hπeq : StationaryCoupling.Specs.relativeProduct (μ.map X) κ κ = π := by
    apply Measure.comp_congr
    filter_upwards [hsame] with x hx
    simp only [Kernel.prod_apply, hx]
  exact StationaryCoupling.observableFactorization μ X (quotientTop d) κ
    hx.aemeasurable htop.aemeasurable hk (hπeq.symm ▸ hagree)

end
end ComplexShiftLimits.VectorObservable
