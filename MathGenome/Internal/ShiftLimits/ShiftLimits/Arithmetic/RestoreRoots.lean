import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.ArithmeticBase
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.RestoreRoots
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.JointPower
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.FactorMoments
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.IidJoining
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ShiftEntropy
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.TorusTests
import Mathlib.MeasureTheory.Group.Integral

import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ArithmeticBase
open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits

open RestoreRootsSpec
open private circlePrimitiveRoot from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.Lifting

noncomputable section

private theorem fourierMoment_haar_of_ne_zero {a : ℤ} (ha : a ≠ 0) :
    fourierMoment circleHaar a = 0 := by
  let r : ℕ+ := ⟨a.natAbs + 1, Nat.succ_pos _⟩
  let ω : Circle := Circle.exp (2 * Real.pi / (r : ℕ))
  have hprim : IsPrimitiveRoot (ω : ℂ) (r : ℕ) := circlePrimitiveRoot r
  have hω : (ω : ℂ) ^ a ≠ 1 := by
    intro h
    have hd : ((r : ℕ) : ℤ) ∣ a := (hprim.zpow_eq_one_iff_dvd a).mp h
    have hd' : a.natAbs + 1 ∣ a.natAbs := by
      change (r : ℕ) ∣ a.natAbs
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
    exact (Nat.not_succ_le_self _) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd')
  change (∫ z : Circle, (z : ℂ) ^ a ∂OrdinaryV89.AffineRecords.circleLaw) = 0
  let μ := OrdinaryV89.AffineRecords.circleLaw
  let : Measure.IsMulLeftInvariant μ := by
    unfold μ OrdinaryV89.AffineRecords.circleLaw
    infer_instance
  change (∫ z : Circle, (z : ℂ) ^ a ∂μ) = 0
  have h := integral_mul_left_eq_self (μ := μ) (fun z : Circle => (z : ℂ) ^ a) ω
  simp only [Circle.coe_mul, mul_zpow, integral_const_mul] at h
  by_contra hzero
  exact hω ((mul_eq_right₀ hzero).mp h)

private theorem processMoment_filter_ne_zero (X : ProcessLaw Circle) (H : Finset ℤ)
    (a : ℤ → ℤ) :
    processMoment X (H.filter fun i => a i ≠ 0) a = processMoment X H a := by
  unfold processMoment MomentsSpec.processMoment MomentsSpec.circleMonomial
  congr 1
  funext x
  apply Finset.prod_filter_of_ne
  intro i _ hi hz
  exact hi (by simp [hz])

private theorem surviving_exponents {f : Phase} {N : ℕ → ℕ+} (inv : MomentInverseCondition)
    (data : PowerData f N) (s : ℕ → ℕ) (hs : StrictMono s) (X : ProcessLaw Circle)
    (hX : IsShiftLimitAlong (fun _ => f.circleExtend) (selectedCutoffs data ∘ s) X)
    (H : Finset ℤ) (a : ℤ → ℤ) (hM : processMoment X H a ≠ 0)
    {i : ℤ} (hi : i ∈ H) (hai : a i ≠ 0) :
    0 < selectedPower data ∧ ((selectedPower data : ℕ) : ℤ) ∣ a i := by
  let K := H.filter fun j => a j ≠ 0
  have hK : ∀ j ∈ K, a j ≠ 0 := fun j hj => (Finset.mem_filter.mp hj).2
  have hMK : processMoment X K a ≠ 0 := by
    rwa [processMoment_filter_ne_zero]
  exact selectedPower_dvd_of_uniform data (a i) s hs hai
    (inv f _ X hX K a hK hMK i (Finset.mem_filter.mpr ⟨hi, hai⟩))

private theorem noPower_eq_iid {f : Phase} {N : ℕ → ℕ+} (inv : MomentInverseCondition)
    (hnone : ∀ r : ℕ+, ¬ AdmissiblePower f N r) (s : ℕ → ℕ) (hs : StrictMono s)
    (X : ProcessLaw Circle)
    (hX : IsShiftLimitAlong (fun _ => f.circleExtend) (N ∘ s) X) :
    X = iid circleHaar := by
  apply (processLaw_eq_iid_iff_moments X circleHaar).2
  intro H a
  by_cases hz : ∀ i ∈ H, a i = 0
  · have hprod : ∀ x : Path Circle, circleMonomial H a x = 1 := fun x =>
      Finset.prod_eq_one fun i hi => by rw [hz i hi, zpow_zero]
    simp [processMoment, MomentsSpec.processMoment, hprod, Finset.prod_eq_one fun i hi =>
      show fourierMoment circleHaar (a i) = 1 by rw [hz i hi, fourierMoment_zero]]
  · push Not at hz
    obtain ⟨i, hi, hai⟩ := hz
    rw [Finset.prod_eq_zero (f := fun j => fourierMoment circleHaar (a j)) hi
      (fourierMoment_haar_of_ne_zero hai)]
    by_contra hM
    exact (Nat.lt_irrefl 0)
      (surviving_exponents inv (.noPower hnone) s hs X hX H a hM hi hai).1

private theorem iid_noise_representation (ν : ProbabilityMeasure Circle) :
    ∃ Y : ProcessLaw Circle, IsNoiseRepresentation (iid ν) Y ν := by
  let x : Path Circle := fun _ => 1
  let Y : ProcessLaw Circle := ⟨Measure.dirac x, inferInstance⟩
  have hstat : Stationary Y := by
    apply Subtype.ext
    change (Measure.dirac x).map shift = Measure.dirac x
    rw [Measure.map_dirac' measurable_shift]
    rfl
  refine ⟨Y, hstat, processEntropyPeriodic Y hstat 1 ?_, ?_⟩
  · change ∀ᵐ y ∂Measure.dirac x, Function.Periodic y (1 : ℤ)
    simp only [ae_dirac_eq, eventually_pure]
    exact fun _ => rfl
  · apply (processLaw_eq_iff_moments _ _).2
    intro H a
    rw [processMoment_iid, processMoment_representedLaw]
    have hone : processMoment Y H a = 1 := by
      change (∫ z, circleMonomial H a z ∂Measure.dirac x) = 1
      rw [integral_dirac]
      simp [circleMonomial, MomentsSpec.circleMonomial, x]
    rw [hone, one_mul]

private theorem probability_map_comp {E F G : Type*}
    [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G]
    (μ : ProbabilityMeasure E) {u : E → F} {v : F → G}
    (hu : Measurable u) (hv : Measurable v) :
    (μ.map u).map v = μ.map (v ∘ u) := by
  apply Subtype.ext
  exact Measure.map_map hv hu

private theorem stationary_marginal {μ : JointLaw (fun _ : Fin 3 => Circle)}
    (hμ : Stationary μ) (i : Fin 3) : Stationary (processMarginal i μ) :=
  stationary_symbolCoding hμ (measurable_pi_apply i)

private theorem joint_background_residual_product
    (μ : JointLaw (fun _ : Fin 3 => Circle)) (hμ : Stationary μ)
    (hA : processEntropy (processMarginal 1 μ) = 0)
    (hG : processMarginal 2 μ = iid (marginal 0 (processMarginal 2 μ))) :
    (μ : Measure (JointPath (fun _ : Fin 3 => Circle))).map
      (fun x => (componentPath (2 : Fin 3) x, componentPath (1 : Fin 3) x)) =
      (processMarginal 2 μ : Measure (Path Circle)).prod
        (processMarginal 1 μ : Measure (Path Circle)) := by
  let q : (Fin 3 → Circle) → Circle × Circle := fun v => (v 2, v 1)
  have hq : Measurable q := (measurable_pi_apply 2).prodMk (measurable_pi_apply 1)
  let μ' := μ.map (symbolCoding q)
  have hfirst : firstProcessMarginal μ' = processMarginal 2 μ :=
    probability_map_comp μ (measurable_symbolCoding hq)
      (measurable_symbolCoding measurable_fst)
  have hsecond : secondProcessMarginal μ' = processMarginal 1 μ :=
    probability_map_comp μ (measurable_symbolCoding hq)
      (measurable_symbolCoding measurable_snd)
  have hjoin : IsStationaryJoining₂ μ' (iid (marginal 0 (processMarginal 2 μ)))
      (processMarginal 1 μ) :=
    ⟨stationary_symbolCoding hμ hq, hfirst.trans hG, hsecond⟩
  have heq := iidZeroEntropyJoining μ' _ _ hjoin hA
  rw [← congrArg (fun P : ProcessLaw Circle => (P : Measure (Path Circle))) hG] at heq
  change ((μ : Measure _).map (symbolCoding q)).map
    (fun x => (symbolCoding Prod.fst x, symbolCoding Prod.snd x)) = _ at heq
  rw [Measure.map_map ((measurable_symbolCoding measurable_fst).prodMk
    (measurable_symbolCoding measurable_snd)) (measurable_symbolCoding hq)] at heq
  exact heq

private theorem signed_power_of_divides (r : ℕ+) {a : ℤ} (ha : (r : ℤ) ∣ a)
    (z : Circle) :
    (z : ℂ) ^ a = (↑(z ^ (r : ℕ)) : ℂ) ^ (a / (r : ℤ)) := by
  rw [Circle.coe_pow, ← zpow_natCast, ← zpow_mul, Int.mul_ediv_cancel_of_dvd ha]

private theorem processMoment_map {E : Type*} [MeasurableSpace E]
    (μ : ProbabilityMeasure E) {g : E → Path Circle} (hg : Measurable g)
    (H : Finset ℤ) (a : ℤ → ℤ) :
    processMoment (μ.map g) H a = ∫ x, circleMonomial H a (g x) ∂(μ : Measure E) := by
  change (∫ x, circleMonomial H a x ∂(μ.map g : Measure _)) = _
  rw [ProbabilityMeasure.toMeasure_map μ,
    integral_map hg.aemeasurable (continuous_circleMonomial H a).aestronglyMeasurable]

private theorem positive_moments (r : ℕ+) (μ : JointLaw (fun _ : Fin 3 => Circle))
    (hpow : ∀ᵐ x ∂(μ : Measure (JointPath (fun _ : Fin 3 => Circle))), ∀ i : ℤ, x i 0 ^ (r : ℕ) = x i 1 * x i 2)
    (hprod : (μ : Measure (JointPath (fun _ : Fin 3 => Circle))).map
      (fun x => (componentPath (2 : Fin 3) x, componentPath (1 : Fin 3) x)) =
      (processMarginal 2 μ : Measure (Path Circle)).prod
        (processMarginal 1 μ : Measure (Path Circle)))
    (hG : processMarginal 2 μ = iid (marginal 0 (processMarginal 2 μ)))
    (H : Finset ℤ) (a : ℤ → ℤ) (ha : ∀ i ∈ H, (r : ℤ) ∣ a i) :
    processMoment (processMarginal 0 μ) H a =
      processMoment ((processMarginal 1 μ).map (symbolCoding (rootSection r))) H a *
        ∏ i ∈ H, fourierMoment (liftLaw r (marginal 0 (processMarginal 2 μ))) (a i) := by
  let b (i : ℤ) := a i / (r : ℤ)
  let A := processMarginal 1 μ
  let G := processMarginal 2 μ
  let c := circleMonomial H b
  have hroot : processMoment (A.map (symbolCoding (rootSection r))) H a =
      processMoment A H b := by
    rw [processMoment_map _ (measurable_symbolCoding (measurable_rootSection r))]
    apply integral_congr_ae
    filter_upwards [] with x
    apply Finset.prod_congr rfl
    intro i hi
    exact (signed_power_of_divides r (ha i hi) (rootSection r (x i))).trans (by
      rw [rootSection_pow])
  have hlift : ∀ i ∈ H,
      fourierMoment (liftLaw r (marginal 0 G)) (a i) = fourierMoment (marginal 0 G) (b i) :=
    fun i hi => (fourierMoment_liftLaw _ _ _).trans (ite_eq_left (ha i hi))
  rw [hroot, Finset.prod_congr rfl hlift, ← processMoment_iid, ← hG, mul_comm]
  rw [processMarginal, ProcessSpec.processMarginal, processMoment_map _ (measurable_componentPath 0)]
  have hpair : Measurable
      (fun x : JointPath (fun _ : Fin 3 => Circle) => (componentPath (2 : Fin 3) x, componentPath (1 : Fin 3) x)) :=
    (measurable_componentPath 2).prodMk (measurable_componentPath 1)
  calc
    _ = ∫ x : JointPath (fun _ : Fin 3 => Circle),
        c (componentPath (2 : Fin 3) x) * c (componentPath (1 : Fin 3) x) ∂(μ : Measure _) := by
      apply integral_congr_ae
      filter_upwards [hpow] with x hx
      change (∏ i ∈ H, (x i 0 : ℂ) ^ a i) =
        (∏ i ∈ H, (x i 2 : ℂ) ^ b i) * ∏ i ∈ H, (x i 1 : ℂ) ^ b i
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      rw [signed_power_of_divides r (ha i hi), hx i, Circle.coe_mul, mul_zpow, mul_comm]
    _ = ∫ p : Path Circle × Path Circle, c p.1 * c p.2
        ∂((G : Measure (Path Circle)).prod (A : Measure (Path Circle))) := by
      rw [← hprod]
      have hc : Continuous (fun p : Path Circle × Path Circle => c p.1 * c p.2) :=
        ((continuous_circleMonomial H b).comp continuous_fst).mul
          ((continuous_circleMonomial H b).comp continuous_snd)
      exact (integral_map hpair.aemeasurable hc.aestronglyMeasurable).symm
    _ = _ := integral_prod_mul _ _

theorem restoreRoots_conditional (base : ArithmeticBaseSpec.arithmeticBaseStatement) :
    restoreRootsStatement := by
  intro inv rows f N data s X ν hN hs hX hν
  cases data with
  | noPower hn =>
    have hν' : circleHaar = ν := tendsto_nhds_unique tendsto_const_nhds hν
    have h' := noPower_eq_iid inv hn s hs X hX
    refine ⟨?_, fun _ => h'⟩
    rw [h', ← hν']
    exact iid_noise_representation _
  | positive d =>
    obtain ⟨t, μ, ht, hμ, hkeepX, hkeepν⟩ := exists_jointPower_subsequence d s hs hN
    have hprojX : processMarginal 0 μ = X := hkeepX 0 X hX
    have hprojν : liftLaw d.power (marginal 0 (processMarginal 2 μ)) = ν := hkeepν ν hν
    let u := s ∘ t
    have hu : StrictMono u := hs.comp ht
    obtain ⟨hstat, hproj, hpow, _⟩ := jointPowerLimit d u μ hμ
    obtain ⟨hrow, hent⟩ := base hN d
    have hA := hent u (processMarginal 1 μ) hu (hproj 1)
    have hg := hrow.2.2.1
    obtain ⟨C, hC⟩ := hrow.2.2.2
    have hG := rows (fun j => powerResidual d (u j)) (selectedCutoffs (.positive d) ∘ u)
      (processMarginal 2 μ) (fun p hp => (hg p hp).comp hu.tendsto_atTop)
      ⟨C, fun j => hC (u j)⟩ (hproj 2)
    have hprod := joint_background_residual_product μ hstat hA hG
    let Y := (processMarginal 1 μ).map (symbolCoding (rootSection d.power))
    have hstatA := stationary_marginal hstat 1
    have hstatY : Stationary Y := stationary_symbolCoding hstatA (measurable_rootSection _)
    have hzero : processEntropy Y = 0 := by
      have hle := processEntropyFactorLe (processMarginal 1 μ) hstatA
        (symbolCoding (rootSection d.power)) (measurable_symbolCoding (measurable_rootSection _))
        (Filter.Eventually.of_forall fun _ => rfl)
      exact le_antisymm (hle.trans_eq hA) bot_le
    refine ⟨⟨Y, hstatY, hzero, ?_⟩, fun h => (d.power.ne_zero h).elim⟩
    apply (processLaw_eq_iff_moments _ _).2
    intro H a
    rw [processMoment_representedLaw, ← hprojν]
    by_cases ha : ∀ i ∈ H, (d.power : ℤ) ∣ a i
    · rw [← hprojX]
      exact positive_moments d.power μ hpow hprod hG H a ha
    · push Not at ha
      obtain ⟨i, hi, ha⟩ := ha
      have hp := fourierMoment_liftLaw d.power (marginal 0 (processMarginal 2 μ)) (a i)
      rw [ite_eq_right ha] at hp
      rw [Finset.prod_eq_zero hi hp, mul_zero]
      by_contra hM
      exact ha ((surviving_exponents inv (.positive d) s hs X hX H a hM hi
        (fun hz => ha (hz.symm ▸ dvd_zero _))).2)

end

end ShiftLimits

theorem _root_.«ShiftLimits».«restoreRoots» : _root_.«ShiftLimits».«RestoreRootsSpec».«restoreRootsStatement» :=
  @_root_.«ShiftLimits».«restoreRoots_conditional» (@_root_.«ShiftLimits».«arithmeticBase»)
