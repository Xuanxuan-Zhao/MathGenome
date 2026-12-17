import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionalStrength
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Probe
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Prediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
import Batteries.Tactic.OpenPrivate
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

open Filter MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal

namespace ComplexShiftLimits.ConditionalStrength

noncomputable section

open ConditionalStrengthSpec EntropySpec
open ShiftSpec (Path ProcessLaw Positive)
open ShiftLimits.ProcessSpec (circleHaar secondProcessMarginal)
open ResidueSpec RadialSpec ComplexModelSpec ComplexAsMaskSpec

open private norm_phaseHarmonic_le_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Probe
open private conditionalLaw_map observed_le_completion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private circlePrimitiveRoot from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.Lifting

private theorem singletonConditionalLaw {A : Type*} [MeasurableSpace A]
    {μ : ProcessLaw (A × ℂ)} {K : Path (A × ℂ) → Path (ProbabilityMeasure ℂ)}
    {ν : ProcessLaw ℂ} (h : MaskPredictionSpec.Conclusions μ K ν)
    {I : Set ℤ} (hI : I ∈ ({strictPast, otherSites} : Set (Set ℤ))) :
    IsConditionalLaw (μ : Measure (Path (A × ℂ))) (observedField μ observe I)
      (fun x => observe x 0) (fun x => K x 0) := by
  classical
  let J : Finset ℤ := {0}
  let j : J := ⟨0, by simp [J]⟩
  have lift (I : Set ℤ)
      (hl : IsConditionalLaw (μ : Measure (Path (A × ℂ))) (observedField μ observe I)
        (fun x (i : J) => observe x i) (finiteKernelProduct K J)) :
      IsConditionalLaw (μ : Measure (Path (A × ℂ))) (observedField μ observe I)
        (fun x => observe x 0) (fun x => K x 0) := by
    have he (x : Path (A × ℂ)) :
        (finiteKernelProduct K J x).map (Function.eval j) = K x 0 := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change (Measure.pi fun i : J => (K x i : Measure ℂ)).map (Function.eval j) = _
      simp [Measure.pi_map_eval, j]
    simpa only [Function.comp_def, Function.eval, he, j] using
      conditionalLaw_map hl (measurable_pi_apply j)
  rcases hI with (rfl | hI)
  · have hJ : J.Nonempty := ⟨0, j.property⟩
    apply lift
    have hmin : J.min' hJ = 0 := by simp [J]
    have hl := h.2.2.2.2.2.2 J hJ
    rw [hmin] at hl
    exact hl
  · have hI' : I = otherSites := by simpa using hI
    subst I
    apply lift
    have hs : (↑J : Set ℤ)ᶜ = otherSites := by ext i; simp [J, otherSites]
    have hl := h.2.2.2.2.2.1 J
    rw [hs] at hl
    exact hl

private theorem integralConditionalLaw {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [mE : MeasurableSpace E] {P : Measure Ω} [IsFiniteMeasure P] {G : MeasurableSpace Ω}
    {Y : Ω → E} {k : Ω → ProbabilityMeasure E}
    (hG : G ≤ (inferInstance : MeasurableSpace (@NullMeasurableSpace Ω mΩ P)))
    (hY : @Measurable Ω E mΩ mE Y) (h : @IsConditionalLaw Ω E mΩ mE P G Y k)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {f : E → V} (hf : Measurable f) (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C) :
    (fun x : @NullMeasurableSpace Ω mΩ P => ∫ y, f y ∂(k x : Measure E)) =ᵐ[(@Measure.completion Ω mΩ P)]
      (@Measure.completion Ω mΩ P)[fun x => f (Y x) | G] := by
  let Ωc := @NullMeasurableSpace Ω mΩ P
  let : MeasurableSpace Ωc := @NullMeasurableSpace.instMeasurableSpace Ω mΩ P
  let Pc : Measure Ωc := @Measure.completion Ω mΩ P
  let : IsFiniteMeasure Pc := ⟨@measure_lt_top Ω mΩ P _ univ⟩
  let : SigmaFinite (Pc.trim hG) := (MeasureTheory.isFiniteMeasure_trim (μ := Pc) hG).toSigmaFinite
  let κG : @Kernel Ω E G _ := ⟨fun x => k x, measurable_subtype_coe.comp h.1⟩
  let κ : Kernel Ωc E :=
    ⟨fun x => k x, (measurable_subtype_coe.comp h.1).mono hG le_rfl⟩
  let : IsMarkovKernel κ := ⟨fun x => (k x).property⟩
  let Yc : Ωc → E := Y
  have hY' : Measurable Yc := hY.mono le_eventuallyMeasurableSpace le_rfl
  have hmeas : StronglyMeasurable[G]
      (fun x : @NullMeasurableSpace Ω mΩ P => ∫ y, f y ∂(k x : Measure E)) :=
    hf.stronglyMeasurable.integral_kernel (κ := κG)
  have hInt : ∀ x : Ωc, ‖∫ y, f y ∂(k x : Measure E)‖ ≤ C := by
    intro x
    simpa using (norm_integral_le_of_norm_le_const (μ := (k x : Measure E)) (ae_of_all _ hb))
  refine ae_eq_condExp_of_forall_setIntegral_eq (α := Ωc) (μ := Pc) hG
    ((integrable_const (μ := Pc) C).mono' (hf.comp hY').aestronglyMeasurable
      (ae_of_all Pc fun x => hb (Yc x))) (fun s _ _ => ?_) (fun s hs _ => ?_)
    hmeas.aestronglyMeasurable
  · exact ((integrable_const (μ := Pc) C).mono' (hmeas.mono hG).aestronglyMeasurable
      (ae_of_all Pc hInt)).integrableOn
  · let Q : Measure Ωc := Pc.restrict s
    have hQ : κ ∘ₘ Q = Q.map Yc := by
      ext t ht
      rw [Measure.bind_apply ht (Kernel.aemeasurable κ), Measure.map_apply hY' ht]
      rw [Measure.restrict_apply (hY' ht), inter_comm]
      exact h.2 t ht s hs
    have hi : Integrable f (κ ∘ₘ Q) :=
      (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
    calc
      (∫ x, ∫ y, f y ∂κ x ∂Q) =
          ∫ y, f y ∂(κ ∘ₘ Q) := by
        rw [Measure.comp_eq_comp_const_apply] at hi ⊢
        simpa only [Kernel.const_apply] using (Kernel.integral_comp hi).symm
      _ = ∫ x in s, f (Yc x) ∂Pc := by
        rw [hQ, integral_map hY'.aemeasurable hf.aestronglyMeasurable]

private theorem measurableObserve {A : Type*} [MeasurableSpace A] :
    Measurable (observe : Path (A × ℂ) → Path ℂ) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).snd

private theorem measurableHarmonic (b : ℤ) : Measurable (ProbeSpec.phaseHarmonic b) := by
  unfold ProbeSpec.phaseHarmonic
  have hm : Measurable (fun z : ℂ => z / (‖z‖ : ℂ)) :=
    measurable_id.div (Complex.continuous_ofReal.measurable.comp measurable_norm)
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  cases b with
  | ofNat n => exact hm.pow_const n
  | negSucc n => exact (hm.pow_const (n + 1)).inv

private theorem condExpHarmonic {A : Type*} [MeasurableSpace A]
    {μ : ProcessLaw (A × ℂ)} {K : Path (A × ℂ) → Path (ProbabilityMeasure ℂ)}
    {ν : ProcessLaw ℂ} (h : MaskPredictionSpec.Conclusions μ K ν)
    {I : Set ℤ} (hI : I ∈ ({strictPast, otherSites} : Set (Set ℤ))) (b : ℤ) :
    conditionalHarmonic μ I b =ᵐ[(μ : Measure (Path (A × ℂ))).completion]
      fun x => ∫ y, ProbeSpec.phaseHarmonic b y ∂(K x 0 : Measure ℂ) :=
  (integralConditionalLaw (observed_le_completion measurableObserve I)
    ((measurable_pi_apply 0).comp measurableObserve) (singletonConditionalLaw h hI)
    (measurableHarmonic b) 1 (norm_phaseHarmonic_le_one b)).symm

private theorem scaleMoment (s : ℝ) (hs : 0 ≤ s) (ρ : ProbabilityMeasure Circle) (b : ℤ) :
    (∫ y, ProbeSpec.phaseHarmonic b y ∂
      (ρ.map (fun u : Circle => (s : ℂ) * (u : ℂ)) : Measure ℂ)) =
    if s = 0 then 0 else NoiseSpec.fourierMoment ρ b := by
  have hm : Measurable (fun u : Circle => (s : ℂ) * (u : ℂ)) :=
    measurable_const.mul measurable_subtype_coe
  rw [ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable
    (measurableHarmonic b).aestronglyMeasurable]
  by_cases h : s = 0
  · simp [h, ProbeSpec.phaseHarmonic]
  · rw [ite_eq_right h]
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    have hz : (s : ℂ) ≠ 0 := by exact_mod_cast h
    simp only [ProbeSpec.phaseHarmonic, mul_ne_zero hz u.coe_ne_zero, ite_false,
      norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
    congr 1
    exact mul_div_cancel_left₀ _ hz

private theorem haarMoment {b : ℤ} (hb : b ≠ 0) :
    NoiseSpec.fourierMoment circleHaar b = 0 := by
  let r : ℕ+ := ⟨b.natAbs + 1, Nat.succ_pos _⟩
  let ω : Circle := Circle.exp (2 * Real.pi / (r : ℕ))
  have hprim : IsPrimitiveRoot (ω : ℂ) (r : ℕ) := circlePrimitiveRoot r
  have hω : (ω : ℂ) ^ b ≠ 1 := by
    intro h
    have hd : ((r : ℕ) : ℤ) ∣ b := (hprim.zpow_eq_one_iff_dvd b).mp h
    have hd' : b.natAbs + 1 ∣ b.natAbs := by
      change (r : ℕ) ∣ b.natAbs
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
    exact (Nat.not_succ_le_self _) (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hd')
  change (∫ z : Circle, (z : ℂ) ^ b ∂OrdinaryV89.AffineRecords.circleLaw) = 0
  let P := OrdinaryV89.AffineRecords.circleLaw
  let : Measure.IsMulLeftInvariant P := by unfold P OrdinaryV89.AffineRecords.circleLaw; infer_instance
  have h := integral_mul_left_eq_self (μ := P) (fun z : Circle => (z : ℂ) ^ b) ω
  simp only [Circle.coe_mul, mul_zpow, integral_const_mul] at h
  change (∫ z : Circle, (z : ℂ) ^ b ∂P) = 0
  exact (mul_eq_zero.mp (show ((ω : ℂ) ^ b - 1) *
    (∫ z : Circle, (z : ℂ) ^ b ∂P) = 0 by rw [sub_mul, one_mul, h, sub_self])).resolve_left
      (sub_ne_zero.mpr hω)

private theorem radiusNonneg (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (z : ProfiniteInt) : 0 ≤ radialAmplitude B a ℓ z := by
  unfold radialAmplitude RadialSpec.radialRadius RadialSpec.radialMask
  exact mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) z) (unmaskedRadiusPos B a z).le)

private theorem radiusNonzero (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (z : ProfiniteInt) : radialAmplitude B a ℓ z ≠ 0 ↔ z ∈ radialLiveSet B := by
  rw [← (radiusNonneg B a ℓ z).lt_iff_ne', radialAmplitude,
    mul_pos_iff_of_pos_left (Real.exp_pos _)]
  exact radialRadiusPosIff B a z

private theorem translateZero (z : ProfiniteInt) : ResidueSpec.translate 0 z = z := by
  simp [ResidueSpec.translate, ResidueSpec.diagonal]

theorem haarStrength : HaarStrength := by
  intro B a ℓ hadm
  have h := (prediction (.nonzero B a ℓ .haar) hadm).1
  dsimp only
  intro I hI
  let μ : ProcessLaw (ProfiniteInt × ℂ) :=
    (radialHaarJointLaw B a ℓ).map MaskPredictionSpec.haarPath
  have hex (b : ℤ) (hb : b ≠ 0) :
      conditionalHarmonic μ I b =ᵐ[(μ : Measure (Path (ProfiniteInt × ℂ))).completion]
        fun _ => 0 := by
    apply (condExpHarmonic h hI b).trans
    refine ae_of_all _ fun x => ?_
    let y : Path (ProfiniteInt × ℂ) := x
    let R := radialAmplitude B a ℓ (ResidueSpec.translate 0 (y 0).1)
    change (∫ z, ProbeSpec.phaseHarmonic b z ∂
      (circleHaar.map (fun u : Circle => (R : ℂ) * (u : ℂ)) : Measure ℂ)) = 0
    rw [scaleMoment R (radiusNonneg _ _ _ _) _, haarMoment hb]
    split <;> rfl
  have hnorm (b : ℤ) (hb : b ≠ 0) :
      conditionalNorm μ I b = 0 := by
    unfold conditionalNorm
    rw [integral_congr_ae ((hex b hb).mono (fun _ hx => congrArg norm hx))]
    simp
  refine ⟨fun b hb => ⟨hex b hb, hnorm b hb⟩, fun d => ⟨?_, fun _ => dvd_zero d⟩⟩
  intro _ n hn hp
  rw [hnorm _ (by exact_mod_cast hn.ne')] at hp
  exact (lt_irrefl _ hp).elim

private theorem rootedMoment (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ : ModelCharacter) (w : ShiftSpec.Phase) (r : Positive)
    (ρ : ProbabilityMeasure Circle) (b : ℤ) (x : Path ((ProfiniteInt × Circle) × ℂ)) :
    (∫ y, ProbeSpec.phaseHarmonic b y ∂(PredictionSpec.rootedK B a ℓ χ w r ρ x 0 :
        Measure ℂ)) = rootedValue B χ w r ρ b x := by
  classical
  unfold PredictionSpec.rootedK PredictionSpec.scale rootedValue
  rw [scaleMoment _ (radiusNonneg _ _ _ _) _, translateZero,
    NoiseSymmetry.fourierMoment_liftLaw, NoiseSymmetry.fourierMoment_rotateLaw]
  by_cases h : (x 0).1.1 ∈ radialLiveSet B
  · simp [h, (radiusNonzero B a ℓ _).2 h]
  · have hz : radialAmplitude B a ℓ (x 0).1.1 = 0 := by
      simpa using mt (radiusNonzero B a ℓ _).1 h
    simp [h, hz]

private theorem measurableLive
    (P : Measure (Path ((ProfiniteInt × Circle) × ℂ))) (B : Set Nat.Primes) :
    MeasurableSet {x : NullMeasurableSpace (Path ((ProfiniteInt × Circle) × ℂ)) P |
      (x 0).1.1 ∈ radialLiveSet B} := by
  have hZ : Measurable (fun x : Path ((ProfiniteInt × Circle) × ℂ) => (x 0).1.1) :=
    (measurable_pi_apply 0).fst.fst
  have hZ' : Measurable (fun x : NullMeasurableSpace (Path ((ProfiniteInt × Circle) × ℂ)) P =>
      (x 0).1.1) := hZ.mono le_eventuallyMeasurableSpace le_rfl
  exact hZ' (measurableRadialLiveSet B)

private theorem liveProbability {B a ℓ χ w r ρ}
    {μ : ProcessLaw ((ProfiniteInt × Circle) × ℂ)} {ν : ProcessLaw ℂ}
    (h : MaskPredictionSpec.Conclusions μ (PredictionSpec.rootedK B a ℓ χ w r ρ) ν)
    {I : Set ℤ} (hI : I ∈ ({strictPast, otherSites} : Set (Set ℤ))) :
    (μ : Measure (Path ((ProfiniteInt × Circle) × ℂ))).completion.real
      {x | (x 0).1.1 ∈ radialLiveSet B} = (ν : Measure (Path ℂ)).real {x | x 0 ≠ 0} := by
  classical
  let P : Measure (Path ((ProfiniteInt × Circle) × ℂ)) := μ
  let Ωc := NullMeasurableSpace (Path ((ProfiniteInt × Circle) × ℂ)) P
  let L : Set Ωc := {x | (x 0).1.1 ∈ radialLiveSet B}
  let S : Set ℂ := {z | z ≠ 0}
  have hS : MeasurableSet S := (measurableSet_singleton 0).compl
  have hL : MeasurableSet L := measurableLive P B
  have hker (x : Ωc) :
      (PredictionSpec.rootedK B a ℓ χ w r ρ x 0 : Measure ℂ) S =
        L.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    let σ := NoiseSpec.liftLaw r
      (NoiseSpec.rotateLaw (ResidueSpec.localFactorPath χ w (x 0).1.1 0 * (x 0).1.2) ρ)
    change ((σ.map (fun u : Circle =>
      (radialAmplitude B a ℓ (ResidueSpec.translate 0 (x 0).1.1) : ℂ) * (u : ℂ))) :
        Measure ℂ) S = _
    have hscale : Measurable (fun u : Circle =>
        (radialAmplitude B a ℓ (x 0).1.1 : ℂ) * (u : ℂ)) :=
      measurable_const.mul measurable_subtype_coe
    rw [translateZero, ProbabilityMeasure.toMeasure_map, Measure.map_apply hscale hS]
    by_cases hl : x ∈ L
    · rw [indicator_of_mem hl]
      have hR := (radiusNonzero B a ℓ (x 0).1.1).2 hl
      have hR' : (radialAmplitude B a ℓ (x 0).1.1 : ℂ) ≠ 0 := by exact_mod_cast hR
      have hpre : (fun u : Circle => (radialAmplitude B a ℓ (x 0).1.1 : ℂ) * (u : ℂ)) ⁻¹' S =
          univ := Set.eq_univ_of_forall fun u => mul_ne_zero hR' u.coe_ne_zero
      rw [hpre, measure_univ]
    · rw [indicator_of_notMem hl]
      have hz : radialAmplitude B a ℓ (x 0).1.1 = 0 := by
        simpa using mt (radiusNonzero B a ℓ _).1 hl
      simp [hz, S]
  have hLmass := (singletonConditionalLaw h hI).2 S hS univ MeasurableSet.univ
  change (∫⁻ ω : Ωc in univ,
    (PredictionSpec.rootedK B a ℓ χ w r ρ ω 0 : Measure ℂ) S ∂P.completion) =
      P.completion (univ ∩ (fun x => observe x 0) ⁻¹' S) at hLmass
  simp only [Measure.restrict_univ, univ_inter, hker,
    lintegral_indicator_const hL, one_mul] at hLmass
  have hmarg : P.map observe = (ν : Measure (Path ℂ)) := by
    rw [← h.1, secondProcessMarginal, ProbabilityMeasure.toMeasure_map]
    rfl
  change (P.completion L).toReal = _
  rw [hLmass]
  change (P (observe ⁻¹' {x : Path ℂ | x 0 ≠ 0})).toReal = _
  rw [measureReal_def, ← hmarg, Measure.map_apply measurableObserve]
  have heval : Measurable (fun x : Path ℂ => x 0) := measurable_pi_apply 0
  exact heval hS

private theorem rootedGCD {B : Set Nat.Primes} {r : Positive} {ρ : ProbabilityMeasure Circle}
    (hδ : 0 < radialDensity B) (hρ : NoiseSpec.stabilizer ρ = {1}) {s : ℤ → ℝ}
    (hs : ∀ b, b ≠ 0 → s b = rootedMagnitude B r ρ b) :
    HasPositiveIndexGCD s r := by
  intro d
  have hr : 0 < (r : ℕ) := r.property
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor
  · intro hd n hn hpos
    rw [hs _ (by exact_mod_cast hn.ne'), rootedMagnitude] at hpos
    split at hpos
    · rename_i hdiv
      exact hd.trans (Int.natCast_dvd_natCast.mp hdiv)
    · exact (lt_irrefl _ hpos).elim
  · intro hd
    let H := (AddSubgroup.zmultiples (d : ℤ)).comap (AddMonoidHom.mulLeft (r : ℤ))
    have hle : NoiseSymmetrySpec.fourierSupportGroup ρ ≤ H := by
      apply (AddSubgroup.closure_le H).mpr
      intro b hb
      change NoiseSpec.fourierMoment ρ b ≠ 0 at hb
      change (r : ℤ) * b ∈ AddSubgroup.zmultiples (d : ℤ)
      rw [Int.mem_zmultiples_iff, Int.ofNat_dvd_left, Int.natAbs_mul]
      simp only [Int.natAbs_natCast]
      by_cases hb0 : b = 0
      · simp [hb0]
      · have hbn := Int.natAbs_pos.mpr hb0
        have hp : NoiseSpec.fourierMoment ρ (b.natAbs : ℤ) ≠ 0 := by
          by_cases hsgn : 0 ≤ b
          · rwa [Int.natAbs_of_nonneg hsgn]
          · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hsgn)]
            change ShiftLimits.fourierMoment ρ (-b) ≠ 0
            simpa [ShiftLimits.fourierMoment_neg] using hb
        have hpos : 0 < s (((r : ℕ) * b.natAbs : ℕ) : ℤ) := by
          have hn := Nat.mul_pos hr hbn
          rw [hs _ (by exact_mod_cast hn.ne'), rootedMagnitude, Nat.cast_mul]
          change 0 < (if (r : ℤ) ∣ (r : ℤ) * (b.natAbs : ℤ) then _ else 0)
          rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hr']
          exact mul_pos hδ (norm_pos_iff.mpr hp)
        exact hd _ (Nat.mul_pos hr hbn) hpos
    rw [(NoiseSymmetry.stabilizer_trivial_iff ρ).1 hρ] at hle
    have h1 : (1 : ℤ) ∈ H := hle (AddSubgroup.mem_top 1)
    change (r : ℤ) * 1 ∈ AddSubgroup.zmultiples (d : ℤ) at h1
    rw [mul_one, Int.mem_zmultiples_iff] at h1
    exact Int.natCast_dvd_natCast.mp h1

private theorem rootedStrength {B a ℓ r χ w ρ m p}
    (hpred : PredictionSpec.RootedPrediction B a ℓ χ w r ρ m
      (complexModelLaw (.nonzero B a ℓ p)))
    (hadm : IsAdmissibleComplexModel (.nonzero B a ℓ p))
    (hρ : NoiseSpec.stabilizer ρ = {1}) :
    RootedStrength B a ℓ r χ w ρ m := by
  classical
  obtain ⟨⟨μ, hμ, hC⟩, _, _⟩ := hpred
  refine ⟨μ, hμ, ?_⟩
  intro I hI
  have hex (b : ℤ) :
      conditionalHarmonic μ I b =ᵐ[(μ : Measure (Path ((ProfiniteInt × Circle) × ℂ))).completion]
        rootedValue B χ w r ρ b :=
    (condExpHarmonic hC hI b).trans (ae_of_all _ (rootedMoment B a ℓ χ w r ρ b))
  have hnorm (b : ℤ) : conditionalNorm μ I b = rootedMagnitude B r ρ b := by
    unfold conditionalNorm rootedMagnitude
    have heq : (fun x => ‖conditionalHarmonic μ I b x‖) =ᵐ[
        (μ : Measure (Path ((ProfiniteInt × Circle) × ℂ))).completion]
        (fun x => ‖rootedValue B χ w r ρ b x‖) :=
      (hex b).mono (fun _ hx => congrArg norm hx)
    rw [integral_congr_ae heq]
    by_cases hd : (r : ℤ) ∣ b
    · rw [ite_eq_left hd]
      let P : Measure (Path ((ProfiniteInt × Circle) × ℂ)) := μ
      let L : Set (NullMeasurableSpace (Path ((ProfiniteInt × Circle) × ℂ)) P) :=
        {x | (x 0).1.1 ∈ radialLiveSet B}
      have hL : MeasurableSet L := measurableLive P B
      have hv (x : NullMeasurableSpace (Path ((ProfiniteInt × Circle) × ℂ)) P) :
          ‖rootedValue B χ w r ρ b x‖ =
            L.indicator (fun _ => ‖NoiseSpec.fourierMoment ρ (b / (r : ℤ))‖) x := by
        by_cases hl : x ∈ L
        · rw [indicator_of_mem hl]
          simp [rootedValue, show (x 0).1.1 ∈ radialLiveSet B from hl, hd]
        · rw [indicator_of_notMem hl]
          simp [rootedValue, show (x 0).1.1 ∉ radialLiveSet B from hl, hd]
      simp_rw [hv]
      rw [integral_indicator_const _ hL, smul_eq_mul, liveProbability hC hI,
        complexModelLiveDensity B a ℓ p hadm 0]
    · rw [ite_eq_right hd]
      simp [rootedValue, hd]
  exact ⟨fun b _ => ⟨hex b, hnorm b⟩,
    rootedGCD (RadialSeries.liveDensity B hadm.1.1).2 hρ (fun b _ => hnorm b)⟩

theorem fixedStrength : FixedStrength := by
  intro B a ℓ r χ w t η h
  exact rootedStrength (prediction (.nonzero B a ℓ (.fixed r χ w t η)) h) h fixedNoise

theorem movingStrength : MovingStrength := by
  intro B a ℓ r χ w d β ρ h
  exact rootedStrength (prediction (.nonzero B a ℓ (.moving r χ w d β ρ)) h) h h.2.1.2.2

end
end ComplexShiftLimits.ConditionalStrength
