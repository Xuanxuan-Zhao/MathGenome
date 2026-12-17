import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteTestNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialComparison
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalComparison
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteCoset
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedTop
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.FiniteTestNecessity

open FiniteTestNecessitySpec ShiftSpec ResidueSpec RadialSpec TopCoordinatesSpec CosetTestSpec
open LocalRatioSpec LiveModulusSpec LiveProgressionsSpec
open AbstractMaskSpec ComplexAsMaskSpec ComplexModelSpec PhaseModelSpec LiveKernelSpec
open scoped NNReal

set_option maxHeartbeats 1200000
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open ShiftLimits.ProcessSpec (circleHaar)

open private diff_iter_div from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GoodLocalAgreement
open private residue_translate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveProgressions
open private ratio_of_signal from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalComparison
open private badCentre_eq_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalRatio

noncomputable section

private theorem measurable_displacement (B : Set Nat.Primes) (χ : ModelCharacter) (w : Phase) :
    MeasurableSet {d | AdmissibleDisplacement B χ w d} := by
  classical
  change MeasurableSet ({d | ∀ p : B, residue p.val.val d = 0} ∩
    {d | ∀ p, LocalPairsSpec.PhaseActive B χ w p → d p = 0})
  apply MeasurableSet.inter
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun p => measurableSet_eq_fun
      (OrdinaryV89.ProfiniteInt.continuous_residue p.val.val).measurable measurable_const
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun p => ?_
    by_cases hp : LocalPairsSpec.PhaseActive B χ w p
    · simpa only [hp, true_implies] using
        measurableSet_eq_fun (measurable_pi_apply p : Measurable (fun d : ProfiniteInt => d p))
          (measurable_const (a := 0))
    · simp [hp]

private theorem polynomial_div {k : ℕ} {P Q : Path Circle}
    (hP : IsPhasePolynomial k P) (hQ : IsPhasePolynomial k Q) :
    IsPhasePolynomial k (fun h => P h / Q h) := by
  change (phaseDifference 1)^[k + 1] (fun h => P h / Q h) = 1
  rw [diff_iter_div]
  change TopCoordinatesSpec.iteratedPhaseDifference (k + 1) P /
    TopCoordinatesSpec.iteratedPhaseDifference (k + 1) Q = 1
  rw [hP, hQ, div_self']

private theorem leading_div {k : ℕ} {P Q : Path Circle} :
    leadingDifference k (fun h => P h / Q h) = leadingDifference k P / leadingDifference k Q :=
  congrFun (diff_iter_div k P Q) 0

private theorem extend_units {B : Set Nat.Primes} {k : ℕ} {q : ℕ+} {y : ProfiniteInt}
    {P : Path Circle} (hP : IsPhasePolynomial k P)
    (f : ZMod (liveModulus B k q : ℕ) → Circle)
    (hrun : ∀ x ∈ liveResidues B k q, ∃ h : ℤ,
      residue (liveModulus B k q : ℕ) (translate h y) = x ∧
      translate h y ∈ liveRun B (liveModulus B k q) (k + 1))
    (heval : ∀ h : ℤ, translate h y ∈ radialLiveSet B →
      P h = f (residue (liveModulus B k q : ℕ) (translate h y)))
    (z : ℤ) (hz : (z : ZMod (liveModulus B k q : ℕ)) = residue (liveModulus B k q : ℕ) y) :
    ∀ n : ℤ, IsUnit (n : ZMod (liveModulus B k q : ℕ)) → P (n-z) = f n := by
  let L := liveModulus B k q
  let : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  intro n hn
  obtain ⟨h, hh, hlive⟩ := hrun n hn
  -- The live run fixes the polynomial on the entire unit progression.
  change residue L.val (translate h y) = (n : ZMod L.val) at hh
  have hval (j : Fin (k + 1)) : P (h + (j.val : ℤ) * (L.val : ℤ)) = f n := by
    let t := (j.val : ℤ) * (L.val : ℤ)
    have hj := hlive j
    change (y + (h : ProfiniteInt)) + (t : ProfiniteInt) ∈ radialLiveSet B at hj
    rw [add_assoc, ← Int.cast_add] at hj
    rw [heval _ hj]
    congr 1
    rw [residue_translate L.val] at hh ⊢
    simpa [t, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hh
  have he : (h : ZMod L.val) = ((n-z : ℤ) : ZMod L.val) := by
    rw [residue_translate L.val, ← hz] at hh
    rw [Int.cast_sub, eq_sub_iff_add_eq, add_comm]
    exact hh
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub h (n-z) L.val).1 he
  have hn' : n-z = h + j * (L.val : ℤ) := by linarith only [hj, mul_comm j (L.val : ℤ)]
  rw [hn']
  exact phasePolynomialProgressionConstant k P h L.val (f n) hP hval j

theorem congruence : congruenceStatement := by
  intro Ω _ μ _ S Z₁ Z₂ B χ₁ χ₂ w₁ w₂ k P₁ P₂ hS hZ₁ hZ₂ hstep₁ hstep₂ hB hw₁ hw₂
    hnorm hP hmask hsignal
  dsimp only
  let q := χ₁.level.lcm χ₂.level
  let L := comparisonModulus B k χ₁ χ₂
  let a := fun x => Z₂ x - Z₁ x
  let : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  have ha := hZ₂.sub hZ₁
  have hcmp := localComparison μ S Z₁ Z₂ B χ₁ χ₂ w₁ w₂ k P₁ P₂ hS hZ₁ hZ₂
    hstep₁ hstep₂ hB hw₁ hw₂ hP hmask hsignal
  have hpairs := hcmp.exists.choose_spec.2.1
  have hadm : ∀ᵐ x ∂μ, AdmissibleDisplacement B χ₁ w₁ (a x) :=
    hcmp.mono fun x hx => ⟨fun p => (HaarDisplacement.primeDivisibility p.val (a x)).2
      (hx.1 p), hx.2.2.1⟩
  -- The Haar-a.e. ratio identity can be pulled back through the joint law.
  have hj := HaarDisplacement.conditionalHaar μ S Z₁ a hS hZ₁ ha hstep₁
    (HaarDisplacement.displacementInvariant μ S Z₁ Z₂ hstep₁ hstep₂)
  unfold Disintegrates at hj
  rw [Measure.compProd_const] at hj
  let : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff ha).2 inferInstance
  have hr := localRatioRandom B k χ₁ χ₂ w₁ w₂ hB hw₁ hw₂ hpairs (μ.map a)
    ((ae_map_iff ha (measurable_displacement B χ₁ w₁)).2 hadm)
  rw [badCentre_eq_one hnorm, hj] at hr
  have hrun := (measurePreserving_snd (μ := μ.map a) (ν := residueHaar)).quasiMeasurePreserving.ae
    (existsLiveProgression B k q hB)
  rw [hj] at hrun
  have hcand : ∀ᵐ x ∂μ, ∀ z : ℤ, (z : ZMod (L : ℕ)) = residue L.val (Z₁ x) →
      (residue L.val (a x), fun n => P₂ x (n-z) / P₁ x (n-z)) ∈
        comparisonCandidates B k χ₁ χ₂ w₁ w₂ := by
    filter_upwards [hadm, hP, hsignal, ae_of_ae_map (ha.prodMk hZ₁) hr,
      ae_of_ae_map (ha.prodMk hZ₁) hrun] with x hxa hxP hsig hxratio hxrun
    have hQ := polynomial_div hxP.2 hxP.1
    intro z hz
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      have hbad := (memLiveModulusPrimes B k q p).1 ((primeDvdLiveModulus B k q p).1 hp) |>.1
      change ZMod.castHom hp (ZMod p.val) (residue L.val (a x)) = 0
      rw [OrdinaryV89.ProfiniteInt.residue_compatible]
      exact hxa.1 ⟨p, hbad⟩
    · simpa only [mul_one, ← sub_eq_neg_add] using
        (phasePolynomialProgression k _ (-z) 1 hQ).1
    · refine extend_units hQ (comparisonRatio B k χ₁ χ₂ w₁ w₂ (residue L.val (a x)))
        hxrun (fun h hh => ?_) z hz
      have hza : Z₁ x + a x = Z₂ x := by dsimp [a]; abel
      rw [ratio_of_signal (hsig h hh)]
      have hh' := hxratio h hh
      change localFactorPath χ₁ w₁ (Z₁ x) h / localFactorPath χ₂ w₂ (Z₁ x + a x) h =
        1 * comparisonRatio B k χ₁ χ₂ w₁ w₂ (residue L.val (a x))
          (residue L.val (translate h (Z₁ x))) at hh'
      rwa [hza, one_mul] at hh'
  refine ⟨hpairs, hcand, ?_⟩
  filter_upwards [hcand, hP] with x hxc hxP
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (residue L.val (Z₁ x))
  refine ⟨_, hxc z hz, ?_⟩
  simpa only [mul_one, ← sub_eq_neg_add, one_pow, zpow_one, leading_div] using
    (phasePolynomialProgression k _ (-z) 1 (polynomial_div hxP.2 hxP.1)).2

theorem topPower : topPowerStatement := by
  intro Ω _ μ _ B χ₁ χ₂ w₁ w₂ k T₁ T₂ hT₁ hT₂ hpair hmem
  dsimp only
  refine ⟨⟨_, hmem.exists.choose_spec⟩, ?_⟩
  intro ξ hξ
  obtain ⟨H, hH, _⟩ := comparisonSelfSubgroup B k χ₁ w₁
  have hcoset := (comparisonCoset B k χ₁ χ₂ w₁ w₂ hpair ξ hξ).2
  apply Measure.map_congr
  filter_upwards [hmem] with x hx
  rw [hcoset, ← hH] at hx
  obtain ⟨u, hu, he⟩ := hx
  have hp := congrArg (fun y : H => (y : Circle)) (pow_card_eq_one' (x := (⟨u, hu⟩ : H)))
  change u ^ Nat.card ↥(H : Set Circle) = 1 at hp
  rw [Nat.card_coe_set_eq, hH] at hp
  change ξ * u = T₂ x / T₁ x at he
  have ht : T₂ x = (ξ * u) * T₁ x := by rw [he, div_mul_cancel]
  rw [ht, mul_pow, mul_pow, hp, mul_one]

open private measurable_residue rotate_mul rotate_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
open private measurable_phasePolynomial background_phasePolynomial
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskStationary
open private measurable_leadingDifference from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskStationary
open private haar_null_singletons from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedTop

private theorem radius_live {M : ResidueMask} {B a ℓ D}
    (hM : RepresentsRadialMask M B a ℓ D) (z : ProfiniteInt) :
    0 < M.radius z ↔ z ∈ radialLiveSet B := by
  rw [← NNReal.coe_pos, hM.1 z, radialAmplitude,
    mul_pos_iff_of_pos_left (Real.exp_pos _), radialRadiusPosIff]

private theorem branch_radial_comparison (B C : Branch) (M N : ResidueMask)
    (b₁ b₂ : Set Nat.Primes) (a₁ : RadialLogWeights b₁) (a₂ : RadialLogWeights b₂)
    (ℓ₁ ℓ₂ : ℝ) (D₁ D₂ : ProfiniteInt → Circle)
    (ha₁ : AdmissibleRadial b₁ a₁) (ha₂ : AdmissibleRadial b₂ a₂)
    (hM : RepresentsRadialMask M b₁ a₁ ℓ₁ D₁) (hN : RepresentsRadialMask N b₂ a₂ ℓ₂ D₂)
    (he : B.observedLaw M = C.observedLaw N) :
    (∃ hB : b₁ = b₂, (hB ▸ a₁) = a₂ ∧ ℓ₁ = ℓ₂) ∧ B.power = C.power ∧
      (0 < B.power → ∃ v, C.noise = NoiseSpec.rotateLaw v B.noise) := by
  obtain ⟨κ, η, _, _, hprod, hstat, hsites, hpower, horbit, _⟩ := LiveKernel.comparison B C M N he
  let := hprod.1
  refine ⟨?_, hpower, horbit⟩
  obtain ⟨hB, ha, hℓ, _⟩ := RadialComparison.compareRadii _
    (Prod.map B.step C.step) (B.residue ∘ Prod.fst) (C.residue ∘ Prod.snd)
    b₁ b₂ a₁ a₂ ℓ₁ ℓ₂ ha₁ ha₂ hstat
    ((measurable_residue B).comp measurable_fst).aemeasurable
    ((measurable_residue C).comp measurable_snd).aemeasurable
    (ae_of_all _ (fun x => by cases B <;> rfl))
    (ae_of_all _ (fun x => by cases C <;> rfl))
    (hsites.mono fun x hx h => by
      simpa only [Function.comp_apply, hM.1, hN.1, radialAmplitude, RadialSpec.radialRadiusPath] using
        congrArg (fun r : NNReal => (r : ℝ)) (hx h).1)
  exact ⟨hB, ha, hℓ⟩

private theorem ae_rooted_polynomial (M : ResidueMask) (r : Positive) (ρ : MaskNoise)
    (k : ℕ) (τ : ProbabilityMeasure Circle) :
    ∀ᵐ x ∂(maskJointLaw M r ρ k τ : Measure (Circle × (MaskBackground × Path ℂ))),
      IsPhasePolynomial k x.2.1.2 ∧ leadingDifference k x.2.1.2 = x.1 := by
  refine ((maskDisintegration M r ρ k).2.1 τ).2.2.1.and ?_ |>.mono
    (fun _ h => ⟨h.2, h.1⟩)
  apply Measure.ae_compProd_of_ae_ae
  · exact measurable_snd.fst.snd (measurable_phasePolynomial k)
  · apply ae_of_all
    intro t
    rw [((maskDisintegration M r ρ k).1 t).1]
    exact Measure.ae_compProd_of_ae_fst _ (measurable_snd (measurable_phasePolynomial k))
      (background_phasePolynomial k t)

private theorem polynomial_mono {P : Path Circle} {j k : ℕ}
    (hP : IsPhasePolynomial j P) (h : j ≤ k) : IsPhasePolynomial k P := by
  have hone : TopCoordinatesSpec.unitPhaseDifference (1 : Path Circle) = 1 := by
    funext h
    change (1 : Circle) / 1 = 1
    simp
  change TopCoordinatesSpec.unitPhaseDifference^[j + 1] P = 1 at hP
  change TopCoordinatesSpec.unitPhaseDifference^[k + 1] P = 1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd, show j + d + 1 = d + (j + 1) by omega, Function.iterate_add_apply, hP,
    Function.iterate_fixed hone]

private theorem leading_of_lower_degree {P : Path Circle} {j k : ℕ}
    (hP : IsPhasePolynomial j P) (h : j < k) : leadingDifference k P = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact congrFun (polynomial_mono hP (by omega : j ≤ m)) 0

private theorem top_law_moving_zero (d : Positive) :
    complexTopLaw (.moving d 0) = circleHaar := by
  apply ProbabilityMeasure.toMeasure_injective
  change (((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod TopLawSpec.haar).map
    (fun x => (TopLawSpec.PhaseModel.moving d 0).sampleTop x.1 x.2)) = TopLawSpec.haar
  simpa only [TopLawSpec.PhaseModel.sampleTop, ite_true] using
    (measurePreserving_snd (μ := (PolynomialSpec.unitIntervalUniform : Measure ℝ))
      (ν := TopLawSpec.haar)).map_eq

private theorem top_law_moving_nonzero (d : Positive) (β : ℝ) (hb : β ≠ 0) :
    (complexTopLaw (.moving d β) : Measure Circle) =
      WrappedDensitySpec.wrappedLaw d.val
        ((-1 : ℝ) ^ (d.val - 1) * ((d.val - 1).factorial : ℝ) * β) := by
  let f : ℝ → Circle := fun u =>
    Circle.exp ((-1 : ℝ) ^ (d.val - 1) * ((d.val - 1).factorial : ℝ) * β / u ^ d.val)
  have hf : Measurable f := Circle.exp.continuous.measurable.comp
    (measurable_const.div (measurable_id.pow_const _))
  change (((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod TopLawSpec.haar).map
    (fun x => (TopLawSpec.PhaseModel.moving d β).sampleTop x.1 x.2)) = _
  simp only [TopLawSpec.PhaseModel.sampleTop, ite_eq_right hb]
  change (((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod TopLawSpec.haar).map
    (f ∘ Prod.fst)) = _
  rw [← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rfl

private theorem positive_top_null (s : TopLawSpec.PhaseModel) (hk : 0 < s.degree) (m : ℕ)
    (hm : 0 < m) : NullSingletonClass ((complexTopLaw s : Measure Circle).map (fun t => t ^ m)) := by
  cases s with
  | fixed => exact (Nat.lt_irrefl 0 hk).elim
  | moving d β =>
    by_cases hb : β = 0
    · subst β
      rw [top_law_moving_zero]
      let : TopLawSpec.haar.IsHaarMeasure := by
        change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
        unfold OrdinaryV89.AffineRecords.circleLaw
        infer_instance
      have hsurj : Function.Surjective (powMonoidHom (α := Circle) m) := by
        intro t
        refine ⟨ShiftLimits.LiftingSpec.rootSection ⟨m, hm⟩ t, ?_⟩
        exact ShiftLimits.rootSection_pow ⟨m, hm⟩ t
      have hmp := (powMonoidHom (α := Circle) m).measurePreserving (μ := TopLawSpec.haar)
        (ν := TopLawSpec.haar) (continuous_id.pow m) hsurj rfl
      change NullSingletonClass (TopLawSpec.haar.map (powMonoidHom (α := Circle) m))
      rw [hmp.map_eq]
      exact haar_null_singletons
    · rw [top_law_moving_nonzero d β hb]
      let b : ℝ := (-1 : ℝ) ^ (d.val - 1) * ((d.val - 1).factorial : ℝ) * β
      have hn : b ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hb
      rw [wrappedTopPower d.val b m d.pos hn hm]
      exact (wrappedTopIdentification d.val ((m : ℝ) * b) d.pos
        (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hn)).2.2.1

private theorem not_ae_power_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : Ω → Circle) (hT : Measurable T)
    (s : TopLawSpec.PhaseModel) (hs : μ.map T = complexTopLaw s)
    (hk : 0 < s.degree) (m : ℕ) (hm : 0 < m) :
    ¬ (∀ᵐ x ∂μ, T x ^ m = 1) := by
  intro h
  have hmap : μ.map (fun x => T x ^ m) = (complexTopLaw s : Measure Circle).map (fun t => t ^ m) := by
    let f : Circle → Circle := fun t => t ^ m
    change μ.map (f ∘ T) = (complexTopLaw s : Measure Circle).map f
    rw [← Measure.map_map (show Measurable f from measurable_id.pow_const m) hT, hs]
  have := positive_top_null s hk m hm
  have hall : ∀ᵐ y ∂((complexTopLaw s : Measure Circle).map (fun t => t ^ m)), y = 1 := by
    rw [← hmap]
    exact (ae_map_iff (hT.pow_const m).aemeasurable
      (measurableSet_singleton (1 : Circle))).2 h
  have hnone : ∀ᵐ y ∂((complexTopLaw s : Measure Circle).map (fun t => t ^ m)), y ≠ 1 := by
    rw [ae_iff]
    simp
  obtain ⟨_, hyes, hno⟩ := (hall.and hnone).exists
  exact hno hyes

private theorem degrees_of_equal_powers {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s₁ s₂ : TopLawSpec.PhaseModel)
    (P₁ P₂ : Ω → Path Circle) (T₁ T₂ : Ω → Circle)
    (hT₁ : Measurable T₁) (hT₂ : Measurable T₂)
    (hmap₁ : μ.map T₁ = complexTopLaw s₁) (hmap₂ : μ.map T₂ = complexTopLaw s₂)
    (hP₁ : ∀ᵐ x ∂μ, IsPhasePolynomial s₁.degree (P₁ x) ∧ leadingDifference s₁.degree (P₁ x) = T₁ x)
    (hP₂ : ∀ᵐ x ∂μ, IsPhasePolynomial s₂.degree (P₂ x) ∧ leadingDifference s₂.degree (P₂ x) = T₂ x)
    (m : ℕ) (hm : 0 < m)
    (he : 0 < max s₁.degree s₂.degree → ∀ᵐ x ∂μ,
      leadingDifference (max s₁.degree s₂.degree) (P₁ x) ^ m =
        leadingDifference (max s₁.degree s₂.degree) (P₂ x) ^ m) :
    s₁.degree = s₂.degree := by
  rcases lt_trichotomy s₁.degree s₂.degree with h | h | h
  · exfalso
    have hp := he (lt_of_le_of_lt (Nat.zero_le _) (h.trans_le (le_max_right _ _)))
    rw [max_eq_right h.le] at hp
    apply not_ae_power_one μ T₂ hT₂ s₂ hmap₂ (Nat.zero_lt_of_lt h) m hm
    filter_upwards [hP₁, hP₂, hp] with x hx₁ hx₂ hx
    simpa [leading_of_lower_degree hx₁.1 h, hx₂.2] using hx.symm
  · exact h
  · exfalso
    have hp := he (lt_of_le_of_lt (Nat.zero_le _) (h.trans_le (le_max_left _ _)))
    rw [max_eq_left h.le] at hp
    apply not_ae_power_one μ T₁ hT₁ s₁ hmap₁ (Nat.zero_lt_of_lt h) m hm
    filter_upwards [hP₁, hP₂, hp] with x hx₁ hx₂ hx
    simpa [leading_of_lower_degree hx₂.1 h, hx₁.2] using hx

private theorem radius_mask_eq {M N : ResidueMask} {B a₁ a₂ ℓ₁ ℓ₂ D₁ D₂}
    (hM : RepresentsRadialMask M B a₁ ℓ₁ D₁) (hN : RepresentsRadialMask N B a₂ ℓ₂ D₂)
    {z₁ z₂ : ProfiniteInt} (he : M.radius z₁ = N.radius z₂) :
    radialMask B z₁ = radialMask B z₂ := by
  have hz : z₁ ∈ radialLiveSet B ↔ z₂ ∈ radialLiveSet B := by
    rw [← radius_live hM, ← radius_live hN, he]
  by_cases hz₁ : z₁ ∈ radialLiveSet B
  · simp [RadialSpec.radialMask, hz₁, hz.mp hz₁]
  · have hz₂ : z₂ ∉ radialLiveSet B := fun hz₂ => hz₁ (hz.mpr hz₂)
    simp [RadialSpec.radialMask, hz₁, hz₂]

private theorem rooted_signal_live {M : ResidueMask} {B a ℓ χ w}
    (hM : RepresentsRadialMask M B a ℓ (localFactor χ w))
    (r : Positive) (ρ : MaskNoise) (k : ℕ) (τ : ProbabilityMeasure Circle)
    (x : (Branch.rooted r ρ k τ).Sample) (h : ℤ) (hl : translate h x.2.1.1 ∈ radialLiveSet B) :
    (Branch.rooted r ρ k τ).signal M x h =
      Sum.inr (localFactorPath χ w x.2.1.1 h * x.2.1.2 h) := by
  have hp := (radius_live hM _).2 hl
  change (if 0 < M.radius (translate h x.2.1.1) then Sum.inr (liveSignal M x.2.1 h)
    else Sum.inl ()) = _
  rw [ite_eq_left hp]
  simp [liveSignal, AbstractMaskSpec.maskPhase, hp, hM.2 _ hp, ResidueSpec.localFactorPath]

theorem aligned : alignedStatement := by
  intro B a ℓ χ₁ χ₂ w₁ w₂ r ρ M₁ M₂ s₁ s₂ hrad hw₁ hw₂ hnorm hM₁ hM₂ he
  dsimp only
  let C₁ := Branch.rooted r ρ s₁.degree (complexTopLaw s₁)
  let C₂ := Branch.rooted r ρ s₂.degree (complexTopLaw s₂)
  obtain ⟨κ, η, _, _, hprod, hstat, hsites, _, _, hsignal⟩ := LiveKernel.comparison C₁ C₂ M₁ M₂ he
  let μ := StationaryCoupling.Specs.relativeProduct
    ((C₁.joint M₁ : Measure C₁.Sample).map C₁.observe) κ η
  obtain ⟨hμ, hfst, hsnd, _, _⟩ := hprod
  let : IsProbabilityMeasure μ := hμ
  let S := Prod.map C₁.step C₂.step
  let Z₁ := C₁.residue ∘ (Prod.fst : C₁.Sample × C₂.Sample → C₁.Sample)
  let Z₂ := C₂.residue ∘ (Prod.snd : C₁.Sample × C₂.Sample → C₂.Sample)
  let P₁ : C₁.Sample × C₂.Sample → Path Circle := fun x => x.1.2.1.2
  let P₂ : C₁.Sample × C₂.Sample → Path Circle := fun x => x.2.2.1.2
  let T₁ : C₁.Sample × C₂.Sample → Circle := fun x => x.1.1
  let T₂ : C₁.Sample × C₂.Sample → Circle := fun x => x.2.1
  have hZ₁ := (measurable_residue C₁).comp (measurable_fst : Measurable (Prod.fst : C₁.Sample × C₂.Sample → C₁.Sample))
  have hZ₂ := (measurable_residue C₂).comp (measurable_snd : Measurable (Prod.snd : C₁.Sample × C₂.Sample → C₂.Sample))
  have hstep₁ : ∀ᵐ x ∂μ, Z₁ (S x) = translate 1 (Z₁ x) := ae_of_all _ fun _ => rfl
  have hstep₂ : ∀ᵐ x ∂μ, Z₂ (S x) = translate 1 (Z₂ x) := ae_of_all _ fun _ => rfl
  have hT₁ : Measurable T₁ := measurable_fst.fst
  have hT₂ : Measurable T₂ := measurable_snd.fst
  have hm₁ : μ.map T₁ = complexTopLaw s₁ := by
    change μ.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, hfst]
    exact Measure.fst_compProd _ _
  have hm₂ : μ.map T₂ = complexTopLaw s₂ := by
    change μ.map (Prod.fst ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_fst measurable_snd, hsnd]
    exact Measure.fst_compProd _ _
  have hP₁ : ∀ᵐ x ∂μ, IsPhasePolynomial s₁.degree (P₁ x) ∧
      leadingDifference s₁.degree (P₁ x) = T₁ x := by
    exact ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ ae_rooted_polynomial M₁ r ρ _ _)
  have hP₂ : ∀ᵐ x ∂μ, IsPhasePolynomial s₂.degree (P₂ x) ∧
      leadingDifference s₂.degree (P₂ x) = T₂ x := by
    exact ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ ae_rooted_polynomial M₂ r ρ _ _)
  have hmask : ∀ᵐ x ∂μ, ∀ h, radialMask B (translate h (Z₁ x)) = radialMask B (translate h (Z₂ x)) :=
    hsites.mono fun x hx h => radius_mask_eq hM₁ hM₂ (hx h).1
  have hsig : ∀ᵐ x ∂μ, ∀ h, translate h (Z₁ x) ∈ radialLiveSet B →
      localFactorPath χ₁ w₁ (Z₁ x) h * P₁ x h = localFactorPath χ₂ w₂ (Z₂ x) h * P₂ x h := by
    filter_upwards [hsites, hsignal rfl] with x hxs hx
    intro h hl
    have hr : translate h (Z₂ x) ∈ radialLiveSet B :=
      (radius_live hM₂ _).1 ((hxs h).1 ▸ (radius_live hM₁ _).2 hl)
    have hh := hx h
    rw [rooted_signal_live hM₁ _ _ _ _ _ _ hl, rooted_signal_live hM₂ _ _ _ _ _ _ hr] at hh
    exact Sum.inr.inj hh
  let K := max s₁.degree s₂.degree
  let L := comparisonModulus B K χ₁ χ₂
  have hh := localComparison μ S Z₁ Z₂ B χ₁ χ₂ w₁ w₂ K P₁ P₂ hstat hZ₁.aemeasurable
    hZ₂.aemeasurable hstep₁ hstep₂ hrad.1 hw₁ hw₂
    ((hP₁.and hP₂).mono fun x hx => ⟨polynomial_mono hx.1.1 (le_max_left _ _),
      polynomial_mono hx.2.1 (le_max_right _ _)⟩) hmask hsig
  -- At the larger degree the lower-degree polynomial has leading difference one.
  have hd := degrees_of_equal_powers μ s₁ s₂ P₁ P₂ T₁ T₂ hT₁ hT₂ hm₁ hm₂ hP₁ hP₂
    (L.val ^ K) (pow_pos L.pos _) (fun h => hh.mono fun x hx => hx.2.2.2.2.1 h)
  have hpoly : ∀ᵐ x ∂μ, IsPhasePolynomial s₁.degree (P₁ x) ∧ IsPhasePolynomial s₁.degree (P₂ x) :=
    (hP₁.and hP₂).mono fun x hx => ⟨hx.1.1, hd.symm ▸ hx.2.1⟩
  obtain ⟨hpairs, _, htop⟩ := congruence μ S Z₁ Z₂ B χ₁ χ₂ w₁ w₂ s₁.degree P₁ P₂
    hstat hZ₁.aemeasurable hZ₂.aemeasurable hstep₁ hstep₂ hrad.1 hw₁ hw₂ hnorm hpoly hmask hsig
  have hmem : ∀ᵐ x ∂μ, T₂ x / T₁ x ∈ comparisonPhases B s₁.degree χ₁ χ₂ w₁ w₂ := by
    filter_upwards [hP₁, hP₂, htop] with x hx₁ hx₂ hx
    simpa only [hd, hx₂.2, show leadingDifference s₂.degree (P₁ x) = T₁ x from hd ▸ hx₁.2] using hx
  obtain ⟨hne, hpow⟩ := topPower μ B χ₁ χ₂ w₁ w₂ s₁.degree T₁ T₂
    hT₁.aemeasurable hT₂.aemeasurable hpairs hmem
  refine ⟨hd, hpairs, hne, fun ξ hξ => ?_⟩
  let m := (comparisonPhases B s₁.degree χ₁ χ₁ w₁ w₁).ncard
  apply ProbabilityMeasure.toMeasure_injective
  let f : Circle → Circle := fun t => t ^ m
  let g : Circle → Circle := fun t => ξ ^ m * t ^ m
  change (complexTopLaw s₂ : Measure Circle).map f = (complexTopLaw s₁ : Measure Circle).map g
  have hf : Measurable f := measurable_id.pow_const m
  have hg : Measurable g := measurable_const.mul hf
  rw [← hm₁, ← hm₂, Measure.map_map hf hT₂, Measure.map_map hg hT₁]
  exact hpow ξ hξ

open private norm_scale normalized_rooted rotate_injective from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
open private measurable_scaleMasked from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask

private theorem site_norm (M : ResidueMask) (r : Positive) (ρ : MaskNoise) (h : ℤ)
    (b : MaskBackground) :
    (maskSiteKernel M r ρ h b).map norm =
      Measure.dirac (M.radius (translate h b.1) : ℝ) := by
  rw [maskSiteKernelApply]
  have hscale : Measurable (scaleMasked M h b.1) :=
    (measurable_scaleMasked M h).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map continuous_norm.measurable hscale]
  simp only [Function.comp_def, norm_scale, Measure.map_const, measure_univ, one_smul]

theorem kernelCongruence : kernelCongruenceStatement := by
  intro Ω _ μ _ S Z₁ Z₂ B₁ B₂ a₁ a₂ ℓ₁ ℓ₂ χ₁ χ₂ w₁ w₂ r ρ M₁ M₂ k P₁ P₂
    hS hZ₁ hZ₂ hstep₁ hstep₂ hB₁ hB₂ hw₁ hw₂ hn₁ hn₂ hM₁ hM₂ hP hs
  have hrad : ∀ᵐ x ∂μ, ∀ h : ℤ, M₁.radius (translate h (Z₁ x)) = M₂.radius (translate h (Z₂ x)) := by
    filter_upwards [hs] with x hx
    intro h
    have hh := congrArg (Measure.map norm) (hx h)
    rw [site_norm, site_norm] at hh
    exact NNReal.coe_injective (MeasureTheory.injective_dirac hh)
  obtain ⟨hB, ha, hℓ, _⟩ := RadialComparison.compareRadii μ S Z₁ Z₂ B₁ B₂ a₁ a₂ ℓ₁ ℓ₂
    hB₁ hB₂ hS hZ₁ hZ₂ hstep₁ hstep₂ (hrad.mono fun x hx h => by
      simpa only [hM₁.1, hM₂.1, radialAmplitude, RadialSpec.radialRadiusPath] using
        congrArg (fun r : NNReal => (r : ℝ)) (hx h))
  refine ⟨⟨hB, ha, hℓ⟩, ?_⟩
  subst B₂
  refine congruence μ S Z₁ Z₂ B₁ χ₁ χ₂ w₁ w₂ k P₁ P₂ hS hZ₁ hZ₂ hstep₁ hstep₂
    hB₁.1 hw₁ hw₂ (fun p hp => ⟨hn₁ p hp, hn₂ p hp⟩) hP
    (hrad.mono fun x hx h => radius_mask_eq hM₁ hM₂ (hx h)) ?_
  filter_upwards [hs, hrad] with x hx hr
  intro h hl
  have hp₁ := (radius_live hM₁ _).2 hl
  have hp₂ := (hr h) ▸ hp₁
  have hh : (⟨maskSiteKernel M₁ r ρ h (Z₁ x, P₁ x), inferInstance⟩ : ProbabilityMeasure ℂ) =
      ⟨maskSiteKernel M₂ r ρ h (Z₂ x, P₂ x), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hx h)
  have hn := congrArg (fun ν => (normalized ν).map (fun t => t ^ r.val)) hh
  rw [normalized_rooted _ _ _ _ _ hp₁, normalized_rooted _ _ _ _ _ hp₂,
    ShiftLimits.map_power_liftLaw, ShiftLimits.map_power_liftLaw] at hn
  have he := rotate_injective ρ hn
  simpa [liveSignal, AbstractMaskSpec.maskPhase, hp₁, hp₂, hM₁.2 _ hp₁, hM₂.2 _ hp₂,
    ResidueSpec.localFactorPath] using he

private theorem complexBranch (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (p : PhaseModelData) (hp : IsAdmissibleComplexModel (.nonzero B a ℓ p)) :
    ∃ (C : Branch) (M : ResidueMask) (D : ProfiniteInt → Circle),
      C.observedLaw M = complexModelLaw (.nonzero B a ℓ p) ∧ C.power = phaseModelRootOrder p ∧
      RepresentsRadialMask M B a ℓ D ∧
      ∀ χ w s ν, sourceData p = some (χ, w, s, ν) →
        ∃ (r : Positive) (ρ : MaskNoise),
          C = .rooted r ρ s.degree (complexTopLaw s) ∧
          D = localFactor χ w ∧ ρ.val = ν ∧ AdmissiblePhase w ∧ (∀ p ∈ B, w p.val = 1) := by
  have hm := complexModelUsesMask B a ℓ p hp
  cases p with
  | haar =>
    obtain ⟨M, hM, he⟩ := hm
    exact ⟨.haar, M, _, he.symm, rfl, hM, fun _ _ _ _ h => by cases h⟩
  | fixed r χ w t η =>
    obtain ⟨M, ρ, hM, hρ, he⟩ := hm
    refine ⟨.rooted r ρ 0 (complexTopLaw (.fixed t η)), M, _, he.symm, rfl, hM, ?_⟩
    intro χ' w' s ν h
    change some (χ, w, TopLawSpec.PhaseModel.fixed t η, ComplexAsMaskSpec.fixedNoise) = some (χ', w', s, ν) at h
    cases h
    exact ⟨r, ρ, rfl, rfl, hρ, hp.2.1, hp.2.2.2⟩
  | moving r χ w d β ν =>
    obtain ⟨M, ρ, hM, hρ, he⟩ := hm
    let s := TopLawSpec.PhaseModel.moving d β
    refine ⟨.rooted r ρ s.degree (complexTopLaw s), M, _, he.symm, rfl, hM, ?_⟩
    intro χ' w' s' ν' h
    change some (χ, w, s, ν) = some (χ', w', s', ν') at h
    cases h
    exact ⟨r, ρ, rfl, rfl, hρ, hp.2.1.1, hp.2.2.2⟩

private theorem fixed_source_noise (p : PhaseModelData) {χ w t η ν}
    (h : sourceData p = some (χ, w, TopLawSpec.PhaseModel.fixed t η, ν)) :
    ν = ComplexAsMaskSpec.fixedNoise := by
  cases p <;> cases h
  rfl

private theorem move_noise (M : ResidueMask) (r : Positive) (ρ σ : MaskNoise)
    (d : Positive) (β : ℝ) (v : Circle) (hv : σ.val = NoiseSpec.rotateLaw v ρ.val) :
    let s := TopLawSpec.PhaseModel.moving d β
    maskLaw M r σ s.degree (complexTopLaw s) = maskLaw M r ρ s.degree (complexTopLaw s) := by
  dsimp only
  obtain ⟨hv', _, hpos, _, hzero⟩ := LiveKernel.absorption M r ρ v
  have he : σ = rotateNoise v ρ hv' := Subtype.ext hv
  subst σ
  generalize hk : (TopLawSpec.PhaseModel.moving d β).degree = k
  cases k with
  | zero =>
    have hβ : β = 0 := by
      by_contra hn
      simp only [TopLawSpec.PhaseModel.degree, ite_eq_right hn] at hk
      exact d.ne_zero hk
    subst β
    rw [top_law_moving_zero]
    exact hzero
  | succ k => exact hpos k _

theorem observed : observedStatement := by
  intro B₁ B₂ a₁ a₂ ℓ₁ ℓ₂ p₁ p₂ hp₁ hp₂ he
  obtain ⟨C₁, M₁, D₁, hobs₁, hr₁, hM₁, hdata₁⟩ := complexBranch B₁ a₁ ℓ₁ p₁ hp₁
  obtain ⟨C₂, M₂, D₂, hobs₂, hr₂, hM₂, hdata₂⟩ := complexBranch B₂ a₂ ℓ₂ p₂ hp₂
  obtain ⟨⟨hB, ha, hℓ⟩, hr, horbit⟩ := branch_radial_comparison C₁ C₂ M₁ M₂ B₁ B₂ a₁ a₂ ℓ₁ ℓ₂
    D₁ D₂ hp₁.1 hp₂.1 hM₁ hM₂ (hobs₁.trans (he.trans hobs₂.symm))
  refine ⟨⟨hB, ha, hℓ⟩, hr₁.symm.trans (hr.trans hr₂), ?_⟩
  intro χ₁ w₁ s₁ ν₁ χ₂ w₂ s₂ ν₂ hd₁ hd₂
  obtain ⟨r₁, ρ₁, rfl, rfl, hν₁, hw₁, hn₁⟩ := hdata₁ _ _ _ _ hd₁
  obtain ⟨r₂, ρ₂, rfl, rfl, hν₂, hw₂, hn₂⟩ := hdata₂ _ _ _ _ hd₂
  have hr' : r₁ = r₂ := Subtype.ext hr
  subst r₂
  obtain ⟨v, hv⟩ := horbit r₁.pos
  change ρ₂.val = NoiseSpec.rotateLaw v ρ₁.val at hv
  refine ⟨⟨v, by simpa only [hν₁, hν₂] using hv⟩, ?_⟩
  subst B₂
  dsimp only at ha
  subst a₂
  subst ℓ₂
  change maskLaw M₁ r₁ ρ₁ s₁.degree (complexTopLaw s₁) = _ at hobs₁
  change maskLaw M₂ r₁ ρ₂ s₂.degree (complexTopLaw s₂) = _ at hobs₂
  have halign : ∃ ρ : MaskNoise, (ρ.val = ν₁ ∨ ρ.val = ν₂) ∧
      ((∀ t η, s₁ ≠ .fixed t η ∧ s₂ ≠ .fixed t η) ∨ ρ.val = ComplexAsMaskSpec.fixedNoise) ∧
      maskLaw M₁ r₁ ρ s₁.degree (complexTopLaw s₁) =
        complexModelLaw (.nonzero B₁ a₁ ℓ₁ p₁) ∧
      maskLaw M₂ r₁ ρ s₂.degree (complexTopLaw s₂) =
        complexModelLaw (.nonzero B₁ a₁ ℓ₁ p₂) := by
    cases s₁ with
    | fixed t₁ η₁ =>
      have hf₁ := hν₁.trans (fixed_source_noise p₁ hd₁)
      refine ⟨ρ₁, Or.inl hν₁, Or.inr hf₁, hobs₁, ?_⟩
      cases s₂ with
      | fixed t₂ η₂ =>
        have hf₂ := hν₂.trans (fixed_source_noise p₂ hd₂)
        rwa [show ρ₁ = ρ₂ from Subtype.ext (hf₁.trans hf₂.symm)]
      | moving d β =>
        have hv' : ρ₁.val = NoiseSpec.rotateLaw v⁻¹ ρ₂.val := by
          rw [hv]
          exact ((rotate_mul v⁻¹ v ρ₁.val).trans
            (by rw [inv_mul_cancel]; exact rotate_one ρ₁.val)).symm
        exact (move_noise M₂ r₁ ρ₂ ρ₁ d β v⁻¹ hv').trans hobs₂
    | moving d₁ β₁ =>
      refine ⟨ρ₂, Or.inr hν₂, ?_, ?_, hobs₂⟩
      · cases s₂ with
        | fixed t η => exact Or.inr (hν₂.trans (fixed_source_noise p₂ hd₂))
        | moving d₂ β₂ => exact Or.inl (fun _ _ => ⟨(by intro h; cases h), (by intro h; cases h)⟩)
      · exact (move_noise M₁ r₁ ρ₁ ρ₂ d₁ β₁ v hv).trans hobs₁
  obtain ⟨ρ, hν, hf, h₁, h₂⟩ := halign
  exact ⟨⟨r₁, ρ, M₁, M₂, hr₁, hν, hf, hM₁, hM₂, h₁, h₂⟩,
    aligned B₁ a₁ ℓ₁ χ₁ χ₂ w₁ w₂ r₁ ρ M₁ M₂ s₁ s₂ hp₁.1 hw₁ hw₂
      (fun p hp => ⟨hn₁ p hp, hn₂ p hp⟩) hM₁ hM₂ (h₁.trans (he.trans h₂.symm))⟩

end
end ComplexShiftLimits.FiniteTestNecessity
