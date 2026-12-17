import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseMarginals
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FixedMarginal
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ObservablePowers
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerLift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory
open ShiftLimits.StructureSpec
open ShiftLimits.MomentsSpec (processMoment circleMonomial)
open scoped BigOperators

namespace ComplexShiftLimits

noncomputable section

open PhaseMarginalsSpec
open ResidueSpec (ProfiniteInt)
open ShiftLimits.ProcessSpec (Stationary circleHaar iid)

private abbrev PositionLaw := ProbabilityMeasure (ℝ × Path Circle)
private abbrev SignalInput := ProfiniteInt × (ℝ × Path Circle)
private abbrev MarkedPath := Path ((ProfiniteInt × Circle) × ℝ)
private abbrev FixedNoise : ProbabilityMeasure Circle := ⟨Measure.dirac 1, inferInstance⟩

private def signal (χ : ResidueSpec.ModelCharacter) (w : Phase) (x : SignalInput) :
    Path Circle :=
  fun h => ResidueSpec.localFactorPath χ w x.1 h * x.2.2 h

private theorem measurable_signal (χ : ResidueSpec.ModelCharacter) (w : Phase) :
    Measurable (signal χ w) :=
  Measurable.of_eval fun h =>
    (((measurable_pi_apply h).comp (measurableLocalFactorPath χ w)).comp measurable_fst).mul
      ((measurable_pi_apply h).comp (measurable_snd.comp measurable_snd))

private abbrev signalInputLaw (ν : PositionLaw) : ProbabilityMeasure SignalInput :=
  ⟨ResidueSpec.residueHaar.prod (ν : Measure (ℝ × Path Circle)), inferInstance⟩

private abbrev signalLaw (χ : ResidueSpec.ModelCharacter) (w : Phase) (ν : PositionLaw) :
    ProcessLaw Circle := (signalInputLaw ν).map (signal χ w)

private abbrev poweredLaw (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (ν : PositionLaw) (ρ : ProbabilityMeasure Circle) : ProcessLaw Circle :=
  (PhaseModelSpec.poweredPhaseMarkedLaw χ w ν ρ).map (fun x => x.2.2)

private abbrev IsModelPosition (ν : PositionLaw) : Prop :=
  (∃ t η, ν = PolynomialSpec.fixedPhasePositionLaw t η) ∨
    (∃ d β, ν = PolynomialSpec.polynomialPhasePositionLaw d β)

private theorem prob_map_comp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

open private measurable_profiniteResiduePath stationary_pushforward from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground

-- Read the signal sitewise from the joint residue, polynomial and position path.
private theorem signal_stationary_entropy (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (ν : PositionLaw) (hν : IsModelPosition ν) :
    Stationary (signalLaw χ w ν) ∧ EntropySpec.processEntropy (signalLaw χ w ν) = 0 := by
  let p (x : SignalInput) : MarkedPath :=
    fun h => ((profiniteResiduePath x.1 h, x.2.2 h), x.2.1)
  let f (x : MarkedPath) : Path Circle :=
    fun h => ResidueSpec.localFactorPath χ w (x h).1.1 0 * (x h).1.2
  have hp : Measurable p := Measurable.of_eval fun h =>
    ((((measurable_pi_apply h).comp measurable_profiniteResiduePath).comp measurable_fst).prodMk
      ((measurable_pi_apply h).comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.comp measurable_snd)
  have hf : Measurable f := Measurable.of_eval fun h =>
    (((measurable_pi_apply 0).comp (measurableLocalFactorPath χ w)).comp
      ((measurable_fst.comp measurable_fst).comp (measurable_pi_apply h))).mul
      ((measurable_snd.comp measurable_fst).comp (measurable_pi_apply h))
  have he : ((signalInputLaw ν).map p).map f = signalLaw χ w ν := by
    rw [prob_map_comp _ hp hf]
    have hp' : f ∘ p = signal χ w := by
      funext x h
      change ResidueSpec.localFactor χ w (ResidueSpec.translate 0 (ResidueSpec.translate h x.1)) *
        x.2.2 h = ResidueSpec.localFactor χ w (ResidueSpec.translate h x.1) * x.2.2 h
      simp [ResidueSpec.translate, ResidueSpec.diagonal]
    rw [hp']
  obtain ⟨hs, hz⟩ := markedResiduePhaseEntropyZero ν hν
  rw [← he]
  exact ⟨stationary_pushforward _ ((ShiftLimits.stationary_iff_measurePreserving _).mp hs) hf (fun _ => rfl),
    le_antisymm ((processEntropyFactorLe _ hs f hf (Filter.Eventually.of_forall fun _ => rfl)).trans_eq hz)
      bot_le⟩

private theorem powered_repr (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (ν : PositionLaw) (hν : IsModelPosition ν) (ρ : ProbabilityMeasure Circle) :
    IsNoiseRepresentation (poweredLaw χ w ν ρ) (signalLaw χ w ν) ρ := by
  obtain ⟨hs, hz⟩ := signal_stationary_entropy χ w ν hν
  refine ⟨hs, hz, ?_⟩
  apply Subtype.ext
  let ξ := (iid ρ : Measure (Path Circle))
  let g : SignalInput × Path Circle → Path Circle × Path Circle := Prod.map (signal χ w) id
  have hg : Measurable g := ((measurable_signal χ w).comp measurable_fst).prodMk measurable_snd
  change (((ResidueSpec.residueHaar.prod ((ν : Measure (ℝ × Path Circle)).prod ξ)).map _).map
    (fun x : PhaseModelSpec.MarkedPhaseSample => x.2.2)) =
      (((((signalInputLaw ν : ProbabilityMeasure SignalInput).map (signal χ w)) :
        Measure (Path Circle)).prod ξ).map multiplyPaths)
  have hm : Measurable (fun x : PhaseModelSpec.MarkedPhaseSample => x.2.2) :=
    measurable_snd.comp measurable_snd
  have hprod : ((ResidueSpec.residueHaar.prod (ν : Measure (ℝ × Path Circle))).map
      (signal χ w)).prod ξ = (((ResidueSpec.residueHaar.prod
        (ν : Measure (ℝ × Path Circle))).prod ξ).map g) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (ResidueSpec.residueHaar.prod (ν : Measure (ℝ × Path Circle)))
        ξ (measurable_signal χ w) (measurable_id : Measurable (id : Path Circle → Path Circle)))
  rw [Measure.map_map hm (measurablePoweredPhaseSample χ w), ProbabilityMeasure.toMeasure_map]
  change _ = Measure.map multiplyPaths
    (((ResidueSpec.residueHaar.prod (ν : Measure (ℝ × Path Circle))).map (signal χ w)).prod ξ)
  rw [hprod, Measure.map_map ShiftLimits.measurable_multiplyPaths hg, ← Measure.prodAssoc_prod]
  rw [Measure.map_map (hm.comp (measurablePoweredPhaseSample χ w)) MeasurableEquiv.prodAssoc.measurable]
  rfl

-- In the lift, the nonvanishing moments have all their exponents multiplied by r.
private theorem lift_index (r : Positive) (W : ProcessLaw Circle) (hW : powerIndex W = 1) :
    powerIndex (NoiseSpec.liftProcessLaw r W) = r := by
  let X := NoiseSpec.liftProcessLaw r W
  have hdiv : (r : ℕ) ∣ powerIndex X := by
    apply (dvd_powerIndex_iff X r).mpr
    rintro _ ⟨_, H, a, i, hi, rfl, hm⟩
    by_contra hn
    rw [NoiseSymmetry.processMoment_liftProcessLaw, ite_eq_right (fun he => hn (he i hi))] at hm
    exact hm rfl
  have hback : powerIndex X ∣ (r : ℕ) := by
    obtain ⟨k, hk⟩ := hdiv
    have hr : (r : ℤ) ≠ 0 := by exact_mod_cast r.ne_zero
    have hk' : (powerIndex X : ℤ) = (r : ℤ) * (k : ℤ) := by exact_mod_cast hk
    have hd : k ∣ powerIndex W := by
      apply (dvd_powerIndex_iff W k).mpr
      rintro _ ⟨hb, H, a, i, hi, rfl, hm⟩
      have he (j : ℤ) : ((r : ℤ) * a j) / (r : ℤ) = a j :=
        Int.mul_ediv_cancel_left _ hr
      have hn : (r : ℤ) * a i ∈ momentExponents X := by
        refine ⟨mul_ne_zero hr hb, H, fun j => (r : ℤ) * a j, i, hi, rfl, ?_⟩
        rw [NoiseSymmetry.processMoment_liftProcessLaw, ite_eq_left (fun j _ => dvd_mul_right _ _)]
        simpa only [he] using hm
      have hd' := (dvd_powerIndex_iff X (powerIndex X)).mp dvd_rfl _ hn
      rw [hk', mul_dvd_mul_iff_left hr] at hd'
      exact hd'
    rw [hW] at hd
    simp [hk, Nat.dvd_one.mp hd]
  exact Nat.dvd_antisymm hback hdiv

private theorem fixed_lift (r : Positive) (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (t : ℝ) (η : Circle) :
    PhaseModelSpec.phaseModelLaw (.fixed r χ w t η) =
      NoiseSpec.liftProcessLaw r (poweredLaw χ w (PolynomialSpec.fixedPhasePositionLaw t η) FixedNoise) :=
  liftMarkedPhaseObserved _ _

private theorem moving_lift (r : Positive) (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (d : Positive) (β : ℝ) (ρ : ProbabilityMeasure Circle) :
    PhaseModelSpec.phaseModelLaw (.moving r χ w d β ρ) =
      NoiseSpec.liftProcessLaw r (poweredLaw χ w (PolynomialSpec.polynomialPhasePositionLaw d β) ρ) :=
  liftMarkedPhaseObserved _ _

private theorem haar_law : PhaseModelSpec.phaseModelLaw .haar = iid circleHaar := by
  apply Subtype.ext
  change (ResidueSpec.residueHaar.prod ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
    (iid circleHaar : Measure (Path Circle)))).map (Prod.snd ∘ Prod.snd) = _
  rw [← Measure.map_map measurable_snd measurable_snd]
  simp

private theorem fixedNoise_trivial : NoiseSpec.stabilizer FixedNoise = {1} := by
  ext v
  change NoiseSpec.rotateLaw v FixedNoise = FixedNoise ↔ v ∈ ({1} : Set Circle)
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    have he := congrArg ProbabilityMeasure.toMeasure h
    change (Measure.dirac (1 : Circle)).map (fun z => v * z) = Measure.dirac 1 at he
    simpa [Measure.map_dirac' (measurable_const_mul v), dirac_eq_dirac_iff] using he
  · rintro rfl
    apply Subtype.ext
    change Measure.map (fun z : Circle => 1 * z) _ = _
    simp

theorem phaseModelPowerIndex : phaseModelPowerIndexStatement := by
  intro a ha
  cases a with
  | haar =>
      exact (PowerLift.indexZeroIidHaar _).mpr haar_law
  | fixed r χ w t η =>
      rw [fixed_lift]
      exact lift_index r _ (observablePowerIndex
        (powered_repr χ w _ (Or.inl ⟨t, η, rfl⟩) FixedNoise) fixedNoise_trivial)
  | moving r χ w d β ρ =>
      rw [moving_lift]
      exact lift_index r _ (observablePowerIndex
        (powered_repr χ w _ (Or.inr ⟨d, β, rfl⟩) ρ) ha.2.2)

private abbrev rotatePath (v : Circle) (x : Path Circle) : Path Circle := fun h => v * x h

private theorem measurable_rotatePath (v : Circle) : Measurable (rotatePath v) :=
  Measurable.of_eval fun h => measurable_const.mul (measurable_pi_apply h)

private theorem haar_rotate (v : Circle) :
    MeasurePreserving (fun z : Circle => v * z) (circleHaar : Measure Circle) circleHaar := by
  let : (circleHaar : Measure Circle).IsMulLeftInvariant := by
    change (Measure.haarMeasure _).IsMulLeftInvariant
    infer_instance
  exact measurePreserving_mul_left _ v

theorem haarPhaseRotation : haarPhaseRotationStatement := by
  intro v
  rw [haar_law]
  apply Subtype.ext
  change Measure.map (rotatePath v) (Measure.infinitePi (fun _ : ℤ => (circleHaar : Measure Circle))) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => (haar_rotate v).measurable)]
  simp only [(haar_rotate v).map_eq]
  rfl

open private lowerAnglesExp measurable_evaluateLowerPhases
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PolynomialStationary

private theorem polynomial_rotate (d : Positive) (β : ℝ) (v : Circle) :
    MeasurePreserving (Prod.map id (rotatePath v))
      (PolynomialSpec.polynomialPhasePositionLaw d β : Measure (ℝ × Path Circle))
      (PolynomialSpec.polynomialPhasePositionLaw d β : Measure (ℝ × Path Circle)) := by
  classical
  let μ := (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (lowerPhaseHaar d)
  let F (x : ℝ × (Fin (d : ℕ) → Circle)) : ℝ × Path Circle :=
    (x.1, evaluateLowerPhases d β x.1 x.2)
  have hF : Measurable F := measurable_fst.prodMk (measurable_evaluateLowerPhases d β)
  have hlaw : Measure.map F μ = (PolynomialSpec.polynomialPhasePositionLaw d β : Measure (ℝ × Path Circle)) := by
    have h := (MeasurePreserving.id (PolynomialSpec.unitIntervalUniform : Measure ℝ)).prod
      (lowerAnglesExp d)
    change Measure.map F ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (lowerPhaseHaar d)) =
      Measure.map _ (PolynomialSpec.polynomialInputLaw d).toMeasure
    rw [← h.map_eq, Measure.map_map hF h.measurable]
    congr 1
    funext x
    exact Prod.ext rfl (funext fun i => evaluateLowerPhasesExp d β x.1 x.2 i)
  -- Rotating the coefficient of degree zero rotates the entire path.
  let a₀ : Fin (d : ℕ) := ⟨0, d.pos⟩
  let c (a : Fin (d : ℕ)) : Circle := if a = a₀ then v else 1
  have hc : MeasurePreserving (fun z : Fin (d : ℕ) → Circle => fun a => c a * z a)
      (lowerPhaseHaar d) (lowerPhaseHaar d) :=
    measurePreserving_pi _ _ fun a => haar_rotate (c a)
  let : SFinite (lowerPhaseHaar d) := inferInstanceAs
    (SFinite (Measure.pi (fun _ : Fin (d : ℕ) => (circleHaar : Measure Circle))))
  have hμ := (MeasurePreserving.id (PolynomialSpec.unitIntervalUniform : Measure ℝ)).prod hc
  rw [← hlaw]
  refine (hF.measurePreserving μ).of_semiconj hμ (fun x => Prod.ext rfl (funext fun i => ?_))
    (measurable_fst.prodMk ((measurable_rotatePath v).comp measurable_snd))
  change evaluateLowerPhases d β x.1 (fun a => c a * x.2 a) i =
    v * evaluateLowerPhases d β x.1 x.2 i
  unfold evaluateLowerPhases PolynomialStationarySpec.evaluateLowerPhases
  simp only [mul_zpow, Finset.prod_mul_distrib, mul_assoc]
  rw [Finset.prod_eq_single a₀]
  · simp [c, a₀]
  · intro a _ ha
    simp [c, ha]
  · simp

private theorem powered_rotate (χ : ResidueSpec.ModelCharacter) (w : Phase) (d : Positive)
    (β : ℝ) (ρ : ProbabilityMeasure Circle) (v : Circle) :
    (poweredLaw χ w (PolynomialSpec.polynomialPhasePositionLaw d β) ρ).map (rotatePath v) =
      poweredLaw χ w (PolynomialSpec.polynomialPhasePositionLaw d β) ρ := by
  let ν := PolynomialSpec.polynomialPhasePositionLaw d β
  let ξ := (iid ρ : Measure (Path Circle))
  let m := ResidueSpec.residueHaar.prod ((ν : Measure (ℝ × Path Circle)).prod ξ)
  let G (x : ProfiniteInt × ((ℝ × Path Circle) × Path Circle)) :=
    PhaseModelSpec.poweredPhaseWord χ w x.1 x.2.1.2 x.2.2
  have hG : Measurable G := (measurable_snd.comp measurable_snd).comp
    (measurablePoweredPhaseSample χ w)
  have hp : MeasurePreserving (Prod.map id (Prod.map (Prod.map id (rotatePath v)) id)) m m :=
    (MeasurePreserving.id ResidueSpec.residueHaar).prod
      ((polynomial_rotate d β v).prod (MeasurePreserving.id ξ))
  apply Subtype.ext
  change Measure.map (rotatePath v) (Measure.map (Prod.snd ∘ Prod.snd) (Measure.map _ m)) =
    Measure.map (Prod.snd ∘ Prod.snd) (Measure.map _ m)
  rw [Measure.map_map (measurable_snd.comp measurable_snd) (measurablePoweredPhaseSample χ w)]
  change Measure.map (rotatePath v) (Measure.map G m) = Measure.map G m
  exact ((hG.measurePreserving m).of_semiconj hp (fun x => by
    funext i
    change _ * (v * _) * _ = v * (_ * _ * _)
    ac_rfl) (measurable_rotatePath v)).map_eq

private theorem processMoment_rotate (X : ProcessLaw Circle) (v : Circle)
    (H : Finset ℤ) (a : ℤ → ℤ) :
    processMoment (X.map (rotatePath v)) H a =
      (∏ i ∈ H, (v : ℂ) ^ a i) * processMoment X H a := by
  unfold processMoment
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_rotatePath v).aemeasurable
    (ShiftLimits.continuous_circleMonomial H a).aestronglyMeasurable, ← integral_const_mul]
  congr 1
  funext x
  simp [circleMonomial, rotatePath, Circle.coe_mul, mul_zpow, Finset.prod_mul_distrib]

theorem movingPhaseRotation : movingPhaseRotationStatement := by
  intro r χ w d β ρ v
  rw [moving_lift]
  let W := poweredLaw χ w (PolynomialSpec.polynomialPhasePositionLaw d β) ρ
  apply (FourierTests.processLaw_eq_iff_moments _ _).mpr
  intro H a
  rw [processMoment_rotate, NoiseSymmetry.processMoment_liftProcessLaw]
  split_ifs with hd
  · have h := congrArg (fun μ => processMoment μ H (fun i => a i / (r : ℤ)))
      (powered_rotate χ w d β ρ (v ^ (r : ℕ)))
    change processMoment (W.map (rotatePath (v ^ (r : ℕ)))) H _ = processMoment W H _ at h
    rw [processMoment_rotate] at h
    convert h using 2
    apply Finset.prod_congr rfl
    intro i hi
    rw [Circle.coe_pow, ← zpow_natCast, ← zpow_mul, mul_comm,
      show ((r : ℕ) : ℤ) = (r : ℤ) by rfl, Int.ediv_mul_cancel (hd i hi)]
  · exact mul_zero _

open private fourierMoment_haar_of_ne_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerLift
open private circleLaw_eq_of_moments from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry

private theorem marginal_haar_of_rotate (X : ProcessLaw Circle) (h : ℤ)
    (hrot : ∀ v : Circle, X.map (rotatePath v) = X) :
    X.map (fun x => x h) = circleHaar := by
  apply circleLaw_eq_of_moments
  intro b
  by_cases hb : b = 0
  · simp [hb]
  have hhaar : NoiseSpec.fourierMoment circleHaar b = 0 := fourierMoment_haar_of_ne_zero hb
  change NoiseSpec.fourierMoment (X.map (fun x => x h)) b = NoiseSpec.fourierMoment circleHaar b
  rw [hhaar]
  let ν := X.map (fun x => x h)
  let v := Circle.exp (Real.pi / (b : ℝ))
  have hv : (v : ℂ) ^ b ≠ 1 := by
    rw [← Circle.coe_zpow, ne_eq, Circle.coe_eq_one]
    dsimp [v]
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hb)]
    exact Circle.exp_pi_ne_one
  have he : NoiseSpec.rotateLaw v ν = ν := by
    change ν.map (fun z => v * z) = ν
    rw [show ν = X.map (fun x => x h) by rfl,
      prob_map_comp _ (measurable_pi_apply h) (measurable_const_mul v)]
    change X.map ((fun x : Path Circle => x h) ∘ rotatePath v) = _
    rw [← prob_map_comp _ (measurable_rotatePath v) (measurable_pi_apply h), hrot v]
  have hm := NoiseSymmetry.fourierMoment_rotateLaw ν v b
  rw [he] at hm
  exact (mul_eq_zero.mp (show ((v : ℂ) ^ b - 1) * NoiseSpec.fourierMoment ν b = 0 by
    rw [sub_mul, one_mul, ← hm, sub_self])).resolve_left (sub_ne_zero.mpr hv)

private theorem powered_stationary (χ : ResidueSpec.ModelCharacter) (w : Phase)
    (ν : PositionLaw) (hν : IsModelPosition ν) (ρ : ProbabilityMeasure Circle) :
    Stationary (poweredLaw χ w ν ρ) := by
  obtain ⟨hA, _, he⟩ := powered_repr χ w ν hν ρ
  rw [he]
  exact stationary_pushforward _
    (((ShiftLimits.stationary_iff_measurePreserving _).mp hA).prod
      ((ShiftLimits.stationary_iff_measurePreserving _).mp (ShiftLimits.stationary_iid ρ)))
    ShiftLimits.measurable_multiplyPaths (fun _ => rfl)

private theorem stationary_marginal (W : ProcessLaw Circle) (hs : Stationary W) (i : ℤ) :
    W.map (fun x => x i) = W.map (fun x => x 0) := by
  have step (j : ℤ) : W.map (fun x => x (j + 1)) = W.map (fun x => x j) := by
    change W.map ((fun x : Path Circle => x j) ∘ shift) = _
    rw [← prob_map_comp _ ShiftLimits.measurable_shift (measurable_pi_apply j), hs]
  induction i using Int.induction_on with
  | zero => rfl
  | succ j ih => exact (step _).trans ih
  | pred j ih =>
      have h := step (- (j : ℤ) - 1)
      rw [sub_add_cancel] at h
      exact h.symm.trans ih

open private continuous_circleCharacter from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.FactorMoments

private theorem singleton_moment (X : ProcessLaw Circle) (h b : ℤ) :
    processMoment X {h} (fun _ => b) =
      NoiseSpec.fourierMoment (X.map (fun x => x h)) b := by
  simp only [processMoment, circleMonomial, Finset.prod_singleton]
  change _ = ∫ z : Circle, (z : ℂ) ^ b ∂(X.map (fun x => x h)).toMeasure
  have hz := continuous_circleCharacter b
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_pi_apply h).aemeasurable
    hz.aestronglyMeasurable]

private theorem fixed_marginal_nonhaar (r : Positive) (χ : ResidueSpec.ModelCharacter)
    (w : Phase) (t : ℝ) (η : Circle) (ha : IsAdmissiblePhaseModel (.fixed r χ w t η))
    (h : ℤ) : (PhaseModelSpec.phaseModelLaw (.fixed r χ w t η)).map (fun x => x h) ≠ circleHaar := by
  let m := orderOf χ.character
  let X := PhaseModelSpec.phaseModelLaw (.fixed r χ w t η)
  let ν := PolynomialSpec.fixedPhasePositionLaw t η
  let W := poweredLaw χ w ν FixedNoise
  obtain ⟨hm, _, _, hn⟩ := FixedMarginal.fixedMarginalMoment r χ w t η ha
  have hs := powered_stationary χ w ν (Or.inl ⟨t, η, rfl⟩) FixedNoise
  let b : ℤ := (r : ℤ) * (m : ℤ)
  have hb : b ≠ 0 := by
    change (r : ℤ) * (m : ℤ) ≠ 0
    exact mul_ne_zero (by exact_mod_cast r.ne_zero) (by exact_mod_cast hm.ne')
  have he (j : ℤ) :
      processMoment X {j} (fun _ => b) =
        NoiseSpec.fourierMoment (W.map (fun x => x j)) (b / (r : ℤ)) := by
    change processMoment (PhaseModelSpec.phaseModelLaw (.fixed r χ w t η)) _ _ = _
    rw [fixed_lift, NoiseSymmetry.processMoment_liftProcessLaw,
      ite_eq_left (fun _ _ => dvd_mul_right _ _)]
    exact singleton_moment W j _
  intro hh
  have hzero := (singleton_moment X h b).trans
    ((congrArg (fun μ => NoiseSpec.fourierMoment μ b) hh).trans (fourierMoment_haar_of_ne_zero hb))
  rw [he h, stationary_marginal W hs h, ← he 0] at hzero
  apply hn
  change processMoment X {0} (fun _ => b) = 0 at hzero
  simp only [processMoment, circleMonomial, Finset.prod_singleton] at hzero
  have hp (x : Path Circle) : (x 0 : ℂ) ^ b = (x 0 : ℂ) ^ ((r : ℕ) * m) := by
    simpa only [Nat.cast_mul] using (zpow_natCast (x 0 : ℂ) ((r : ℕ) * m))
  change (∫ x : Path Circle, (x 0 : ℂ) ^ b ∂(X : Measure (Path Circle))) = 0 at hzero
  simpa only [hp] using hzero

theorem phaseModelOneSiteHaar : phaseModelOneSiteHaarStatement := by
  intro a ha h
  cases a with
  | haar =>
      exact iff_true_intro (marginal_haar_of_rotate _ h haarPhaseRotation)
  | fixed r χ w t η =>
      exact iff_false_intro (fixed_marginal_nonhaar r χ w t η ha h)
  | moving r χ w d β ρ =>
      exact iff_true_intro (marginal_haar_of_rotate _ h (movingPhaseRotation r χ w d β ρ))

end
end ComplexShiftLimits
