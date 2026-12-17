import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.HiddenHaar
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MovingPower
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrescribedSupport
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DecidePowers
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerLift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ObservablePowers
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ComplexShiftLimits.HiddenHaar

open ShiftSpec ResidueSpec PolynomialSpec
open ShiftLimits.StructureSpec
open private rotatedNoiseLaw_rotate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StepApproximation
open private trivialCharacter trivialCharacter_star
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup
open private localCharacter_coe from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private stationary_pushforward from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground

noncomputable section

private theorem chord_energy_le (z : Circle) :
    ‖(1 : ℂ) - (z : ℂ)‖ ^ 2 ≤ (Complex.arg (z : ℂ)) ^ 2 := by
  let θ := Complex.arg (z : ℂ)
  have hz : Complex.exp (Complex.I * (θ : ℂ)) = (z : ℂ) := by
    rw [mul_comm]
    exact congrArg Subtype.val (Circle.exp_arg z)
  change ‖(1 : ℂ) - (z : ℂ)‖ ^ 2 ≤ θ ^ 2
  rw [norm_sub_rev, ← hz, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  have hs : |2 * Real.sin (θ / 2)| ≤ |θ| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := θ / 2)) (by norm_num : (0 : ℝ) ≤ 2)
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2

private theorem step_energy_bound {K : NoiseSpec.PartSize → Circle}
    (hK : NoiseSpec.IsIntervalStepMark K) {C : ℝ≥0}
    (hC : NoiseDataSpec.stepEnergy K ≤ (C : ℝ≥0∞)) :
    MovingPowerSpec.stepEnergy K ≤ (C : ℝ) := by
  rw [stepEnergyIntegral hK] at hC
  let g (x : ℝ) := ‖(1 : ℂ) - (NoiseSpec.extendMark (E := Circle) K x : ℂ)‖ ^ 2
  have hg : Measurable g :=
    (measurable_const.sub (continuous_subtype_val.measurable.comp (measurableExtendMark hK))).norm.pow_const 2
  let D := Ioc (0 : ℝ) 1
  have hdensity : Measurable (fun x : D => ENNReal.ofReal ((x : ℝ)⁻¹)) :=
    measurable_subtype_coe.inv.ennreal_ofReal
  let F (x : D) := ENNReal.ofReal (g x)
  have hF : Measurable F := (hg.comp measurable_subtype_coe).ennreal_ofReal
  have hle : (∫⁻ x, F x ∂NoiseDataSpec.sizeIntensity) ≤ (C : ℝ≥0∞) :=
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
      change ‖(1 : ℂ) - (NoiseSpec.extendMark (E := Circle) K x : ℂ)‖ ^ 2 ≤ _
      rw [show NoiseSpec.extendMark K (x : ℝ) = K x from dite_eq_left x.property]
      exact chord_energy_le (K x))).trans hC
  have he : (∫⁻ x in D, ENNReal.ofReal (g x / x)) =
      ∫⁻ x, F x ∂NoiseDataSpec.sizeIntensity := by
    rw [NoiseDataSpec.sizeIntensity, lintegral_withDensity_eq_lintegral_mul _ hdensity hF,
      ← lintegral_subtype_comap measurableSet_Ioc]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (g x / ↑x) = ENNReal.ofReal ((x : ℝ)⁻¹) * ENNReal.ofReal (g x)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr x.property.1.le), div_eq_mul_inv, mul_comm]
  rw [MovingPowerSpec.stepEnergy, integral_eq_lintegral_of_nonneg_ae]
  · change (∫⁻ x in D, ENNReal.ofReal (g x / x)).toReal ≤ _
    rw [he]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hle
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact div_nonneg (sq_nonneg _) hx.1.le
  · exact (hg.div measurable_id).aestronglyMeasurable

private theorem bounded_steps {ρ : ProbabilityMeasure Circle}
    (hr : PrescribedSupportSpec.IsRepresentedWithoutJumps ρ) :
    ∃ (K : ℕ → NoiseSpec.PartSize → Circle) (c : ℕ → Circle),
      (∀ j, NoiseSpec.IsIntervalStepMark (K j)) ∧
      Tendsto (fun j => NoiseSpec.rotateLaw (c j) (NoiseSpec.stepNoiseLaw (K j))) atTop (𝓝 ρ) ∧
      (∃ C : ℝ, ∀ j, MovingPowerSpec.stepEnergy (K j) ≤ C) := by
  obtain ⟨μ, γ, κ, inst, Q, J, hμ, hκ, hQ, hJ, rfl⟩ := hr
  let := inst
  obtain ⟨K, v, hK, ⟨C, hC⟩, hlim⟩ := stepApproximation μ 0 hμ
  have h := stepMarkedLimit K hK ⟨C, hC⟩ μ 0 v hlim κ Q J hκ hQ hJ
  let c := γ * v⁻¹
  have hc : Continuous (fun z : Circle => c * z) := continuous_const.mul continuous_id
  have he := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hc
  have hγ : c * v = γ := by simp [c, mul_assoc]
  refine ⟨K, fun _ => c, hK, ?_, C, fun j => step_energy_bound (hK j) (hC j)⟩
  change Tendsto _ _ (𝓝 (NoiseSpec.rotateLaw c (NoiseDataSpec.rotatedNoiseLaw v J κ Q))) at he
  have heq : NoiseSpec.rotateLaw c (NoiseDataSpec.rotatedNoiseLaw v J κ Q) =
      NoiseDataSpec.rotatedNoiseLaw γ J κ Q :=
    (rotatedNoiseLaw_rotate c v J κ Q hQ).trans
      (congrArg (fun u => NoiseDataSpec.rotatedNoiseLaw u J κ Q) hγ)
  rw [heq] at he
  exact he

private theorem phase_one_admissible : AdmissiblePhase (1 : Phase) := by
  simp [ResidueSpec.AdmissiblePhase, ResidueSpec.SquareSummablePrimeWeights,
    ResidueSpec.principalAngle, ShiftLimits.Phase.one_eval]

private theorem local_factor_one :
    ∀ᵐ z ∂residueHaar, localFactorPath trivialCharacter (1 : Phase) z = fun _ => 1 := by
  have hsum (n : ℕ) : ResidueSpec.centredPrimeSum (ResidueSpec.principalAngle (1 : Phase)) n = fun _ => 0 := by
    funext z
    simp [ResidueSpec.centredPrimeSum, ResidueSpec.principalAngle, ShiftLimits.Phase.one_eval]
  have ht : TendstoInMeasure residueHaar (ResidueSpec.centredPrimeSum
      (ResidueSpec.principalAngle (1 : Phase))) atTop (fun _ => 0) := by
    rw [funext hsum]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have h0 := tendstoInMeasure_ae_unique
    (centredSeriesLimit _ ⟨_, measurable_const, ht⟩) ht
  have hc (z : ProfiniteInt) : localCharacter trivialCharacter z = 1 := by
    let : NeZero (trivialCharacter.level : ℕ) := ⟨trivialCharacter.level.ne_zero⟩
    have hr : ResidueSpec.residue (trivialCharacter.level : ℕ)
        (ResidueSpec.stripConductor trivialCharacter z) = 1 :=
      Subsingleton.elim (α := ZMod 1) _ _
    have hu : IsUnit (ResidueSpec.residue (trivialCharacter.level : ℕ)
        (ResidueSpec.stripConductor trivialCharacter z)) := hr ▸ isUnit_one
    apply Subtype.ext
    rw [localCharacter_coe, ite_eq_left hu]
    change (1 : DirichletCharacter ℂ 1) _ = 1
    rw [hr]
    exact map_one (1 : DirichletCharacter ℂ 1)
  have hshift (h : ℤ) : ∀ᵐ z ∂residueHaar,
      centredSeries (ResidueSpec.principalAngle (1 : Phase)) (translate h z) = 0 := by
    have hm : MeasurePreserving (translate h) residueHaar residueHaar := by
      change MeasurePreserving (fun z : ProfiniteInt => z + diagonal h) residueHaar residueHaar
      simpa only [add_comm] using ResidueHaar.translationInvariant (diagonal h)
    exact hm.quasiMeasurePreserving.ae_eq_comp h0
  filter_upwards [ae_all_iff.mpr hshift] with z hz
  funext h
  simp [ResidueSpec.localFactorPath, ResidueSpec.localFactor, hc, hz h]

private theorem hidden_model (ρ : ProbabilityMeasure Circle) :
    IsNoiseRepresentation
      ((MovingPowerSpec.movingLaw trivialCharacter 1 1 1 ρ).map (fun x => x.2.2))
      (polynomialPhaseLaw 1 1) ρ := by
  let ν := polynomialPhasePositionLaw (1 : Positive) 1
  let G := (ShiftLimits.ProcessSpec.iid ρ : Measure (Path Circle))
  let P := (ν : Measure (ℝ × Path Circle))
  let f : ProfiniteInt × ((ℝ × Path Circle) × Path Circle) → Path Circle :=
    fun x => PhaseModelSpec.poweredPhaseWord trivialCharacter 1 x.1 x.2.1.2 x.2.2
  let q : (ℝ × Path Circle) × Path Circle → Path Circle :=
    fun x => multiplyPaths (x.1.2, x.2)
  have hf : Measurable f :=
    measurable_snd.snd.comp (measurablePoweredPhaseSample trivialCharacter 1)
  have hm : Measurable multiplyPaths :=
    measurable_pi_iff.mpr fun h =>
      ((measurable_pi_apply h).comp measurable_fst).mul
        ((measurable_pi_apply h).comp measurable_snd)
  have hq : Measurable q := hm.comp (measurable_fst.snd.prodMk measurable_snd)
  have hP : ν.map Prod.snd = polynomialPhaseLaw 1 1 := polynomialPhasePositionLaw_snd _ _
  have hs : ShiftLimits.ProcessSpec.Stationary (polynomialPhaseLaw 1 1) := by
    rw [← hP]
    exact stationary_pushforward _ (polynomialPhasePositionStationary 1 1 1) measurable_snd
      (fun _ => rfl)
  refine ⟨hs, polynomialPhaseEntropyZero 1 1, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  change ((residueHaar.prod (P.prod G)).map _).map (fun x : ProfiniteInt × ℝ × Path Circle => x.2.2) =
    (((polynomialPhaseLaw 1 1 : ProcessLaw Circle) : Measure (Path Circle)).prod G).map
      multiplyPaths
  rw [Measure.map_map measurable_snd.snd (measurablePoweredPhaseSample _ _)]
  change (residueHaar.prod (P.prod G)).map f = _
  have ha : f =ᵐ[residueHaar.prod (P.prod G)] q ∘ Prod.snd := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf (hq.comp measurable_snd))).mpr
    filter_upwards [local_factor_one] with z hz
    exact Eventually.of_forall fun x => funext fun h => by
      simp [f, q, PhaseModelSpec.poweredPhaseWord, multiplyPaths, hz]
  rw [Measure.map_congr ha, ← Measure.map_map hq measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]
  have hpmap : P.map Prod.snd = (polynomialPhaseLaw 1 1 : Measure (Path Circle)) :=
    congrArg ProbabilityMeasure.toMeasure hP
  have hprod : (P.map Prod.snd).prod G = (P.prod G).map (Prod.map Prod.snd id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map P G measurable_snd measurable_id
  rw [← hpmap, hprod, Measure.map_map hm (measurable_snd.prodMap measurable_id)]
  rfl

private theorem model_index (ρ : ProbabilityMeasure Circle) (r : ℕ)
    (hρ : {b | NoiseSpec.fourierMoment ρ b ≠ 0} = (AddSubgroup.zmultiples (r : ℤ) : Set ℤ)) :
    PowerIndexSpec.powerIndex
      ((MovingPowerSpec.movingLaw trivialCharacter 1 1 1 ρ).map (fun x => x.2.2)) = r := by
  let X := (MovingPowerSpec.movingLaw trivialCharacter 1 1 1 ρ).map (fun x => x.2.2)
  have hb (b : ℤ) (hne : b ≠ 0) :
      b ∈ PowerIndexSpec.momentExponents X ↔ (r : ℤ) ∣ b := by
    rw [observableExponents (hidden_model ρ) b hne, ← Int.mem_zmultiples_iff]
    exact Set.ext_iff.mp hρ b
  have h₁ : r ∣ PowerIndexSpec.powerIndex X :=
    (dvd_powerIndex_iff X r).mpr fun b h => (hb b h.1).mp h
  have h₂ : PowerIndexSpec.powerIndex X ∣ r := by
    by_cases hr : r = 0
    · simp [hr]
    · have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr
      have h := (dvd_powerIndex_iff X (PowerIndexSpec.powerIndex X)).mp (dvd_refl _) _
        ((hb r hr').mpr (dvd_refl _))
      exact_mod_cast h
  exact Nat.dvd_antisymm h₂ h₁

theorem prescribedIndex : HiddenHaarSpec.prescribedIndexStatement := by
  classical
  intro r
  obtain ⟨ρ, hρ, _, hsupport⟩ := prescribedSupport
    (AddSubgroup.zmultiples (r : ℤ) : Set ℤ) (AddSubgroup.zero_mem _) (fun b => by simp)
  obtain ⟨K, c, hK, hc, hE⟩ := bounded_steps hρ
  obtain ⟨f, N, t, _, hmono, _, hmarked, hscale, ht, C, hdelta⟩ :=
    MovingPower.boundedEnergyRealization trivialCharacter 1 phase_one_admissible 1 1 ρ K c hK hc hE
      univ (fun B => ⟨B + 1, mem_univ _, (PNat.lt_add_one_iff.mpr le_rfl)⟩) 0 (fun _ => 1)
  have hrat : Tendsto (fun j => t j / ((N j : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using hscale.2
  have ht' j : t j ≤ ((N j : ℕ) : ℝ) := by
    simpa [OldPrimesSpec.targetTime] using ht j
  have hd j : delta (N j : ℕ) f (twist (t j)) ≤ C := by
    simpa [trivialCharacter_star] using hdelta j
  have ha : ApproximationSpec.IsFixedCharacterApproximation f N trivialCharacter t := by
    refine ⟨hmarked.1, max C 1, ?_⟩
    filter_upwards [hrat.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j hpos
    refine ⟨?_, ?_⟩
    · simpa [trivialCharacter_star] using (hd j).trans (le_max_left C 1)
    · have hn : (1 : ℝ) ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).property
      have htn : 0 ≤ t j := le_of_lt ((div_pos_iff_of_pos_right (by linarith [hn])).mp hpos)
      rw [abs_of_nonneg htn]
      have hpow : ((N j : ℕ) : ℝ) ≤ ((N j : ℕ) : ℝ) ^ max C 1 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn (le_max_right C 1)
      exact (ht' j).trans hpow
  obtain ⟨s, hs, hdec⟩ := extractSimultaneousPowerDecisions f N hmarked.1
  have hpos : (1 : Positive) ∈ DecisionDataSpec.decidedPowers f (N ∘ s) := by
    apply (decidedPower_iff_hasFixedCharacterApproximation hdec 1).mpr
    obtain ⟨_, A, hA⟩ := ha
    refine ⟨trivialCharacter, t ∘ s, hdec.1, A, ?_⟩
    simpa only [Function.comp_apply, PNat.val_ofNat, pow_one] using hs.tendsto_atTop.eventually hA
  let X := (MovingPowerSpec.movingLaw trivialCharacter 1 1 1 ρ).map (fun x => x.2.2)
  have hlim : IsOrdinaryShiftLimitAlong (fun n => f (n : ℕ)) (N ∘ s) X := by
    change ShiftSpec.IsShiftLimitAlong (fun _ => ShiftSpec.extend (fun n => f (n : ℕ))) (N ∘ s) X
    rw [phaseExtension f]
    refine ⟨hdec.1, ?_⟩
    have hp : Continuous (fun x : ProfiniteInt × ℝ × Path Circle => x.2.2) :=
      continuous_snd.comp continuous_snd
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmarked.2 hp
    change Tendsto (fun j => ShiftSpec.empiricalLaw f.circleExtend (N (s j))) atTop (𝓝 X)
    refine (hm.comp hs.tendsto_atTop).congr' (Eventually.of_forall fun j => ?_)
    exact markedMarginal f.circleExtend (N (s j))
  have hfirst : ∃ h : (DecisionDataSpec.decidedPowers f (N ∘ s)).Nonempty,
      DecisionDataSpec.firstDecidedPower f (N ∘ s) h = 1 :=
    ⟨⟨1, hpos⟩, (PNat.find_eq_one _).mpr hpos⟩
  exact ⟨f, N ∘ s, t ∘ s, X, hmono.comp hs, hdec, hfirst, hrat.comp hs.tendsto_atTop,
    fun j => ht' (s j), ⟨C, fun j => hd (s j)⟩, hlim, model_index ρ r hsupport⟩

theorem iidHaar : HiddenHaarSpec.iidHaarStatement := by
  obtain ⟨f, N, t, X, hmono, _, _, hrat, ht, hd, hlim, hindex⟩ := prescribedIndex 0
  exact ⟨f, N, t, hmono, hrat, ht, hd, (PowerLift.indexZeroIidHaar X).mp hindex ▸ hlim⟩

end
end ComplexShiftLimits.HiddenHaar
