import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FullFixed
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentreRotation
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.FullFixed

open ShiftSpec ResidueSpec ApproximationSpec RadialSpec PhaseModelSpec ComplexModelSpec
open ComplexNecessitySpec
open ShiftLimits.ProcessSpec (shiftedRow)

noncomputable section

open private map_map_proba marked_boundary from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
open private tendsto_map_parameter from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift
open private observation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
open private centreZero positiveSequence convergesOfFiniteCluster from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactLimits
open private fixed_source_top from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient

private theorem phase_reconstruct (f : Positive → ℂ) (g : Phase)
    (hf : IsCompletelyMultiplicative f)
    (hg : ∀ (p : Nat.Primes), f ⟨p.val, p.property.pos⟩ ≠ 0 →
      (g p.val : ℂ) = f ⟨p.val, p.property.pos⟩ / (‖f ⟨p.val, p.property.pos⟩‖ : ℂ))
    (n : Positive) : f n = (‖f n‖ : ℂ) * (g n.val : ℂ) := by
  refine Nat.recOnMul (motive := fun k => ∀ hk : 0 < k,
    f ⟨k, hk⟩ = (‖f ⟨k, hk⟩‖ : ℂ) * (g k : ℂ)) ?_ ?_ ?_ ?_ n.val n.pos
  · omega
  · intro _
    change f 1 = _
    by_cases hz : f 1 = 0
    · simp [hz]
    · have h1 : f 1 = 1 := mul_right_cancel₀ hz (by simpa using (hf 1 1).symm)
      simp [h1]
  · intro p hp h
    by_cases hz : f ⟨p, h⟩ = 0
    · simp [hz]
    · rw [hg ⟨p, hp⟩ hz]
      have hn : (‖f (⟨p, h⟩ : Positive)‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      field_simp
  · intro p q ihp ihq hpq
    have hp := Nat.pos_of_ne_zero (Nat.ne_zero_of_mul_ne_zero_left hpq.ne')
    have hq := Nat.pos_of_ne_zero (Nat.ne_zero_of_mul_ne_zero_right hpq.ne')
    rw [show f ⟨p * q, hpq⟩ = f ⟨p, hp⟩ * f ⟨q, hq⟩ from
      hf (⟨p, hp⟩ : Positive) (⟨q, hq⟩ : Positive),
      norm_mul, Complex.ofReal_mul, ShiftLimits.Phase.map_mul _ hp hq, Circle.coe_mul]
    nth_rw 1 [ihp hp, ihq hq]
    ring

private theorem radial_of_marked_phase (f : Positive → ℂ) (g : Phase)
    (hf : IsCompletelyMultiplicative f)
    (hreconstruct : ∀ n : Positive, f n = (‖f n‖ : ℂ) * (g n.val : ℂ))
    (N : ℕ → Positive) (μ : MarkedLaw Circle) (ℓ : ℝ)
    (ha : AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f))
    (hc : Tendsto (fun j => radialCentre (badPrimeSet f) (goodPrimeLogs f) (N j)) atTop (𝓝 ℓ))
    (hφ : IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N μ) :
    IsMarkedShiftLimitAlong (fun _ => extend f) N
      (ComplexModelSpec.radialPhaseMarkedLaw (badPrimeSet f) (goodPrimeLogs f) ℓ μ) := by
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  let A := MarkedPhaseSample
  let : PolishSpace A := by
    change PolishSpace (ProfiniteInt × (ℝ × Path Circle))
    let : PolishSpace Circle := by constructor
    constructor
  let R := (A × ProfiniteInt) × Path (ℝ × ℝ)
  let x (j n : ℕ) : A := ((n : ProfiniteInt), (n : ℝ) / ((N j : ℕ) : ℝ),
    shiftedRow g.circleExtend n)
  let duplicate : A → A × ProfiniteInt := fun y => (y, y.1)
  have hd : Continuous duplicate := continuous_id.prodMk continuous_fst
  have hx : Tendsto (fun j => (uniformPrefix (N j)).map (fun n => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 (μ.map duplicate)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hφ.2 hd
    change Tendsto (fun j => ((uniformPrefix (N j)).map (x j)).map duplicate) atTop _ at h
    rw [show (fun j => ((uniformPrefix (N j)).map (x j)).map duplicate) =
      (fun j => (uniformPrefix (N j)).map (fun n => (x j n, (n : ProfiniteInt)))) from
        funext fun j => map_map_proba _ (measurable_of_countable _) hd.measurable] at h
    exact h
  obtain ⟨hm, hp⟩ := RadialLimit.normRadialData f hf
  have hj := RadialLimit.adjoinRadial N x (μ.map duplicate) (fun n => ‖f n‖) B a hm hp ha hφ.1 hx
  let assemble : ℝ × R → ProfiniteInt × ℝ × Path ℂ :=
    fun p => (p.2.1.1.1, p.2.1.1.2.1, fun h =>
      ((Real.exp p.1 * (p.2.2 h).2 : ℝ) : ℂ) * (p.2.1.1.2.2 h : ℂ))
  have hAssemble : Continuous assemble := by
    refine continuous_snd.fst.fst.fst.prodMk (continuous_snd.fst.fst.snd.fst.prodMk
      (continuous_pi fun h => ?_))
    exact (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp continuous_fst).mul
      ((continuous_apply h).comp continuous_snd.snd).snd)).mul
      (continuous_subtype_val.comp ((continuous_apply h).comp continuous_snd.fst.fst.snd.snd))
  have h := tendsto_map_parameter hj hc hAssemble
  let row (j : ℕ) (i : ℤ) : ℂ :=
    ((Real.exp (radialCentre B a (N j)) *
      (RadialLimitSpec.normalizedObservation (fun n => ‖f n‖) B a (N j) i).2 : ℝ) : ℂ) *
      (g.circleExtend i : ℂ)
  have hh : IsMarkedShiftLimitAlong row N (ComplexModelSpec.radialPhaseMarkedLaw B a ℓ μ) := by
    refine ⟨hφ.1, ?_⟩
    have hasm (r : ℝ) : Measurable (fun y : R => assemble (r, y)) :=
      (hAssemble.comp (continuous_const.prodMk continuous_id)).measurable
    have hobs : Measurable (fun y : A × ProfiniteInt => (y, RadialLimitSpec.radialObservation B a y.2)) :=
      measurable_id.prodMk ((observation_measurable B a).comp measurable_snd)
    rw [map_map_proba _ hobs (hasm ℓ), map_map_proba _ hd.measurable ((hasm ℓ).comp hobs)] at h
    refine h.congr' (.of_forall fun j => ?_)
    exact map_map_proba _ (measurable_of_countable _) (hasm _)
  apply marked_boundary N row _ _ hh
  intro j i hi
  simp only [row, RadialLimitSpec.normalizedObservation, ShiftSpec.extend, dite_eq_left hi]
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact (hreconstruct ⟨i.toNat, by omega⟩).symm

private theorem fixed_subsequence (f : Positive → ℂ) (g : Phase) (e : Positive)
    (χ : ModelCharacter) (w : Phase) (t ℓ : ℝ)
    (hf : IsCompletelyMultiplicative f)
    (hreconstruct : ∀ n : Positive, f n = (‖f n‖ : ℂ) * (g n.val : ℂ))
    (he : exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ))
    (hp : IsExactPretence (g ^ (e : ℕ)) χ w t)
    (ha : AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f))
    (hc : Tendsto (radialCentre (badPrimeSet f) (goodPrimeLogs f)) atTop (𝓝 ℓ))
    (N : ℕ → Positive) (η : Circle) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hη : Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η)) :
    let B := badPrimeSet f
    let a := goodPrimeLogs f
    let phase := PhaseModelData.fixed e χ (eraseBadPhase B w) t
      (η * Circle.exp (-badAngleCentre B w))
    IsAdmissibleComplexModel (.nonzero B a ℓ phase) ∧
      IsOrdinaryShiftLimitAlong f N (ComplexModelSpec.complexModelLaw (.nonzero B a ℓ phase)) := by
  let raw := PhaseModelData.fixed e χ w t η
  have hadm : IsAdmissiblePhaseModel raw := ⟨hp.1, ⟨N, hN, hη⟩⟩
  have hmark := ExactLimits.markedLimit g e χ w t he hp N η hN hη
  have hr := radial_of_marked_phase f g hf hreconstruct N (PhaseModelSpec.phaseModelMarkedLaw raw) ℓ ha (hc.comp hN) hmark
  obtain ⟨phase, hphase, hnorm, rfl⟩ :=
    normalizeComplexPhase (badPrimeSet f) (goodPrimeLogs f) ℓ N raw ha hadm hN (hc.comp hN) hη
  rw [hnorm] at hr
  refine ⟨⟨ha, hphase⟩, hN, ?_⟩
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hr.2 continuous_snd.snd
  exact h.congr' (.of_forall fun j => ComplexShiftLimits.markedMarginal _ _)

open private centreAngle_step from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentreRotation

private theorem centre_steps (w : Phase) :
    Tendsto (fun n => dist (centreRotation w (n + 1)) (centreRotation w n)) atTop (𝓝 0) := by
  have h := ((Circle.exp.continuous.continuousAt (x := (0 : ℝ))).tendsto.comp
    (centreAngle_step w)).dist (tendsto_const_nhds (x := (1 : Circle)))
  rw [Circle.exp_zero, dist_self] at h
  refine h.congr' (.of_forall fun n => ?_)
  change dist (Circle.exp (_ - _)) 1 =
    dist (centreRotation w (n + 1)) (centreRotation w n)
  rw [Circle.exp_sub]
  change dist ((centreRotation w (n + 1) / centreRotation w n : Circle) : ℂ)
      ((1 : Circle) : ℂ) = dist (centreRotation w (n + 1) : ℂ) (centreRotation w n : ℂ)
  rw [Circle.coe_div, Circle.coe_one, dist_eq_norm, dist_eq_norm,
    div_sub_one (Circle.coe_ne_zero _), norm_div, Circle.norm_coe, div_one]

private theorem fixed_ergodic (B : Set Nat.Primes) (a : RadialLogWeights B)
    (ℓ : ℝ) (e : Positive) (χ : ModelCharacter) (w : Phase) (η : Circle)
    (ha : IsAdmissibleComplexModel (.nonzero B a ℓ (.fixed e χ w 0 η))) :
    Ergodic (shift : Path ℂ → Path ℂ)
      (ComplexModelSpec.complexModelLaw (.nonzero B a ℓ (.fixed e χ w 0 η)) : Measure (Path ℂ)) := by
  obtain ⟨M, ρ, _, _, hlaw⟩ := complexModelUsesMask B a ℓ (.fixed e χ w 0 η) ha
  rw [hlaw]
  have hdir : (ComplexAsMaskSpec.complexTopLaw (.fixed 0 η) : Measure Circle) =
      Measure.dirac η := by
    rw [fixed_source_top]
    exact fixedTopZero η
  have hm : (AbstractMaskSpec.maskLaw M e ρ 0 (ComplexAsMaskSpec.complexTopLaw (.fixed 0 η)) :
      Measure (Path ℂ)) = (AbstractMaskSpec.frozenMaskLaw M e ρ 0 η : Measure (Path ℂ)) := by
    ext U hU
    rw [maskLawMixture M e ρ 0 _ hU, hdir, lintegral_dirac]
  rw [hm]
  exact (LeadingErgodic.frozenErgodic M e ρ 0 η (Or.inl rfl)).2

theorem fullConvergence : FullFixedSpec.fullFixedStatement := by
  intro f g e χ w t ℓ hf hg he hp B a ha hc
  let v := Circle.exp (-badAngleCentre B w)
  let w' := eraseBadPhase B w
  let phase (η : Circle) := PhaseModelData.fixed e χ w' t (η * v)
  let law (η : Circle) := ComplexModelSpec.complexModelLaw (.nonzero B a ℓ (phase η))
  let C := cutoffClusterSet (fixedPhaseCentre w t)
  have limitFor (η : Circle) (hη : η ∈ C) :
      IsAdmissibleComplexModel (.nonzero B a ℓ (phase η)) ∧
      law η ∈ shiftLimitSet (extend f) := by
    obtain ⟨N, hN, hcentre⟩ := hη
    obtain ⟨hadm, hlim⟩ := fixed_subsequence f g e χ w t ℓ hf
      (phase_reconstruct f g hf hg) he hp ha hc N η hN hcentre
    exact ⟨hadm, N, hlim.1, hlim.2⟩
  have sufficiency (ht : t = 0) (c : Circle)
      (hcentre : Tendsto (centreRotation w) atTop (𝓝 c)) :
      IsAdmissibleComplexModel (.nonzero B a ℓ (phase c)) ∧
        IsFullShiftLimit (extend f) (law c) := by
    have along (N : ℕ → Positive) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
        IsAdmissibleComplexModel (.nonzero B a ℓ (phase c)) ∧
          IsOrdinaryShiftLimitAlong f N (law c) := by
      apply fixed_subsequence f g e χ w t ℓ hf (phase_reconstruct f g hf hg) he hp ha hc N c hN
      rw [ht]
      simp only [centreZero]
      exact hcentre.comp hN
    refine ⟨(along _ (tendsto_PNat_val_atTop_atTop.comp positiveSequence)).1, ?_⟩
    apply tendsto_of_subseq_tendsto
    intro N hN
    exact ⟨id, (along N (tendsto_PNat_val_atTop_atTop.comp hN)).2.2⟩
  constructor
  · constructor
    · rintro ⟨X, hX⟩
      obtain ⟨c, σ, hσ, hconv⟩ := CompactSpace.tendsto_subseq
        (fun n => fixedPhaseCentre w t (Nat.succPNat n))
      have hcC : c ∈ C := ⟨Nat.succPNat ∘ σ,
        tendsto_PNat_val_atTop_atTop.comp (positiveSequence.comp hσ.tendsto_atTop), hconv⟩
      have hlaw (η : Circle) (hη : η ∈ C) : law η = X := by
        obtain ⟨N, hN, hlimit⟩ := (limitFor η hη).2
        have hN' : Tendsto N atTop atTop :=
          tendsto_atTop.mpr fun b => hN.eventually_ge_atTop (b : ℕ)
        exact tendsto_nhds_unique hlimit (hX.comp hN')
      let H := CosetTestSpec.comparisonPhases B 0 χ χ w' w'
      have hC : C.Finite := ((comparisonPhasesFinite B 0 χ χ w' w').image (fun ξ => ξ * c)).subset
        fun η hη => by
          have heq := (hlaw c hcC).trans (hlaw η hη).symm
          have h := (Quotient.equalityOfLaws _ _ (limitFor c hcC).1 (limitFor η hη).1).mp heq
          have htop : QuotientSpec.TopPowerAgreement B χ χ w' w'
              (.fixed t (c * v)) (.fixed t (η * v)) := h.2.2.2.2.2
          have hx := ((Quotient.topParameters B χ χ w' w' (.fixed t (c * v))
            (.fixed t (η * v)) rfl (fun _ _ => rfl)).mp htop).2
          have hratio : η / c ∈ H := by
            change (η * v) / (c * v) ∈ H at hx
            simpa only [mul_div_mul_right_eq_div] using hx
          exact ⟨η / c, hratio, div_mul_cancel _ _⟩
      have ht : t = 0 := by
        by_contra h
        have hU : C = Set.univ := twistedCentreCluster w hp.1 t h
        have hI : (Set.univ : Set Circle).Infinite :=
          ((Set.Icc_infinite Real.pi_pos).image
            (Circle.exp_injOn_Icc (by linarith [Real.pi_pos]))).mono (Set.subset_univ _)
        exact hI (hU ▸ hC)
      refine ⟨ht, ?_⟩
      let x (n : ℕ) := centreRotation w (n + 1)
      have hx (y : Circle) (hy : ∃ ns : ℕ → ℕ, Tendsto ns atTop atTop ∧
          Tendsto (x ∘ ns) atTop (𝓝 y)) : y ∈ C := by
        obtain ⟨ns, hns, hy⟩ := hy
        refine ⟨Nat.succPNat ∘ ns,
          tendsto_PNat_val_atTop_atTop.comp (positiveSequence.comp hns), ?_⟩
        simp only [ht, centreZero]
        exact hy
      obtain ⟨z, hz⟩ := convergesOfFiniteCluster x C hC hx
        ((centre_steps w).comp (tendsto_add_atTop_nat 1))
      refine ⟨z, (hz.comp (tendsto_sub_atTop_nat 1)).congr' ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      change centreRotation w (n - 1 + 1) = centreRotation w n
      rw [Nat.sub_add_cancel hn]
    · rintro ⟨ht, c, hcentre⟩
      exact ⟨law c, (sufficiency ht c hcentre).2⟩
  · intro c ht hcentre
    obtain ⟨h, hl⟩ := sufficiency ht c hcentre
    have h' : IsAdmissibleComplexModel (.nonzero B a ℓ (.fixed e χ w' 0 (c * v))) := by
      simpa only [phase, ht] using h
    refine ⟨h', ?_, fixed_ergodic B a ℓ e χ w' (c * v) h'⟩
    simpa only [law, phase, ht] using hl

end
end ComplexShiftLimits.FullFixed
