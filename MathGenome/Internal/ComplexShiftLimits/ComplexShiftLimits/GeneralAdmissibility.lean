import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralAdmissibility
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BadPrimes
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CorrectionLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Concentration
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace ComplexShiftLimits

open ConcentrationFrequenciesSpec (additiveValue)
open CorrectionLimit (shiftedCorrection)
open private prefix_shift_le from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CorrectionLimit

noncomputable section

private def annulus (h : ℤ) (r : ℝ) : Set (Path ℂ) :=
  {x | Real.exp (-r) < ‖x h‖ ∧ ‖x h‖ < Real.exp r}

private theorem annulus_open (h : ℤ) (r : ℝ) : IsOpen (annulus h r) :=
  (isOpen_lt continuous_const (continuous_apply h).norm).inter
    (isOpen_lt (continuous_apply h).norm continuous_const)

/-- Countably many bounded annuli at the individual sites cover the nonzero paths. -/
private theorem positive_annulus (μ : ProcessLaw ℂ) (hμ : μ ≠ BadPrimesSpec.zeroLaw) :
    ∃ (h : ℤ) (r : ℝ), 0 < r ∧ 0 < (μ : Measure (Path ℂ)).real (annulus h r) := by
  let G : ℤ × ℕ → Set (Path ℂ) := fun i => annulus i.1 ((i.2 : ℝ) + 1)
  have hcover : (⋃ i, G i) = ({(0 : Path ℂ)} : Set (Path ℂ))ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨h, k⟩, hk⟩ := mem_iUnion.mp hx
      intro hx0
      have hx0' : x = 0 := mem_singleton_iff.mp hx0
      subst x
      exact (Real.exp_pos _).not_gt (by simpa [G, annulus] using hk.1)
    · intro hx
      have hn : ∃ h, x h ≠ 0 := by
        by_contra! hh
        exact hx (mem_singleton_iff.mpr (funext hh))
      obtain ⟨h, hh⟩ := hn
      obtain ⟨k : ℕ, hk⟩ := exists_nat_gt |Real.log ‖x h‖|
      have hl : -((k : ℝ) + 1) < Real.log ‖x h‖ := by
        linarith [neg_abs_le (Real.log ‖x h‖)]
      have hu : Real.log ‖x h‖ < (k : ℝ) + 1 := by
        linarith [le_abs_self (Real.log ‖x h‖)]
      refine mem_iUnion.mpr ⟨(h, k), ?_⟩
      change Real.exp (-((k : ℝ) + 1)) < ‖x h‖ ∧ ‖x h‖ < Real.exp ((k : ℝ) + 1)
      rw [← Real.exp_log (norm_pos_iff.mpr hh)]
      exact ⟨Real.exp_lt_exp.mpr hl, Real.exp_lt_exp.mpr hu⟩
  have hp : (μ : Measure (Path ℂ)) (⋃ i, G i) ≠ 0 := by
    intro hz
    rw [hcover] at hz
    have hs : ∀ᵐ x ∂(μ : Measure (Path ℂ)), x ∈ ({0} : Set (Path ℂ)) :=
      ae_iff.mpr hz
    have hmass : (μ : Measure (Path ℂ)) {0} = 1 := by
      rw [← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem hs, measure_univ]
    apply hμ
    apply ProbabilityMeasure.toMeasure_injective
    change (μ : Measure (Path ℂ)) = Measure.dirac 0
    calc
      (μ : Measure (Path ℂ)) = (μ : Measure (Path ℂ)).restrict {0} :=
        (Measure.restrict_eq_self_of_ae_mem hs).symm
      _ = Measure.dirac 0 := by rw [Measure.restrict_singleton, hmass, one_smul]
  obtain ⟨⟨h, k⟩, hk⟩ := exists_measure_pos_of_not_measure_iUnion_null hp
  exact ⟨h, (k : ℝ) + 1, by positivity,
    ENNReal.toReal_pos hk.ne' (measure_ne_top _ _)⟩

private theorem prefix_annulus_mass (f : Positive → ℂ) (N : ℕ → Positive)
    (μ : ProcessLaw ℂ) (hlim : IsOrdinaryShiftLimitAlong f N μ)
    (hμ : μ ≠ BadPrimesSpec.zeroLaw) :
    ∃ (h : ℤ) (r δ : ℝ), 0 < r ∧ 0 < δ ∧
      ∀ᶠ j in atTop, δ ≤ (uniformPrefix (N j) : Measure ℕ).real
        {n | ShiftLimits.ProcessSpec.shiftedRow (extend f) n ∈ annulus h r} := by
  obtain ⟨h, r, hr, hp⟩ := positive_annulus μ hμ
  let δ := (μ : Measure (Path ℂ)).real (annulus h r) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlt : ENNReal.ofReal δ < (μ : Measure (Path ℂ)) (annulus h r) := by
    rw [← ofReal_measureReal (μ := (μ : Measure (Path ℂ))) (s := annulus h r)]
    apply (ENNReal.ofReal_lt_ofReal_iff hp).mpr
    dsimp [δ]
    linarith
  have hweak : Tendsto (fun j => empiricalLaw (extend f) (N j)) atTop (𝓝 μ) := hlim.2
  refine ⟨h, r, δ, hr, hδ, ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak (annulus_open h r)))] with j hj
  have hm := (uniformPrefix (N j)).map_apply'
    (measurable_of_countable (ShiftLimits.ProcessSpec.shiftedRow (extend f))).aemeasurable
    (annulus_open h r).measurableSet
  change ENNReal.ofReal δ < (↑((uniformPrefix (N j)).map
    (ShiftLimits.ProcessSpec.shiftedRow (extend f))) : Measure (Path ℂ)) (annulus h r) at hj
  rw [hm] at hj
  exact ((ENNReal.toReal_ofReal hδ.le).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) hj.le))

open Classical in
private def logIncrement (f : Positive → ℂ) (p : ℕ) : ℝ :=
  if hp : p.Prime then canonicalLogWeight f ⟨p, hp⟩ else 0

/-- The modulus factors into the correction modulus and the exponential
of the completely additive sum, even at zeros. -/
private theorem norm_factorization (f : Positive → ℂ) (hf : f 1 = 1)
    (hmul : IsMultiplicative f) (n : Positive) :
    ‖f n‖ = ‖extendPrimePowers (canonicalCorrection f) n‖ *
      Real.exp (additiveValue (logIncrement f) n.val) := by
  classical
  let F (p : ℕ) (k : ℕ) : ℂ := if hp : p.Prime then canonicalCorrection f ⟨p, hp⟩ k else 1
  let E (p : ℕ) (k : ℕ) : ℂ := if hp : p.Prime then
    radialPhasePower (canonicalLogWeight f) (canonicalPhase f) ⟨p, hp⟩ k else 1
  have hprod : f n = n.val.factorization.prod (fun p k => F p k * E p k) := by
    conv_lhs => rw [primePowerReconstruction f hf hmul]
    apply Finsupp.prod_congr
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    simp [F, E, hprime]
  have hE (p k : ℕ) : ‖E p k‖ = Real.exp ((k : ℝ) * logIncrement f p) := by
    by_cases hp : p.Prime
    · simp only [E, logIncrement, dite_eq_left hp, radialPhasePower,
        PowerCorrectionSpec.radialPhasePower, Complex.norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, Circle.norm_coe, one_pow, mul_one]
    · simp [E, logIncrement, hp]
  rw [hprod]
  change ‖∏ p ∈ n.val.factorization.support, F p (n.val.factorization p) *
    E p (n.val.factorization p)‖ = ‖∏ p ∈ n.val.factorization.support,
      F p (n.val.factorization p)‖ * Real.exp (∑ p ∈ n.val.factorization.support,
        (n.val.factorization p : ℝ) * logIncrement f p)
  rw [Finset.prod_mul_distrib, norm_mul, norm_prod, Real.exp_sum]
  congr 1
  rw [norm_prod]
  exact Finset.prod_congr rfl fun p _ => hE p _

theorem generalAdmissibility : GeneralAdmissibilitySpec.generalAdmissibilityStatement := by
  classical
  intro f N μ hmul hlim hμ
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (tendsto_atTop.mp hlim.1 (b : ℕ)).mono fun _ hj => hj
  have hzero (hz : IsFullShiftLimit (extend f) BadPrimesSpec.zeroLaw) : False :=
    hμ (tendsto_nhds_unique hlim.2 (hz.comp hN))
  have hf : f 1 = 1 := by
    by_contra hn
    have hz : f = fun _ => 0 := by
      funext n
      have hm := hmul 1 n (Nat.coprime_one_left _)
      exact (mul_eq_zero.mp (show f n * (1 - f 1) = 0 by
        rw [mul_sub, mul_one, mul_comm (f n) (f 1), ← hm, one_mul, sub_self])).resolve_right
        (sub_ne_zero.mpr (Ne.symm hn))
    apply hzero
    rw [hz]
    exact BadPrimes.identicallyZeroLimit.2
  have hB : Summable (fun p : badPrimes f => 1 / (p.val.val : ℝ)) := by
    by_contra hb
    apply hzero (BadPrimes.fullZeroLimit f hmul ?_)
    intro hs
    apply hb
    change Summable ((fun p : Nat.Primes => 1 / (p.val : ℝ)) ∘
      (Subtype.val : badPrimes f → Nat.Primes))
    apply summable_subtype_iff_indicator.mpr
    refine hs.congr fun p => ?_
    by_cases hp : f ⟨p.val, p.property.pos⟩ = 0
    · rw [indicator_of_mem (show p ∈ badPrimes f from hp)]
      simp [hp, one_div]
    · rw [indicator_of_notMem (show p ∉ badPrimes f from hp)]
      simp [hp]
  refine ⟨hf, hB, ?_⟩
  obtain ⟨h, r, δ, hr, hδ, hann⟩ := prefix_annulus_mass f N μ hlim hμ
  let J := canonicalCorrection f
  obtain ⟨M, hM⟩ := CorrectionLimit.logTightness (badPrimes f) J
    (canonicalCorrectionConditions f hf) hB {h} (show 0 < δ / 4 by positivity)
  let R := r + max M 0
  let A : Set ℕ := {n | |additiveValue (logIncrement f) n| ≤ R}
  let B : Set ℕ := {n | ∃ i ∈ ({h} : Finset ℤ), shiftedCorrection J i n ≠ 0 ∧
    M < |Real.log ‖shiftedCorrection J i n‖|}
  let C : Set ℕ := {n | ShiftLimits.ProcessSpec.shiftedRow (extend f) n ∈ annulus h r}
  have hbound (L : Positive) :
      (uniformPrefix L : Measure ℕ).real C ≤ (uniformPrefix L : Measure ℕ).real A +
        (h.natAbs : ℝ) / L.val + (uniformPrefix L : Measure ℕ).real B := by
    let W : Set ℕ := {n : ℕ | ¬(1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ (L.val : ℤ)) ∨
      ((n : ℤ) + h).toNat ∈ A}
    have hsub : C ⊆ W ∪ B := by
      intro n hn
      by_cases hw : 1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ (L.val : ℤ)
      · have hpos : 0 < (n : ℤ) + h := by omega
        let m : Positive := ⟨((n : ℤ) + h).toNat, by omega⟩
        have hval : ShiftLimits.ProcessSpec.shiftedRow (extend f) n h = f m :=
          dite_eq_left hpos
        have hJval : shiftedCorrection J h n = extendPrimePowers J m :=
          dite_eq_left hpos
        have hnorm := norm_factorization f hf hmul m
        change Real.exp (-r) < ‖ShiftLimits.ProcessSpec.shiftedRow (extend f) n h‖ ∧
          ‖ShiftLimits.ProcessSpec.shiftedRow (extend f) n h‖ < Real.exp r at hn
        rw [hval] at hn
        have hfn := (Real.exp_pos _).trans hn.1
        have hj : extendPrimePowers J m ≠ 0 := by
          intro he
          rw [hnorm, he, norm_zero, zero_mul] at hfn
          exact lt_irrefl _ hfn
        by_cases hlarge : M < |Real.log ‖extendPrimePowers J m‖|
        · exact Or.inr ⟨h, Finset.mem_singleton_self _, by rwa [hJval], by rwa [hJval]⟩
        · left
          right
          change |additiveValue (logIncrement f) m.val| ≤ R
          have hlo := Real.log_lt_log (Real.exp_pos _) hn.1
          have hhi := Real.log_lt_log hfn hn.2
          rw [Real.log_exp] at hlo hhi
          have hlog : Real.log ‖f m‖ = Real.log ‖extendPrimePowers J m‖ +
              additiveValue (logIncrement f) m.val := by
            rw [hnorm, Real.log_mul (norm_ne_zero_iff.mpr hj) (Real.exp_pos _).ne',
              Real.log_exp]
          calc
            |additiveValue (logIncrement f) m.val| =
                |Real.log ‖f m‖ - Real.log ‖extendPrimePowers J m‖| := by rw [hlog, add_sub_cancel_left]
            _ ≤ |Real.log ‖f m‖| + |Real.log ‖extendPrimePowers J m‖| := abs_sub _ _
            _ ≤ R := add_le_add (abs_le.mpr ⟨hlo.le, hhi.le⟩)
              ((le_of_not_gt hlarge).trans (le_max_left _ _))
      · exact Or.inl (Or.inl hw)
    exact (measureReal_mono hsub).trans ((measureReal_union_le W B).trans
      (add_le_add_left (prefix_shift_le L h A) _))
  have hend : ∀ᶠ j in atTop, (h.natAbs : ℝ) / (N j).val < δ / 4 :=
    ((tendsto_const_div_atTop_nhds_zero_nat (h.natAbs : ℝ)).comp hlim.1).eventually_lt_const
      (by positivity)
  have hmass : ∀ᶠ j in atTop, δ / 2 ≤ (uniformPrefix (N j) : Measure ℕ).real A := by
    filter_upwards [hann, hend] with j ha he
    have hb := hM (N j)
    change (uniformPrefix (N j) : Measure ℕ).real B < δ / 4 at hb
    have hc := hbound (N j)
    change δ ≤ (uniformPrefix (N j) : Measure ℕ).real C at ha
    linarith
  have hs := concentration (logIncrement f) R (δ / 2)
    (add_pos_of_pos_of_nonneg hr (le_max_right _ _)) (by positivity) (by
      intro T
      obtain ⟨j, hj, hm⟩ := ((tendsto_atTop.mp hlim.1 T).and hmass).exists
      exact ⟨N j, hj, (ENNReal.ofReal_le_ofReal hm).trans_eq ofReal_measureReal⟩)
  refine (hs.comp_injective Subtype.val_injective).congr ?_
  intro ⟨⟨p, hp⟩, _⟩
  change min 1 (logIncrement f p ^ 2) / (p : ℝ) = _
  rw [logIncrement, dite_eq_left hp]

end
end ComplexShiftLimits
