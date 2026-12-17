import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalPairs
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalPieces
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology
open OrdinaryV89 (PrimeIntegers)

namespace ComplexShiftLimits

open LocalPiecesSpec

noncomputable section

set_option backward.isDefEq.respectTransparency false

open private translatePreserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries

private theorem fill_measurable (s : Finset Nat.Primes) : Measurable (fill s) := by
  apply Measurable.of_eval
  intro p
  by_cases hp : p ∈ s
  · simp [fill, hp]
  · simpa only [fill, dite_eq_right hp] using
      (measurable_pi_apply (⟨p, hp⟩ : {p : Nat.Primes // p ∉ s}))

private def outsideSum (a : Nat.Primes → ℝ) (s : Finset Nat.Primes)
    (N : ℕ) (x : Outside s) : ℝ :=
  ∑ p ∈ primesThrough N \ s, a p * ((valuation p (fill s x) : ℝ) - valuationMean p)

private theorem outsideSum_measurable (a : Nat.Primes → ℝ) (s : Finset Nat.Primes) (N : ℕ) :
    Measurable (outsideSum a s N) :=
  Finset.measurable_sum _ fun p _ =>
    measurable_const.mul (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((measurableValuation p).comp (fill_measurable s))).sub measurable_const)

private theorem outsideSum_apply (a : Nat.Primes → ℝ) (s : Finset Nat.Primes)
    (N : ℕ) (z : ProfiniteInt) :
    outsideSum a s N (outside s z) =
      ∑ p ∈ primesThrough N \ s, a p * ((valuation p z : ℝ) - valuationMean p) := by
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_sdiff] at hp
  simp [ResidueSpec.valuation, fill, outside, hp.2]

private theorem maskedSum (a : Nat.Primes → ℝ) (s : Finset Nat.Primes)
    (N : ℕ) (z : ProfiniteInt) :
    centredPrimeSum (fun p => if p ∈ s then 0 else a p) N z =
      outsideSum a s N (outside s z) := by
  rw [outsideSum_apply]
  change (∑ p ∈ primesThrough N, (if p ∈ s then 0 else a p) *
    ((valuation p z : ℝ) - valuationMean p)) = _
  have hfilter : primesThrough N \ s = (primesThrough N).filter (· ∉ s) := by
    ext p
    simp
  rw [hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ s <;> simp [hp]

private theorem seriesOutside (a : Nat.Primes → ℝ) (ha : SquareSummablePrimeWeights a)
    (s : Finset Nat.Primes) :
    ∃ tail : Outside s → ℝ, Measurable tail ∧
      (∀ h : ℤ, TendstoInMeasure residueHaar
        (fun N z => outsideSum a s N (outside s (translate h z)))
        atTop (fun z => tail (outside s (translate h z)))) ∧
      ∀ᵐ z ∂residueHaar, ∀ h : ℤ,
        centredSeries a (translate h z) =
          tail (outside s (translate h z)) +
            ∑ p ∈ s, a p * ((valuation p (translate h z) : ℝ) - valuationMean p) := by
  let b : Nat.Primes → ℝ := fun p => if p ∈ s then 0 else a p
  have hb : SquareSummablePrimeWeights b := by
    apply Summable.of_nonneg_of_le _ _ ha
    · intro p
      positivity
    · intro p
      by_cases hp : p ∈ s
      · simpa [b, hp] using (show 0 ≤ a p ^ 2 / (p.val : ℝ) by positivity)
      · simp [b, hp]
  have hprob (c : Nat.Primes → ℝ) (hc : SquareSummablePrimeWeights c) (h : ℤ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ENNReal)) (by norm_num)
      (LocalSeries.centredSeriesL2 c hc h).2.2
  have hzero (z : ProfiniteInt) : translate 0 z = z := by
    change z + (0 : ℤ) = z
    simp
  have hb0 : TendstoInMeasure residueHaar (centredPrimeSum b) atTop (centredSeries b) := by
    simpa only [hzero] using hprob b hb 0
  obtain ⟨ns, hns, hnt⟩ := hb0.exists_seq_tendsto_ae
  let tail : Outside s → ℝ := fun x => limsup (fun n => outsideSum a s (ns n) x) atTop
  have htail : Measurable tail := Measurable.limsup fun n => outsideSum_measurable a s (ns n)
  have heq : ∀ᵐ z ∂residueHaar, centredSeries b z = tail (outside s z) := by
    filter_upwards [hnt] with z hz
    exact (hz.congr fun n => maskedSum a s (ns n) z).limsup_eq.symm
  have heqh (h : ℤ) : ∀ᵐ z ∂residueHaar,
      centredSeries b (translate h z) = tail (outside s (translate h z)) :=
    (translatePreserving h).quasiMeasurePreserving.ae heq
  refine ⟨tail, htail, fun h => (hprob b hb h).congr (fun N => ?_) (heqh h), ?_⟩
  · exact Eventually.of_forall fun z => maskedSum a s N (translate h z)
  apply ae_all_iff.2
  intro h
  obtain ⟨ms, hms, hmt⟩ := (hprob a ha h).exists_seq_tendsto_ae
  obtain ⟨ks, hks, hkt⟩ := ((hprob b hb h).comp hms.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hmt, hkt, heqh h] with z hz hz' hze
  have hs : ∀ᶠ N : ℕ in atTop, s ⊆ primesThrough N := by
    refine eventually_atTop.2 ⟨s.sup Subtype.val, fun N hN p hp => ?_⟩
    have h := (Finset.le_sup (f := Subtype.val) hp).trans hN
    exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  have hsum : ∀ᶠ n in atTop,
      centredPrimeSum a (ms (ks n)) (translate h z) =
        centredPrimeSum b (ms (ks n)) (translate h z) +
          ∑ p ∈ s, a p * ((valuation p (translate h z) : ℝ) - valuationMean p) := by
    filter_upwards [(hms.tendsto_atTop.comp hks.tendsto_atTop).eventually hs] with n hn
    rw [show centredPrimeSum b (ms (ks n)) (translate h z) =
      outsideSum a s (ms (ks n)) (outside s (translate h z)) from maskedSum _ _ _ _,
      outsideSum_apply]
    exact (Finset.sum_sdiff hn).symm
  rw [← hze]
  exact tendsto_nhds_unique ((hz.comp hks.tendsto_atTop).congr' hsum)
    (hz'.add tendsto_const_nhds)

private abbrev ConductorPrime (χ : ModelCharacter) := (χ.level : ℕ).primeFactors

private abbrev index {χ : ModelCharacter} (p : ConductorPrime χ) : Nat.Primes :=
  OrdinaryV89.ProfiniteInt.primeIndex p

private abbrev Modulus {χ : ModelCharacter} (p : ConductorPrime χ) :=
  ZMod (p.val ^ (χ.level : ℕ).factorization p.val)

open private circleUnitValue isUnit_primeCast from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalPairs

/-- The unit supplied by one conductor prime in a different conductor coordinate. -/
private def crossUnit (χ : ModelCharacter) (p r : ConductorPrime χ) : (Modulus r)ˣ :=
  if h : r.val ≠ p.val then (isUnit_primeCast χ (index p) r h).unit else 1

private abbrev unitValue (χ : ModelCharacter) (r : ConductorPrime χ) :
    (Modulus r)ˣ →* Circle :=
  circleUnitValue (conductorPrimeCharacter χ r)

private def crossPhase (χ : ModelCharacter) (p : ConductorPrime χ) : Circle :=
  ∏ r : ConductorPrime χ, (unitValue χ r (crossUnit χ p r))⁻¹

private theorem crossPhase_eq (χ : ModelCharacter) (p : ConductorPrime χ) :
    crossPhase χ p =
      ∏ r : ConductorPrime χ, if h : r.val ≠ p.val then
        (unitValue χ r (isUnit_primeCast χ (index p) r h).unit)⁻¹ else 1 := by
  apply Finset.prod_congr rfl
  intro r _
  by_cases h : r.val ≠ p.val <;> simp [crossUnit, h]

private abbrev reduceUnit (χ : ModelCharacter) (r : ConductorPrime χ) :
    (PrimeIntegers (index r))ˣ →* (Modulus r)ˣ :=
  Units.map (LocalUniformity.Compatible.residue (index r).val
    ((χ.level : ℕ).factorization r.val)).toMonoidHom

private theorem unitCharacter_at_conductor (χ : ModelCharacter) (r : ConductorPrime χ)
    (u : (PrimeIntegers (index r))ˣ) :
    localUnitCharacter χ (index r) u = unitValue χ r (reduceUnit χ r u) := by
  change LocalPairsSpec.localUnitCharacter χ (index r) u = _
  rw [LocalPairsSpec.localUnitCharacter, dite_eq_left (show (index r).val ∈ _ from r.property)]
  rfl

open Classical in
/-- Character contribution after moving the conductor-prime valuation terms
to their own coordinates. -/
private def charPiece (χ : ModelCharacter) (p : Nat.Primes) (y : PrimeIntegers p) : Circle :=
  if hp : p.val ∈ (χ.level : ℕ).primeFactors then
    if hy : y ≠ 0 then
      crossPhase χ ⟨p.val, hp⟩ ^ y.valuation *
        localUnitCharacter χ p (PadicInt.unitCoeff hy)
    else 1
  else 1

private theorem charPiece_one (χ : ModelCharacter) (p : Nat.Primes) :
    charPiece χ p 1 = 1 := by
  unfold charPiece
  split
  · rw [dite_eq_left (one_ne_zero : (1 : PrimeIntegers p) ≠ 0), PadicInt.valuation_one,
      pow_zero, one_mul]
    have he : PadicInt.unitCoeff (one_ne_zero : (1 : PrimeIntegers p) ≠ 0) = 1 := by
      apply Units.ext
      simpa using (PadicInt.unitCoeff_spec (one_ne_zero : (1 : PrimeIntegers p) ≠ 0)).symm
    rw [he, map_one]
  · rfl

private theorem piece_eq (χ : ModelCharacter) (w : ShiftSpec.Phase) (p : Nat.Primes)
    (y : PrimeIntegers p) (hy : y ≠ 0) :
    localPhasePiece χ w p y = charPiece χ p y * w p.val ^ y.valuation := by
  change LocalPairsSpec.localPhasePiece χ w p y = _
  rw [LocalPairsSpec.localPhasePiece, dite_eq_left hy]
  by_cases hp : p.val ∈ (χ.level : ℕ).primeFactors
  · rw [LocalPairsSpec.localPhaseMultiplier, ite_eq_left hp, charPiece, dite_eq_left hp,
      dite_eq_left hy, crossPhase_eq, mul_pow]
    ac_rfl
  · rw [LocalPairsSpec.localPhaseMultiplier, ite_eq_right hp, charPiece, dite_eq_right hp,
      LocalPairsSpec.localUnitCharacter, dite_eq_right hp]
    simp

private theorem strippedComponent (χ : ModelCharacter) (z : ProfiniteInt)
    (hz : ∀ r : ConductorPrime χ, z (index r) ≠ 0)
    (r : ConductorPrime χ)
    (u : (ZMod (χ.level : ℕ))ˣ)
    (hu : (u : ZMod (χ.level : ℕ)) = residue (χ.level : ℕ) (stripConductor χ z)) :
    ZMod.unitsMap (Nat.ordProj_dvd _ r) u =
      reduceUnit χ r (PadicInt.unitCoeff (hz r)) *
        (∏ p : ConductorPrime χ, crossUnit χ p r ^ valuation (index p) z)⁻¹ := by
  classical
  let _ : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
  let R := LocalUniformity.Compatible.residue (index r).val ((χ.level : ℕ).factorization r.val)
  let a := valuation (index r) z
  have hstrip := (LocalSeries.stripConductorUnit χ z hz).1
  have hcast :
      (conductorPart χ z : PrimeIntegers (index r)) =
        (r.val : PrimeIntegers (index r)) ^ a *
          ∏ p ∈ Finset.univ.erase r, (p.val : PrimeIntegers (index r)) ^ valuation (index p) z := by
    change ((∏ p : ConductorPrime χ, p.val ^ valuation (index p) z : ℕ) :
      PrimeIntegers (index r)) = _
    push_cast
    exact (Finset.mul_prod_erase Finset.univ
      (fun p : ConductorPrime χ => (p.val : PrimeIntegers (index r)) ^
        valuation (index p) z) (Finset.mem_univ r)).symm
  have he : (stripConductor χ z) (index r) *
      ∏ p ∈ Finset.univ.erase r, (p.val : PrimeIntegers (index r)) ^ valuation (index p) z =
        (PadicInt.unitCoeff (hz r) : PrimeIntegers (index r)) := by
    have hh := congrFun hstrip (index r)
    change (conductorPart χ z : PrimeIntegers (index r)) *
      (stripConductor χ z) (index r) = z (index r) at hh
    rw [hcast, PadicInt.unitCoeff_spec (hz r)] at hh
    have hne : (r.val : PrimeIntegers (index r)) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors r.property).ne_zero
    apply mul_left_cancel₀ (pow_ne_zero a hne)
    convert hh using 1 <;> ac_rfl
  have hc :
      (↑(∏ p : ConductorPrime χ, crossUnit χ p r ^ valuation (index p) z) : Modulus r) =
        R (∏ p ∈ Finset.univ.erase r, (p.val : PrimeIntegers (index r)) ^
          valuation (index p) z) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
    simp only [crossUnit, ne_eq, not_true_eq_false, dite_false, one_pow, mul_one, Units.coe_prod,
      Units.val_pow_eq_pow_val, map_prod, map_pow, map_natCast]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : r.val ≠ p.val := fun h => (Finset.ne_of_mem_erase hp) (Subtype.ext h.symm)
    rw [dite_eq_left hp', IsUnit.unit_spec]
    rfl
  apply eq_mul_inv_iff_mul_eq.mpr
  apply Units.ext
  change ZMod.castHom (Nat.ordProj_dvd _ r) (Modulus r) (u : ZMod (χ.level : ℕ)) * _ = _
  rw [hu, OrdinaryV89.ProfiniteInt.residue_primePower, hc]
  exact ((map_mul R _ _).symm.trans (congrArg R he))

private theorem characterProduct (χ : ModelCharacter) (z : ProfiniteInt)
    (hz : ∀ p : Nat.Primes, z p ≠ 0) :
    localCharacter χ z = ∏ p : ConductorPrime χ, charPiece χ (index p) (z (index p)) := by
  let _ : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
  have hu := (LocalSeries.stripConductorUnit χ z (fun p => hz (index p))).2
  have hprod : localCharacter χ z =
      ∏ r : ConductorPrime χ, unitValue χ r (ZMod.unitsMap (Nat.ordProj_dvd _ r) hu.unit) := by
    apply Subtype.ext
    change (ResidueSpec.localCharacter χ z : ℂ) = _
    unfold ResidueSpec.localCharacter
    dsimp only
    rw [dite_eq_left hu]
    rw [SubmonoidClass.coe_finsetProd]
    exact (congrArg χ.character hu.unit_spec).symm.trans
      (conductorPrimeCharacterProduct χ hu.unit)
  rw [hprod]
  simp_rw [strippedComponent χ z (fun r => hz (index r)) _ hu.unit hu.unit_spec,
    map_mul, map_inv, map_prod, map_pow, Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  rw [Finset.prod_comm (f := fun r p : ConductorPrime χ =>
    (unitValue χ r (crossUnit χ p r) ^ valuation (index p) z)⁻¹)]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [charPiece, dite_eq_left (show (index p).val ∈ _ from p.property), dite_eq_left (hz _),
    unitCharacter_at_conductor, crossPhase, ← Finset.prod_pow]
  simp only [inv_pow]
  exact mul_comm _ _

private theorem characterSplit (χ : ModelCharacter) (s : Finset Nat.Primes)
    (z : ProfiniteInt) (hz : ∀ p, z p ≠ 0) :
    localCharacter χ z =
      (∏ p ∈ s, charPiece χ p (z p)) * localCharacter χ (fill s (outside s z)) := by
  let f := fill s (outside s z)
  have hf (p : Nat.Primes) : f p ≠ 0 := by
    by_cases hp : p ∈ s <;> simp [f, fill, outside, hp, hz p]
  rw [characterProduct χ z hz, characterProduct χ f hf]
  let e : ConductorPrime χ ↪ Nat.Primes :=
    ⟨index, fun _ _ h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩
  let c : Finset Nat.Primes := Finset.univ.map e
  have hc (p : Nat.Primes) : p ∈ c ↔ p.val ∈ (χ.level : ℕ).primeFactors := by
    constructor
    · intro hp
      obtain ⟨r, _, hr⟩ := Finset.mem_map.mp hp
      exact (congrArg (fun p : Nat.Primes => p.val) hr) ▸ r.property
    · intro hp
      exact Finset.mem_map.mpr ⟨⟨p.val, hp⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  have prod_c (y : ProfiniteInt) :
      (∏ p ∈ c, charPiece χ p (y p)) =
        ∏ r : ConductorPrime χ, charPiece χ (index r) (y (index r)) :=
    Finset.prod_map _ _ _
  rw [← prod_c z, ← prod_c f]
  have hs : (∏ p ∈ c.filter (· ∈ s), charPiece χ p (z p)) =
      ∏ p ∈ s, charPiece χ p (z p) := by
    apply Finset.prod_subset (fun p hp => (Finset.mem_filter.mp hp).2)
    intro p hp hnot
    have hpc : p ∉ c := fun h => hnot (Finset.mem_filter.mpr ⟨h, hp⟩)
    exact dite_eq_right (fun h => hpc ((hc p).2 h))
  have hf' : (∏ p ∈ c.filter (· ∉ s), charPiece χ p (z p)) =
      ∏ p ∈ c, charPiece χ p (f p) := by
    calc
      _ = ∏ p ∈ c.filter (· ∉ s), charPiece χ p (f p) := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [f, fill, outside, (Finset.mem_filter.mp hp).2]
      _ = _ := by
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p hp hc'
        have hs' : p ∈ s := by
          by_contra h
          exact hc' (Finset.mem_filter.mpr ⟨hp, h⟩)
        simp [f, fill, hs', charPiece_one]
  rw [← hs, ← hf', Finset.prod_filter_mul_prod_filter_not]

private theorem expValuationSum (w : ShiftSpec.Phase) (s : Finset Nat.Primes)
    (z : ProfiniteInt) :
    Circle.exp (∑ p ∈ s, principalAngle w p * (valuation p z : ℝ)) =
      ∏ p ∈ s, w p.val ^ valuation p z := by
  have h := map_sum Circle.expHom (fun p => principalAngle w p * (valuation p z : ℝ)) s
  change Circle.exp _ = ∏ p ∈ s, Circle.exp _ at h
  rw [h]
  apply Finset.prod_congr rfl
  intro p _
  rw [mul_comm, Circle.exp_natCast_mul, (principalAngleSpec w p).2]

theorem localPieces : localPiecesStatement := by
  intro χ w hw s
  obtain ⟨tail, htail, hprob, heq⟩ := seriesOutside (principalAngle w) hw s
  refine ⟨tail, htail, fun h => (hprob h).congr_left (fun N => ?_), ?_⟩
  · exact Eventually.of_forall fun z => outsideSum_apply _ _ _ _
  filter_upwards [heq, ResidueBasics.valuationsFinite] with z hz hfinite
  intro h
  let y := translate h z
  have hy (p : Nat.Primes) : y p ≠ 0 :=
    fun hp => hfinite p h (extendedValuationAtZero p y hp)
  change localCharacter χ y * Circle.exp (centredSeries (principalAngle w) y) = _
  have hsum : centredSeries (principalAngle w) y =
      (∑ p ∈ s, principalAngle w p * (valuation p y : ℝ)) +
        (tail (outside s y) - ∑ p ∈ s, principalAngle w p * valuationMean p) := by
    rw [hz h]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsum, Circle.exp_add, expValuationSum, characterSplit χ s y hy]
  have hprod : (∏ p ∈ s, localPhasePiece χ w p (y p)) =
      (∏ p ∈ s, charPiece χ p (y p)) * (∏ p ∈ s, w p.val ^ valuation p y) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => piece_eq χ w p (y p) (hy p)
  change _ = (∏ p ∈ s, localPhasePiece χ w p (y p)) * _
  rw [hprod]
  ac_rfl

theorem localPiece : localPieceStatement := by
  intro χ w hw p
  obtain ⟨tail, htail, _, heq⟩ := localPieces χ w hw {p}
  refine ⟨fun x => localCharacter χ (fill {p} x) *
    Circle.exp (tail x - principalAngle w p * valuationMean p), ?_, ?_⟩
  · exact ((measurableLocalCharacter χ).comp (fill_measurable {p})).mul
      (Circle.exp.continuous.measurable.comp (htail.sub measurable_const))
  · filter_upwards [heq] with z hz
    intro h
    simpa only [Finset.prod_singleton, Finset.sum_singleton] using hz h

end
end ComplexShiftLimits
