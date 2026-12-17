import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalRatio
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalPieces
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CosetTest
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueHaar
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits

open LocalRatioSpec
open RadialSpec (radialLiveSet)
open OrdinaryV89 (PrimeIntegers)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open private characterSplit characterProduct charPiece_one piece_eq expValuationSum
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalPieces
open private primesThroughTendsto translatePreserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries

theorem badCentreSummable : badCentreSummableStatement := by
  intro B w₁ w₂ hB
  apply (hB.mul_left (4 * Real.pi)).of_norm_bounded
  intro p
  have hp : (2 : ℝ) ≤ p.val.val := by exact_mod_cast p.val.prop.two_le
  have hden : (0 : ℝ) < (p.val.val : ℝ) - 1 := by linarith
  have hdiff : |principalAngle w₁ p.val - principalAngle w₂ p.val| ≤ 2 * Real.pi := by
    calc
      _ ≤ |principalAngle w₁ p.val| + |principalAngle w₂ p.val| := abs_sub _ _
      _ ≤ _ := by
        change |Complex.arg (w₁ p.val.val : ℂ)| + |Complex.arg (w₂ p.val.val : ℂ)| ≤ _
        linarith [Complex.abs_arg_le_pi (w₁ p.val.val : ℂ),
          Complex.abs_arg_le_pi (w₂ p.val.val : ℂ)]
  rw [Real.norm_eq_abs, abs_abs, badCentreTerm, abs_div, abs_of_pos hden]
  calc
    _ ≤ (2 * Real.pi) / ((p.val.val : ℝ) - 1) := div_le_div_of_nonneg_right hdiff hden.le
    _ ≤ _ := by
      rw [mul_one_div, div_le_div_iff₀ hden (by linarith : (0 : ℝ) < p.val.val)]
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hp)]

private def phaseApprox (χ : ModelCharacter) (w : ShiftSpec.Phase) (N : ℕ)
    (z : ProfiniteInt) : Circle :=
  localCharacter χ z * Circle.exp (centredPrimeSum (principalAngle w) N z)

private theorem phaseApprox_measurable (χ : ModelCharacter) (w : ShiftSpec.Phase) (N : ℕ) :
    Measurable (phaseApprox χ w N) :=
  (measurableLocalCharacter χ).mul
    (Circle.exp.continuous.measurable.comp (measurableCentredPrimeSum _ _))

/-- Once the cutoff contains the conductor, each coordinate contributes its local piece. -/
private theorem phaseApprox_product (χ : ModelCharacter) (w : ShiftSpec.Phase)
    (N : ℕ) (z : ProfiniteInt) (hz : ∀ p, z p ≠ 0)
    (hN : ∀ p : Nat.Primes, p.val ∈ (χ.level : ℕ).primeFactors → p ∈ primesThrough N) :
    phaseApprox χ w N z =
      (∏ p ∈ primesThrough N, localPhasePiece χ w p (z p)) /
        centreRotation w N := by
  classical
  let s := primesThrough N
  let y := LocalPiecesSpec.fill s (LocalPiecesSpec.outside s z)
  have hy (p : Nat.Primes) : y p ≠ 0 := by
    by_cases hp : p ∈ s <;> simp [y, LocalPiecesSpec.fill, LocalPiecesSpec.outside, hp, hz p]
  have hchar : localCharacter χ y = 1 := by
    rw [characterProduct χ y hy]
    apply Finset.prod_eq_one
    intro r _
    rw [show y (OrdinaryV89.ProfiniteInt.primeIndex r) = 1 from
      dite_eq_left (hN _ r.prop), charPiece_one]
  rw [phaseApprox, characterSplit χ s z hz, show localCharacter χ y = 1 from hchar,
    mul_one]
  have hs : centredPrimeSum (principalAngle w) N z =
      (∑ p ∈ s, principalAngle w p * (valuation p z : ℝ)) -
        ∑ p ∈ s, principalAngle w p * valuationMean p := by
    simp [ResidueSpec.centredPrimeSum, s, mul_sub, Finset.sum_sub_distrib]
  change _ = _ / Circle.exp (∑ p ∈ primesThrough N, principalAngle w p * valuationMean p)
  rw [hs, Circle.exp_sub, expValuationSum,
    ← mul_div_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun p _ => (piece_eq χ w p _ (hz p)).symm

private theorem phasePiece_eq_of_pair {χ₁ χ₂ : ModelCharacter} {w₁ w₂ : ShiftSpec.Phase}
    {p : Nat.Primes} (h : localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p)
    (y : PrimeIntegers p) :
    localPhasePiece χ₁ w₁ p y = localPhasePiece χ₂ w₂ p y := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change localUnitCharacter χ₁ p = localUnitCharacter χ₂ p at h₁
  change localPhaseMultiplier χ₁ w₁ p = localPhaseMultiplier χ₂ w₂ p at h₂
  simp only [localPhasePiece, LocalPairsSpec.localPhasePiece, h₁, h₂]

private theorem phasePiece_eq_one_of_pair {χ : ModelCharacter} {w : ShiftSpec.Phase}
    {p : Nat.Primes} (h : localPhasePair χ w p = (1, 1)) (y : PrimeIntegers p) :
    localPhasePiece χ w p y = 1 := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change LocalPairsSpec.localUnitCharacter χ p = 1 at h₁
  change LocalPairsSpec.localPhaseMultiplier χ w p = 1 at h₂
  simp [localPhasePiece, LocalPairsSpec.localPhasePiece, h₁, h₂]

private theorem valuation_eq_zero_of_live {B : Set Nat.Primes} {z : ProfiniteInt}
    (hz : z ∈ radialLiveSet B) {p : Nat.Primes} (hp : p ∈ B) (hy : z p ≠ 0) :
    valuation p z = 0 := by
  by_contra hn
  apply hz ⟨p, hp⟩
  have h := (leExtendedValuationIffResidueZero p z 1).1 (by
    rw [extendedValuationOfNonzero p z hy]
    exact_mod_cast Nat.pos_of_ne_zero hn)
  have he := congrArg (ZMod.castHom (dvd_pow_self p.val Nat.one_ne_zero) (ZMod p.val)) h
  rwa [OrdinaryV89.ProfiniteInt.residue_compatible, map_zero] at he

private theorem phasePiece_on_live {B : Set Nat.Primes} {z : ProfiniteInt}
    (hz : z ∈ radialLiveSet B) {p : Nat.Primes} (hp : p ∈ B) (hy : z p ≠ 0)
    (χ : ModelCharacter) (w : ShiftSpec.Phase) :
    localPhasePiece χ w p (z p) = localUnitCharacter χ p (PadicInt.unitCoeff hy) := by
  have hv : (z p).valuation = 0 := valuation_eq_zero_of_live hz hp hy
  simp [localPhasePiece, LocalPairsSpec.localPhasePiece, hy, hv]

private theorem live_shift {B : Set Nat.Primes} {a z : ProfiniteInt}
    (ha : ∀ p : B, residue p.val.val a = 0) (hz : z ∈ radialLiveSet B) :
    z + a ∈ radialLiveSet B := by
  intro p
  simpa only [map_add, ha p, add_zero] using hz p

private theorem phasePiece_live_residue {B : Set Nat.Primes} {L : ℕ+}
    {z : ProfiniteInt} (hz : z ∈ radialLiveSet B) {p : Nat.Primes} (hp : p ∈ B)
    (hy : z p ≠ 0) (χ : ModelCharacter) (w : ShiftSpec.Phase)
    (hL : IsUnit (residue (L : ℕ) z))
    (hd : p.val ^ (χ.level : ℕ).factorization p.val ∣ (L : ℕ)) :
    localPhasePiece χ w p (z p) = residuePrimeCharacter χ p (L := L) (residue _ z) := by
  rw [phasePiece_on_live hz hp hy]
  by_cases hχ : p.val ∈ (χ.level : ℕ).primeFactors
  · let r : (χ.level : ℕ).primeFactors := ⟨p.val, hχ⟩
    have hv : (z p).valuation = 0 := valuation_eq_zero_of_live hz hp hy
    have hu : (PadicInt.unitCoeff hy : PrimeIntegers p) = z p := by
      simpa [hv] using (PadicInt.unitCoeff_spec hy).symm
    apply Subtype.ext
    rw [coe_residuePrimeCharacter hχ hd hL,
      OrdinaryV89.ProfiniteInt.residue_compatible _ _ hd, ResidueCRT.residueAtPrimePower]
    change (LocalPairsSpec.localUnitCharacter χ p (PadicInt.unitCoeff hy) : ℂ) = _
    unfold LocalPairsSpec.localUnitCharacter
    rw [dite_eq_left hχ]
    change LocalPairsSpec.conductorPrimeCharacter χ r
      (LocalUniformity.Compatible.residue p.val ((χ.level : ℕ).factorization p.val)
        (PadicInt.unitCoeff hy : PrimeIntegers p)) = _
    rw [hu]
  · simp [localUnitCharacter, LocalPairsSpec.localUnitCharacter,
      residuePrimeCharacter, CosetTestSpec.residuePrimeCharacter, hχ]

private theorem goodAngles_eq_off_conductors {B : Set Nat.Primes}
    {χ₁ χ₂ : ModelCharacter} {w₁ w₂ : ShiftSpec.Phase}
    (hm : ∀ p ∉ B, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p)
    {p : Nat.Primes} (hp : p ∉ B)
    (h₁ : p.val ∉ (χ₁.level : ℕ).primeFactors)
    (h₂ : p.val ∉ (χ₂.level : ℕ).primeFactors) :
    badCentreTerm w₁ w₂ p = 0 := by
  have h := congrArg Prod.snd (hm p hp)
  change LocalPairsSpec.localPhaseMultiplier χ₁ w₁ p =
    LocalPairsSpec.localPhaseMultiplier χ₂ w₂ p at h
  simp only [LocalPairsSpec.localPhaseMultiplier, h₁, h₂, ite_false] at h
  simp [badCentreTerm, ResidueSpec.principalAngle, h]


private def conductorPrimes (q : ℕ+) : Finset Nat.Primes :=
  (q : ℕ).primeFactors.subtype Nat.Prime

private theorem mem_conductorPrimes (q : ℕ+) (p : Nat.Primes) :
    p ∈ conductorPrimes q ↔ p.val ∣ (q : ℕ) := by
  rw [conductorPrimes, Finset.mem_subtype, Nat.mem_primeFactors]
  simp [p.prop, q.ne_zero]

private theorem conductorPrimes_mono {q r : ℕ+} (h : (q : ℕ) ∣ (r : ℕ)) :
    conductorPrimes q ⊆ conductorPrimes r :=
  fun p hp => (mem_conductorPrimes r p).2 (((mem_conductorPrimes q p).1 hp).trans h)

private theorem eventually_cutoff (s : Finset Nat.Primes) :
    ∀ᶠ N in atTop, s ⊆ primesThrough N :=
  primesThroughTendsto.eventually (eventually_ge_atTop s)

open Classical in
private theorem finiteCentre (B : Set Nat.Primes)
    {χ₁ χ₂ : ModelCharacter} {w₁ w₂ : ShiftSpec.Phase} {N : ℕ}
    (hm : ∀ p ∉ B, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p)
    (hN : conductorPrimes (χ₁.level.lcm χ₂.level) ⊆ primesThrough N) :
    centreRotation w₂ N / centreRotation w₁ N =
      Circle.exp (-∑ p ∈ (primesThrough N).filter (· ∈ B), badCentreTerm w₁ w₂ p) *
        comparisonCentre B χ₁ χ₂ w₁ w₂ := by
  classical
  have he : (∑ p ∈ primesThrough N, badCentreTerm w₁ w₂ p) =
      (∑ p ∈ primesThrough N, principalAngle w₁ p * valuationMean p) -
      ∑ p ∈ primesThrough N, principalAngle w₂ p * valuationMean p := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    simp [badCentreTerm, ResidueSpec.valuationMean, div_eq_mul_inv, sub_mul]
  have hg : (∑ p ∈ (conductorPrimes (χ₁.level.lcm χ₂.level)).filter (· ∉ B),
      badCentreTerm w₁ w₂ p) =
      ∑ p ∈ (primesThrough N).filter (· ∉ B), badCentreTerm w₁ w₂ p := by
    apply Finset.sum_subset (Finset.filter_subset_filter _ hN)
    intro p hp hnot
    have hnc : p ∉ conductorPrimes (χ₁.level.lcm χ₂.level) :=
      fun hc => hnot (Finset.mem_filter.mpr ⟨hc, (Finset.mem_filter.mp hp).2⟩)
    apply goodAngles_eq_off_conductors hm (Finset.mem_filter.mp hp).2
    · exact fun hc => hnc (conductorPrimes_mono (Nat.dvd_lcm_left ..) (Finset.mem_subtype.mpr hc))
    · exact fun hc => hnc (conductorPrimes_mono (Nat.dvd_lcm_right ..) (Finset.mem_subtype.mpr hc))
  change Circle.exp (∑ p ∈ primesThrough N, principalAngle w₂ p * valuationMean p) /
    Circle.exp (∑ p ∈ primesThrough N, principalAngle w₁ p * valuationMean p) =
    _ * Circle.exp (-(∑ p ∈ (conductorPrimes (χ₁.level.lcm χ₂.level)).filter (· ∉ B),
      badCentreTerm w₁ w₂ p))
  rw [← Circle.exp_sub, ← Circle.exp_add]
  congr 1
  change _ = -_ + -(∑ p ∈ (conductorPrimes _).filter (· ∉ B), badCentreTerm w₁ w₂ p)
  rw [hg, ← neg_add, Finset.sum_filter_add_sum_filter_not, he, neg_sub]

/- Good factors cancel coordinatewise. The live bad factors reduce to unit characters. -/
open Classical in
private theorem finitePhaseRatio (B : Set Nat.Primes) (k : ℕ)
    {χ₁ χ₂ : ModelCharacter} {w₁ w₂ : ShiftSpec.Phase} {a z : ProfiniteInt}
    (hm : ∀ p ∉ B, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p)
    (ha : AdmissibleDisplacement B χ₁ w₁ a) (hz : z ∈ radialLiveSet B)
    (hz₁ : ∀ p, z p ≠ 0) (hz₂ : ∀ p, (z + a) p ≠ 0) (N : ℕ)
    (hN : conductorPrimes (χ₁.level.lcm χ₂.level) ∪
      liveModulusPrimes B k (χ₁.level.lcm χ₂.level) ⊆ primesThrough N) :
    phaseApprox χ₁ w₁ N z / phaseApprox χ₂ w₂ N (z + a) =
      Circle.exp (-∑ p ∈ (primesThrough N).filter (· ∈ B), badCentreTerm w₁ w₂ p) *
        comparisonRatio B k χ₁ χ₂ w₁ w₂
          (residue (comparisonModulus B k χ₁ χ₂ : ℕ) a)
          (residue (comparisonModulus B k χ₁ χ₂ : ℕ) z) := by
  classical
  let q := χ₁.level.lcm χ₂.level
  let L := comparisonModulus B k χ₁ χ₂
  let M := liveModulusPrimes B k q
  have hNc : conductorPrimes q ⊆ primesThrough N := fun _ h => hN (Finset.mem_union_left _ h)
  have hNm : M ⊆ primesThrough N := fun _ h => hN (Finset.mem_union_right _ h)
  have h₁ : (χ₁.level : ℕ) ∣ (q : ℕ) := Nat.dvd_lcm_left ..
  have h₂ : (χ₂.level : ℕ) ∣ (q : ℕ) := Nat.dvd_lcm_right ..
  have hsub (χ : ModelCharacter) (hχ : (χ.level : ℕ) ∣ (q : ℕ)) (p : Nat.Primes)
      (hp : p.val ∈ (χ.level : ℕ).primeFactors) : p ∈ primesThrough N :=
    hNc (conductorPrimes_mono hχ (Finset.mem_subtype.mpr hp))
  rw [phaseApprox_product _ _ _ _ hz₁ (hsub χ₁ h₁),
    phaseApprox_product _ _ _ _ hz₂ (hsub χ₂ h₂)]
  rw [div_div_div_comm, ← Finset.prod_div_distrib]
  have hz' := live_shift ha.1 hz
  have hu₁ : IsUnit (residue (L : ℕ) z) := liveResidueOfLive B k q z hz
  have hu₂ : IsUnit (residue (L : ℕ) (z + a)) := liveResidueOfLive B k q _ hz'
  have hprod : (∏ p ∈ primesThrough N,
      localPhasePiece χ₁ w₁ p (z p) / localPhasePiece χ₂ w₂ p ((z + a) p)) =
      ∏ p ∈ M, residuePrimeCharacter χ₁ p (L := L) (residue _ z) /
        residuePrimeCharacter χ₂ p (L := L) (residue _ (z + a)) := by
    rw [← Finset.prod_subset hNm]
    · apply Finset.prod_congr rfl
      intro p hp
      have hb := ((memLiveModulusPrimes B k q p).1 hp).1
      rw [phasePiece_live_residue hz hb (hz₁ p) χ₁ w₁ hu₁ (primePower_dvd_liveModulus hp h₁),
        phasePiece_live_residue hz' hb (hz₂ p) χ₂ w₂ hu₂ (primePower_dvd_liveModulus hp h₂)]
    · intro p _ hnot
      by_cases hb : p ∈ B
      · have hn (χ : ModelCharacter) (hχ : (χ.level : ℕ) ∣ (q : ℕ)) :
            p.val ∉ (χ.level : ℕ).primeFactors := by
          intro hc
          exact hnot ((memLiveModulusPrimes B k q p).2
            ⟨hb, Or.inl ((Nat.dvd_of_mem_primeFactors hc).trans hχ)⟩)
        rw [phasePiece_on_live hz hb (hz₁ p), phasePiece_on_live hz' hb (hz₂ p)]
        simp [localUnitCharacter, LocalPairsSpec.localUnitCharacter, hn χ₁ h₁, hn χ₂ h₂]
      · by_cases ht : PhaseActive B χ₁ w₁ p
        · have hzadd : (z + a) p = z p := by change z p + a p = z p; rw [ha.2 p ht, add_zero]
          rw [hzadd, phasePiece_eq_of_pair (hm p hb), div_self']
        · have he : localPhasePair χ₁ w₁ p = (1, 1) := by
            by_contra he
            exact ht ⟨hb, he⟩
          rw [phasePiece_eq_one_of_pair he, phasePiece_eq_one_of_pair ((hm p hb).symm.trans he),
            div_self']
  rw [hprod, div_eq_mul_inv, ← inv_div, inv_inv, finiteCentre B hm hNc]
  change _ = Circle.exp (-∑ p ∈ (primesThrough N).filter (· ∈ B), badCentreTerm w₁ w₂ p) *
    (comparisonCentre B χ₁ χ₂ w₁ w₂ *
      ∏ p ∈ M, residuePrimeCharacter χ₁ p (L := L) (residue _ z) /
        residuePrimeCharacter χ₂ p (L := L) (residue _ z + residue _ a))
  simp only [map_add]
  ac_rfl

open Classical in
private theorem badCutoff_tendsto {B : Set Nat.Primes} {w₁ w₂ : ShiftSpec.Phase}
    (hB : Summable (fun p : B => 1 / (p.val.val : ℝ))) :
    Tendsto (fun N => Circle.exp (-∑ p ∈ (primesThrough N).filter (· ∈ B),
      badCentreTerm w₁ w₂ p)) atTop (𝓝 (badCentre B w₁ w₂)) := by
  classical
  have hnorm : Summable (fun p : B => ‖badCentreTerm w₁ w₂ p.val‖) := by
    simpa only [Real.norm_eq_abs] using badCentreSummable B w₁ w₂ hB
  have hs : Summable (fun p : B => badCentreTerm w₁ w₂ p.val) := hnorm.of_norm
  have hf : Tendsto (fun N => (primesThrough N).subtype (· ∈ B)) atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_cutoff (s.map ⟨Subtype.val, Subtype.val_injective⟩)] with N hN
    intro p hp
    exact Finset.mem_subtype.2 (hN (Finset.mem_map.2 ⟨p, hp, rfl⟩))
  have ht := hs.hasSum.comp hf
  apply (Circle.exp.continuous.tendsto _).comp
  apply Tendsto.neg
  convert ht using 1
  funext N
  exact (Finset.sum_subtype_of_mem (s := (primesThrough N).filter (· ∈ B))
    (p := fun p : Nat.Primes => p ∈ B) (badCentreTerm w₁ w₂)
    (fun _ hp => (Finset.mem_filter.mp hp).2)).symm.trans
    (Finset.sum_congr (by ext p; simp [p.prop]) (fun _ _ => rfl))

private theorem localRatioAtZero (B : Set Nat.Primes) (k : ℕ)
    {χ₁ χ₂ : ModelCharacter} {w₁ w₂ : ShiftSpec.Phase}
    (hB : Summable (fun p : B => 1 / (p.val.val : ℝ)))
    (hw₁ : AdmissiblePhase w₁) (hw₂ : AdmissiblePhase w₂)
    (hm : ∀ p ∉ B, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p)
    (a : ProfiniteInt) (ha : AdmissibleDisplacement B χ₁ w₁ a) :
    ∀ᵐ z ∂residueHaar, z ∈ radialLiveSet B →
      localFactor χ₁ w₁ z / localFactor χ₂ w₂ (z + a) =
        badCentre B w₁ w₂ * comparisonRatio B k χ₁ χ₂ w₁ w₂
          (residue (comparisonModulus B k χ₁ χ₂ : ℕ) a)
          (residue (comparisonModulus B k χ₁ χ₂ : ℕ) z) := by
  classical
  have ht (χ : ModelCharacter) (w : ShiftSpec.Phase) (hw : AdmissiblePhase w) :
      TendstoInMeasure residueHaar (phaseApprox χ w) atTop (localFactor χ w) := by
    change TendstoInMeasure ResidueSpec.residueHaar (fun N z =>
      ResidueSpec.localCharacter χ z *
        Circle.exp (ResidueSpec.centredPrimeSum (ResidueSpec.principalAngle w) N z))
      atTop (ResidueSpec.localFactor χ w)
    simpa only [ResidueSpec.localFactorPath, ResidueSpec.translate, ResidueSpec.diagonal,
      Int.cast_zero, add_zero] using (LocalSeries.localFactorVersions χ w hw).2 0
  have ht₁ := ht χ₁ w₁ hw₁
  have ht₂ := ht χ₂ w₂ hw₂
  obtain ⟨n, hn, hlim₁⟩ := ht₁.exists_seq_tendsto_ae
  obtain ⟨m, hm', hlim₂⟩ := (ht₂.comp hn.tendsto_atTop).exists_seq_tendsto_ae
  have htrans : MeasurePreserving (fun z : ProfiniteInt => z + a) residueHaar residueHaar := by
    simpa only [add_comm a] using ResidueHaar.translationInvariant a
  have hnz : ∀ᵐ z ∂residueHaar, ∀ p : Nat.Primes, z p ≠ 0 := by
    filter_upwards [ResidueBasics.valuationsFinite] with z hz p hp
    exact hz p 0 (by simpa [ResidueSpec.translate, ResidueSpec.diagonal] using
      extendedValuationAtZero p z hp)
  filter_upwards [hlim₁, htrans.quasiMeasurePreserving.ae hlim₂, hnz,
    htrans.quasiMeasurePreserving.ae hnz] with z hz₁ hz₂ hnz₁ hnz₂ hz
  refine tendsto_nhds_unique ((hz₁.comp hm'.tendsto_atTop).div' hz₂) ?_
  refine ((badCutoff_tendsto (w₁ := w₁) (w₂ := w₂) hB |>.comp
    (hn.tendsto_atTop.comp hm'.tendsto_atTop)).mul tendsto_const_nhds).congr' ?_
  filter_upwards [(hn.tendsto_atTop.comp hm'.tendsto_atTop).eventually
    (eventually_cutoff (conductorPrimes (χ₁.level.lcm χ₂.level) ∪
      liveModulusPrimes B k (χ₁.level.lcm χ₂.level)))] with i hi
  exact (finitePhaseRatio B k hm ha hz hnz₁ hnz₂ _ hi).symm

theorem localRatio : localRatioStatement := by
  intro B k χ₁ χ₂ w₁ w₂ hB hw₁ hw₂ hm a ha
  have he := localRatioAtZero B k hB hw₁ hw₂ hm a ha
  apply ae_all_iff.2
  intro h
  filter_upwards [(translatePreserving h).quasiMeasurePreserving.ae he] with z hz
  change _ → localFactor χ₁ w₁ (translate h z) / localFactor χ₂ w₂ (translate h (z + a)) = _
  rw [show translate h (z + a) = translate h z + a by change z + a + diagonal h = z + diagonal h + a; abel]
  exact hz

private theorem badCentre_eq_one {B : Set Nat.Primes} {w₁ w₂ : ShiftSpec.Phase}
    (hw : ∀ p ∈ B, w₁ p.val = 1 ∧ w₂ p.val = 1) :
    badCentre B w₁ w₂ = 1 := by
  have h (p : B) : badCentreTerm w₁ w₂ p.val = 0 := by
    obtain ⟨h₁, h₂⟩ := hw p.val p.prop
    simp [badCentreTerm, ResidueSpec.principalAngle, h₁, h₂]
  simp [badCentre, h]

theorem localRatioNormalized : localRatioNormalizedStatement := by
  intro B k χ₁ χ₂ w₁ w₂ hB hw₁ hw₂ hm hw a ha
  simpa only [badCentre_eq_one hw] using localRatio B k χ₁ χ₂ w₁ w₂ hB hw₁ hw₂ hm a ha

theorem localRatioRandom : localRatioRandomStatement := by
  intro B k χ₁ χ₂ w₁ w₂ hB hw₁ hw₂ hm ν _ ha
  apply ae_all_iff.2
  intro h
  refine (Measure.ae_prod_iff_ae_ae (μ := ν) (ν := residueHaar) ?_).2 ?_
  · let L := comparisonModulus B k χ₁ χ₂
    let eval := fun (x : ProfiniteInt × ProfiniteInt) => translate h x.2
    have heval : Measurable eval := (translatePreserving h).measurable.comp measurable_snd
    have hr : Measurable (residue (L : ℕ)) :=
      (OrdinaryV89.ProfiniteInt.continuous_residue (L : ℕ)).measurable
    have hc : Measurable (fun v : ZMod (L : ℕ) × ZMod (L : ℕ) =>
        comparisonRatio B k χ₁ χ₂ w₁ w₂ v.1 v.2) := measurable_of_finite _
    have hl := measurableSet_eq_fun
      (((measurable_pi_apply h).comp ((measurableLocalFactorPath χ₁ w₁).comp measurable_snd)).div
        ((measurable_pi_apply h).comp ((measurableLocalFactorPath χ₂ w₂).comp
          (measurable_snd.add measurable_fst))))
      ((measurable_const (a := badCentre B w₁ w₂)).mul
        (hc.comp ((hr.comp measurable_fst).prodMk (hr.comp heval))))
    convert ((measurableRadialLiveSet B).preimage heval).compl.union hl using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage,
      Pi.div_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply, imp_iff_not_or]
    rfl
  · filter_upwards [ha] with a haa
    filter_upwards [localRatio B k χ₁ χ₂ w₁ w₂ hB hw₁ hw₂ hm a haa] with z hz
    exact hz h

theorem localFactorIgnoresInactive : localFactorIgnoresInactiveStatement := by
  classical
  intro B χ w hw S
  let fill : ((p : S) → PrimeIntegers p.val) → ProfiniteInt :=
    fun x p => if hp : p ∈ S then x ⟨p, hp⟩ else 1
  let project : ProfiniteInt → (p : S) → PrimeIntegers p.val := fun z p => z p.val
  let f (h : ℤ) (N : ℕ) (x : (p : S) → PrimeIntegers p.val) :=
    phaseApprox χ w N (fill (fun p => x p + (diagonal h) p.val))
  have hfill : Measurable fill := by
    apply Measurable.of_eval
    intro p
    by_cases hp : p ∈ S
    · simpa only [fill, dite_eq_left hp] using
        (measurable_pi_apply (⟨p, hp⟩ : S))
    · simpa only [fill, dite_eq_right hp] using
        (measurable_const : Measurable (fun _ : ((p : S) → PrimeIntegers p.val) =>
          (1 : PrimeIntegers p)))
  have hf (h : ℤ) (N : ℕ) : Measurable (f h N) :=
    (phaseApprox_measurable χ w N).comp (hfill.comp
      (Measurable.of_eval fun (p : S) => (measurable_pi_apply p).add
        (measurable_const (a := (diagonal h) p.val))))
  have hlim (h : ℤ) : ∃ n : ℕ → ℕ, ∀ᵐ z ∂residueHaar,
      Tendsto (fun i => f h (n i) (project z)) atTop (𝓝 (localFactorPath χ w z h)) := by
    have ht : TendstoInMeasure residueHaar (fun N z => phaseApprox χ w N (translate h z))
        atTop (fun z => localFactorPath χ w z h) :=
      (LocalSeries.localFactorVersions χ w hw).2 h
    obtain ⟨n, hn, ht⟩ := ht.exists_seq_tendsto_ae
    refine ⟨n, ?_⟩
    filter_upwards [ht, ResidueBasics.valuationsFinite] with z hz hfin
    let y := translate h z
    let u := fill (fun p => project z p + (diagonal h) p.val)
    have hy (p : Nat.Primes) : y p ≠ 0 :=
      fun he => hfin p h (extendedValuationAtZero p y he)
    have hkeep (p : Nat.Primes) (hp : p ∈ S) : u p = y p := dite_eq_left hp
    have hu (p : Nat.Primes) : u p ≠ 0 := by
      by_cases hp : p ∈ S
      · rw [hkeep p hp]; exact hy p
      · simp [u, fill, hp]
    apply hz.congr'
    filter_upwards [hn.tendsto_atTop.eventually (eventually_cutoff (conductorPrimes χ.level))]
      with i hi
    have hc (p : Nat.Primes) (hp : p.val ∈ (χ.level : ℕ).primeFactors) :
        p ∈ primesThrough (n i) := hi (Finset.mem_subtype.mpr hp)
    change phaseApprox χ w (n i) y = phaseApprox χ w (n i) u
    rw [phaseApprox_product _ _ _ _ hy hc, phaseApprox_product _ _ _ _ hu hc]
    congr 1
    apply Finset.prod_congr rfl
    intro p _
    by_cases hp : p ∈ S
    · rw [hkeep p hp]
    · have he : localPhasePair χ w p = (1, 1) := by
        by_contra he
        exact hp (Or.inr ⟨fun hb => hp (Or.inl hb), he⟩)
      rw [phasePiece_eq_one_of_pair he, phasePiece_eq_one_of_pair he]
  choose n hn using hlim
  let F : ((p : S) → PrimeIntegers p.val) → ShiftSpec.Path Circle :=
    fun x h => limUnder atTop (fun i => f h (n h i) x)
  have hF : Measurable F :=
    Measurable.of_eval fun h =>
      (StronglyMeasurable.limUnder (fun i => (hf h (n h i)).stronglyMeasurable)).measurable
  have heq : localFactorPath χ w =ᵐ[residueHaar] F ∘ project := by
    filter_upwards [ae_all_iff.2 hn] with z hz
    funext h
    exact (hz h).limUnder_eq.symm
  have hi := iIndepFun.indepFun_set S Sᶜ disjoint_compl_right
    ResidueHaar.coordinateLaws.1 (fun p => measurable_pi_apply p)
  exact ⟨F, hF, heq, (hi.comp hF measurable_id).congr heq.symm EventuallyEq.rfl⟩

end
end ComplexShiftLimits
