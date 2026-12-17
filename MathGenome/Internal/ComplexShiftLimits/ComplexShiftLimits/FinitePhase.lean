import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FinitePhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BadPrimes
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Prediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactPowers
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.GroupTheory.Archimedean

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactLimits
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

namespace ComplexShiftLimits.FinitePhase

open ShiftSpec ResidueSpec ApproximationSpec PhaseModelSpec RadialSpec ComplexModelSpec
open PredictionSpec ComplexAsMaskSpec EntropySpec FinitePhaseSpec
open ShiftLimits.Phase

noncomputable section

set_option maxHeartbeats 800000

open private trivialCharacter trivialCharacter_star twist_zero
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup
open private translate_preserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics
open private primesThroughTendsto from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
open private rootedPrediction zeroPrediction from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Prediction
open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

theorem rootsOfUnity_conditional : rootsOfUnityStatement := by
  classical
  intro f hf hfin
  have horder (n : Positive) (hn : f n ≠ 0) : IsOfFinOrder (f n) := by
    have hm (i : ℕ) : f (n ^ (i + 1)) = f n ^ (i + 1) := by
      induction i with
      | zero => simp
      | succ i hi => rw [pow_succ n, hf, hi, pow_succ (f n) (i + 1)]
    obtain ⟨i, j, hij, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem
      (f := fun i : ℕ => f (n ^ (i + 1))) (fun i => Set.mem_range_self _)
    rw [hm, hm] at heq
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨j - i, by omega, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (i + 1) hn)
    rw [← pow_add, show i + 1 + (j - i) = j + 1 by omega, mul_one, heq]
  let S := hfin.toFinset.erase 0
  let k := ∏ z ∈ S, orderOf z
  have hS (z : ℂ) : z ∈ S ↔ z ≠ 0 ∧ z ∈ Set.range f := by simp [S]
  have hk : 0 < k := Finset.prod_pos fun z hz => by
    obtain ⟨hz0, n, rfl⟩ := (hS z).mp hz
    exact (horder n hz0).orderOf_pos
  refine ⟨⟨k, hk⟩, fun n hn => ?_⟩
  exact orderOf_dvd_iff_pow_eq_one.mp
    (Finset.dvd_prod_of_mem orderOf ((hS _).2 ⟨hn, Set.mem_range_self n⟩))

theorem zeroLimit_conditional : zeroLimitStatement := by
  intro f hf h
  refine ⟨?_, zeroPrediction.2⟩
  change IsFullShiftLimit (ShiftSpec.extend f) BadPrimesSpec.zeroLaw
  rcases h with h | h
  · have he : f = fun _ => 0 := funext h
    rw [he]
    exact BadPrimes.identicallyZeroLimit.2
  · exact BadPrimes.fullZeroLimit f (fun m n _ => hf m n) h

private theorem norm_eq_one {z : ℂ} {k : Positive} (hz : z ^ (k : ℕ) = 1) :
    ‖z‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) k.ne_zero).mp
  rw [← norm_pow, hz, norm_one]

private theorem phase_prime_coe (f : Positive → ℂ) (k : Positive)
    (hk : ∀ n, f n ≠ 0 → f n ^ (k : ℕ) = 1) (p : Nat.Primes) :
    (FinitePhaseSpec.phaseExtension f p.val : ℂ) =
      if f ⟨p.val, p.property.pos⟩ = 0 then 1 else f ⟨p.val, p.property.pos⟩ := by
  classical
  unfold FinitePhaseSpec.phaseExtension
  rw [ofPrimeValues_apply_prime _ _ p.property]
  simp only [dite_eq_left p.property.pos]
  by_cases h : f ⟨p.val, p.property.pos⟩ = 0
  · simp [h]
  · simp [h, norm_eq_one (hk _ h)]

private theorem phase_pow_eq_one (f : Positive → ℂ) (k : Positive)
    (hk : ∀ n, f n ≠ 0 → f n ^ (k : ℕ) = 1) :
    FinitePhaseSpec.phaseExtension f ^ (k : ℕ) = 1 := by
  classical
  apply ext_on_primes
  intro p hp
  apply Subtype.ext
  rw [npow_eval, Circle.coe_pow, phase_prime_coe f k hk ⟨p, hp⟩]
  change (if f ⟨p, hp.pos⟩ = 0 then 1 else f ⟨p, hp.pos⟩) ^ (k : ℕ) = 1
  split_ifs with h
  · exact one_pow _
  · exact hk _ h

private theorem zero_twist : ShiftSpec.twist 0 = 1 := twist_zero

private theorem one_exact : IsExactPretence (1 : Phase) trivialCharacter 1 0 := by
  refine ⟨?_, by simp [trivialCharacter_star, zero_twist]⟩
  change Summable (fun p : Nat.Primes => Complex.arg ((1 : Phase) p.val : ℂ) ^ 2 / (p.val : ℝ))
  simp

private theorem exact_twist_zero {g : Phase} (k : Positive)
    (hk : g ^ (k : ℕ) = 1) {j : ℕ} {χ : ModelCharacter} {w : Phase} {t : ℝ}
    (h : IsExactPretence (g ^ j) χ w t) : t = 0 := by
  obtain ⟨ξ, u, hu⟩ := ApproximationAlgebra.exactCombinations (ι := Unit)
    (fun _ => g ^ j) (fun _ => χ) (fun _ => w) (fun _ => t)
    (fun _ => ((k : ℕ) : ℤ)) (fun _ => h)
  simp only [Fintype.prod_unique, Fintype.sum_unique, zpow_natCast, Int.cast_natCast] at hu
  rw [← pow_mul, Nat.mul_comm j, pow_mul, hk, one_pow] at hu
  have H := ExactPowers.uniqueParameters (1 : Phase) 0 ξ trivialCharacter u 1
    ((k : ℝ) * t) 0 (by simpa only [zpow_zero] using hu)
    (by simpa only [zpow_zero] using one_exact)
  exact (mul_eq_zero.mp H.2.2).resolve_left (by exact_mod_cast k.ne_zero)

private theorem exact_generator {g : Phase} (k : Positive) (hk : g ^ (k : ℕ) = 1) :
    ∃ e : Positive, exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) := by
  classical
  obtain ⟨G, hG⟩ := ApproximationAlgebra.exactPowersSubgroup g
  have hkg : ((k : ℕ) : ℤ) ∈ G := by
    change ((k : ℕ) : ℤ) ∈ (G : Set ℤ)
    rw [hG]
    exact ⟨trivialCharacter, 1, 0, by simpa only [zpow_natCast, hk] using one_exact⟩
  let p (n : ℕ) := 0 < n ∧ (n : ℤ) ∈ G
  have hn : ∃ n, p n := ⟨k, k.pos, hkg⟩
  let e : Positive := ⟨Nat.find hn, (Nat.find_spec hn).1⟩
  have he : IsLeast {a : ℤ | a ∈ G ∧ 0 < a} ((e : ℕ) : ℤ) := by
    constructor
    · exact ⟨(Nat.find_spec hn).2, by exact_mod_cast e.pos⟩
    · intro a ha
      rcases ha with ⟨haG, ha0⟩
      have ha' : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0.le
      have hpa : p a.toNat := ⟨by omega, by rwa [ha']⟩
      have hh : (e : ℕ) ≤ a.toNat := Nat.find_min' hn hpa
      omega
  exact ⟨e, hG.symm.trans (congrArg SetLike.coe (AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos he).symm)⟩

private theorem finite_character_primes (χ : ModelCharacter) :
    (Set.range fun p : Nat.Primes => ResidueSpec.characterStar χ p.val).Finite := by
  let C : Set ℂ := insert 1 (Set.range χ.character)
  have hC : C.Finite := (Set.finite_range χ.character).insert 1
  apply (hC.preimage ((Subtype.val_injective : Function.Injective ((↑) : Circle → ℂ)).injOn)).subset
  rintro _ ⟨p, rfl⟩
  change ((ShiftLimits.Phase.characterStar χ).toArithmeticSequence p.val) ∈ C
  have h := characterStar_apply_prime χ p.val p.property
  by_cases hp : p.val ∣ χ.character.conductor
  · have hp' : ((ShiftLimits.Phase.characterStar χ).toArithmeticSequence p.val) = 1 :=
      congrArg ((↑) : Circle → ℂ) (h.2 hp)
    rw [hp']
    exact Set.mem_insert _ _
  · rw [h.1 hp]
    exact Set.mem_insert_of_mem _ (Set.mem_range_self _)

private theorem finite_residual {g : Phase} (k : Positive) (hk : g ^ (k : ℕ) = 1)
    (j : ℕ) (χ : ModelCharacter) :
    (Set.range fun p : Nat.Primes => (g ^ j / ResidueSpec.characterStar χ) p.val).Finite := by
  let S : Set Circle := Set.range (ShiftLimits.rootOfUnity k)
  have hS : S.Finite := Set.finite_range _
  have hf := Set.Finite.image2 (fun (x y : Circle) => x / y)
    (hS.image (fun z => z ^ j)) (finite_character_primes χ)
  apply hf.subset
  rintro _ ⟨p, rfl⟩
  refine ⟨g p.val ^ j, ⟨g p.val, ?_, rfl⟩, ResidueSpec.characterStar χ p.val,
    Set.mem_range_self p, rfl⟩
  change g p.val ∈ Set.range (ShiftLimits.rootOfUnity k)
  rw [ShiftLimits.range_rootOfUnity]
  exact congrArg (fun v : Phase => v p.val) hk

private def exceptionalWeight (w : Phase) (p : Nat.Primes) : ℝ := by
  classical
  exact if w p.val ≠ 1 then (p.val : ℝ)⁻¹ else 0

private theorem arg_zero_iff (z : Circle) : Complex.arg (z : ℂ) = 0 ↔ z = 1 := by
  constructor
  · intro h
    simpa [h] using (Circle.exp_arg z).symm
  · rintro rfl
    simp

private theorem admissible_of_exceptional (w : Phase) (h : Summable (exceptionalWeight w)) :
    AdmissiblePhase w := by
  classical
  change Summable (fun p : Nat.Primes => Complex.arg (w p.val : ℂ) ^ 2 / (p.val : ℝ))
  refine Summable.of_nonneg_of_le (f := fun p => Real.pi ^ 2 * exceptionalWeight w p)
    (fun _ => by positivity) (fun p => ?_) (h.mul_left _)
  by_cases hn : w p.val = 1
  · simp [exceptionalWeight, hn]
  · simp only [exceptionalWeight, ite_eq_left hn, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact sq_le_sq.mpr (by simpa [abs_of_pos Real.pi_pos] using Complex.abs_arg_le_pi (w p.val : ℂ))

private theorem exceptional_of_admissible (w : Phase)
    (hf : (Set.range fun p : Nat.Primes => w p.val).Finite) (h : AdmissiblePhase w) :
    Summable (exceptionalWeight w) := by
  classical
  let invSquare (z : Circle) := (Complex.arg (z : ℂ) ^ 2)⁻¹
  obtain ⟨C, hC⟩ := (hf.image invSquare).bddAbove
  change Summable (fun p : Nat.Primes => Complex.arg (w p.val : ℂ) ^ 2 / (p.val : ℝ)) at h
  refine Summable.of_nonneg_of_le (f := fun p : Nat.Primes =>
    max 0 C * (Complex.arg (w p.val : ℂ) ^ 2 / (p.val : ℝ)))
      (fun p => by unfold exceptionalWeight; split <;> positivity) (fun p => ?_) (h.mul_left _)
  by_cases hn : w p.val = 1
  · simp [exceptionalWeight, hn]
  · have hs : Complex.arg (w p.val : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mt (arg_zero_iff _).1 hn)
    have hi : invSquare (w p.val) ≤ max 0 C :=
      (hC (Set.mem_image_of_mem _ (Set.mem_range_self p))).trans (le_max_right _ _)
    have hle := mul_le_mul_of_nonneg_right hi (by positivity :
      0 ≤ Complex.arg (w p.val : ℂ) ^ 2 / (p.val : ℝ))
    dsimp only [invSquare] at hle
    rw [← mul_div_assoc, inv_mul_cancel₀ hs] at hle
    simpa only [exceptionalWeight, ite_eq_left hn, one_div] using hle

private theorem residual_prime (g : Phase) (j : ℕ) (χ : ModelCharacter) (p : Nat.Primes) :
    (g ^ j / ResidueSpec.characterStar χ) p.val ≠ 1 ↔ g p.val ^ j ≠ ResidueSpec.characterStar χ p.val := by
  change g p.val ^ j / ResidueSpec.characterStar χ p.val ≠ 1 ↔ _
  exact not_congr div_eq_one

private theorem exact_iff_exceptional {g : Phase} (k : Positive) (hk : g ^ (k : ℕ) = 1)
    (j : ℕ) : (j : ℤ) ∈ exactPowers g ↔ ExceptionalPower g j := by
  classical
  constructor
  · rintro ⟨χ, w, t, h⟩
    rw [zpow_natCast] at h
    have ht := exact_twist_zero k hk h
    subst t
    have he : g ^ j / ResidueSpec.characterStar χ = w := by
      rw [h.2, zero_twist, mul_one, mul_comm, mul_div_cancel_right]
    refine ⟨χ, ?_⟩
    have hs := exceptional_of_admissible w (he ▸ finite_residual k hk j χ) h.1
    rw [← he] at hs
    have heq (p : Nat.Primes) : exceptionalWeight (g ^ j / ResidueSpec.characterStar χ) p =
        (if g p.val ^ j ≠ ResidueSpec.characterStar χ p.val then (p.val : ℝ)⁻¹ else 0) := by
      unfold exceptionalWeight
      exact if_congr (residual_prime g j χ p) rfl rfl
    exact hs.congr heq
  · rintro ⟨χ, hχ⟩
    let w := g ^ j / ResidueSpec.characterStar χ
    refine ⟨χ, w, 0, ?_, ?_⟩
    · apply admissible_of_exceptional
      refine hχ.congr fun p => ?_
      unfold w exceptionalWeight
      exact if_congr (residual_prime g j χ p).symm rfl rfl
    · rw [zpow_natCast, zero_twist, mul_one, mul_comm, div_mul_cancel]

private theorem centre_converges (w : Phase) (h : Summable (exceptionalWeight w)) :
    ∃ η : Circle, Tendsto (ResidueSpec.centreRotation w) atTop (𝓝 η) := by
  classical
  let a (p : Nat.Primes) := principalAngle w p * valuationMean p
  have hs : Summable a := by
    refine Summable.of_norm_bounded (g := fun p => (2 * Real.pi) * exceptionalWeight w p)
      (h.mul_left _) (fun p => ?_)
    have h2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    have hv : 0 ≤ valuationMean p := one_div_nonneg.mpr (by linarith)
    have hv' : valuationMean p ≤ 2 * (p.val : ℝ)⁻¹ := by
      change 1 / ((p.val : ℝ) - 1) ≤ 2 * (p.val : ℝ)⁻¹
      rw [← div_eq_mul_inv]
      exact (div_le_div_iff₀ (by linarith) (by linarith)).2 (by linarith)
    by_cases hn : w p.val = 1
    · simp [a, ResidueSpec.principalAngle, hn, exceptionalWeight]
    · simp only [a, norm_mul, Real.norm_eq_abs, abs_of_nonneg hv, exceptionalWeight, ite_eq_left hn]
      calc
        _ ≤ Real.pi * valuationMean p :=
          mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) hv
        _ ≤ Real.pi * (2 * (p.val : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hv' Real.pi_pos.le
        _ = _ := by ring
  exact ⟨Circle.exp (∑' p, a p),
    Circle.exp.continuous.continuousAt.tendsto.comp (hs.hasSum.comp primesThroughTendsto)⟩

private theorem phase_factorization (f : Positive → ℂ) (hf : IsCompletelyMultiplicative f)
    (hnonzero : ∃ n, f n ≠ 0) (k : Positive) (hk : ∀ n, f n ≠ 0 → f n ^ (k : ℕ) = 1) :
    ∀ m : Positive, f m = (‖f m‖ : ℂ) * ↑(FinitePhaseSpec.phaseExtension f m.val) := by
  obtain ⟨n, hn⟩ := hnonzero
  have hone : f 1 = 1 := by
    apply mul_right_cancel₀ hn
    simpa only [one_mul] using (hf 1 n).symm
  let g := FinitePhaseSpec.phaseExtension f
  have h (m : ℕ) : ∀ hm : 0 < m, f ⟨m, hm⟩ = (‖f ⟨m, hm⟩‖ : ℂ) * ↑(g m) := by
    induction m using Nat.recOnMul with
    | zero => omega
    | one => intro; simp [hone, g]
    | prime p hp =>
      intro hpos
      rw [phase_prime_coe f k hk ⟨p, hp⟩]
      split_ifs with h0
      · simp [h0]
      · simp [norm_eq_one (hk _ h0)]
    | mul a b ha hb =>
      intro hab
      have ha' : 0 < a := Nat.pos_of_ne_zero (fun ho => by simp [ho] at hab)
      have hb' : 0 < b := Nat.pos_of_ne_zero (fun ho => by simp [ho] at hab)
      let m : Positive := ⟨a, ha'⟩
      let n : Positive := ⟨b, hb'⟩
      change f (m * n) = (‖f (m * n)‖ : ℂ) * ↑(g (a * b))
      rw [hf m n, norm_mul, Complex.ofReal_mul, g.map_mul ha' hb', Circle.coe_mul]
      calc
        f ⟨a, ha'⟩ * f ⟨b, hb'⟩ =
            ((‖f ⟨a, ha'⟩‖ : ℂ) * ↑(g a)) * ((‖f ⟨b, hb'⟩‖ : ℂ) * ↑(g b)) :=
          congrArg₂ (· * ·) (ha ha') (hb hb')
        _ = _ := by ac_rfl
  exact fun m => h m.val m.pos

private theorem radial_centre_zero (B : Set Nat.Primes) (N : ℕ) :
    radialCentre B (fun _ => 0) N = 0 := by
  classical
  simp [RadialSpec.radialCentre, RadialSpec.smallRadialWeight]

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace

private theorem radial_limit_of_marked (f : Positive → ℂ) (hf : IsCompletelyMultiplicative f)
    (B : Set Nat.Primes) (ha : AdmissibleRadial B (fun _ => 0))
    (hd : RadialLimitSpec.HasRadialData (fun n => ‖f n‖) B (fun _ => 0))
    (g : Phase) (hg : ∀ m : Positive, f m = (‖f m‖ : ℂ) * ↑(g m.val))
    (μ : MarkedLaw Circle) (N : ℕ → Positive)
    (hμ : IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N μ) :
    IsShiftLimitAlong (fun _ => ShiftSpec.extend f) N
      ((radialPhaseMarkedLaw B (fun _ => 0) 0 μ).map (fun x => x.2.2)) := by
  let A := ℝ × Path Circle
  let swap (v : MarkedPhaseSample) : A × ProfiniteInt := (v.2, v.1)
  have hswap : Continuous swap := continuous_snd.prodMk continuous_fst
  let read (v : (A × ProfiniteInt) × Path (ℝ × ℝ)) : Path ℂ :=
    fun h => ((v.2 h).2 : ℂ) * (v.1.1.2 h : ℂ)
  have hread : Continuous read := by
    apply continuous_pi
    intro h
    exact (Complex.continuous_ofReal.comp ((continuous_apply h).comp continuous_snd).snd).mul
      (continuous_subtype_val.comp ((continuous_apply h).comp continuous_fst.fst.snd))
  let x (j n : ℕ) : A :=
    ((n : ℝ) / ((N j : ℕ) : ℝ), ShiftLimits.ProcessSpec.shiftedRow g.circleExtend n)
  have hm : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n => (x j n, (n : ProfiniteInt)))) atTop (𝓝 (μ.map swap)) := by
    have hh := (ProbabilityMeasure.continuous_map hswap).continuousAt.tendsto.comp hμ.2
    change Tendsto (fun j => (ShiftSpec.markedEmpiricalLaw g.circleExtend (N j)).map swap)
      atTop (𝓝 (μ.map swap)) at hh
    simpa only [ShiftSpec.markedEmpiricalLaw, probability_map_comp _ (measurable_of_countable _) hswap.measurable,
      x, swap, Function.comp_def, ShiftSpec.uniformPrefix] using hh
  have hnorm : IsCompletelyMultiplicative (fun n => ‖f n‖) := by
    intro m n
    change ‖f (m * n)‖ = ‖f m‖ * ‖f n‖
    rw [hf m n, norm_mul]
  have hR := RadialLimit.adjoinRadial N x (μ.map swap) (fun n => ‖f n‖) B
    (fun _ => 0) hnorm hd ha hμ.1 hm
  have ht := (ProbabilityMeasure.continuous_map hread).continuousAt.tendsto.comp hR
  have hr (j n : ℕ) :
      read ((x j n, (n : ProfiniteInt)), fun h : ℤ =>
        RadialLimitSpec.normalizedObservation (fun n => ‖f n‖) B (fun _ => 0)
          (N j) ((n : ℤ) + h)) =
        ShiftLimits.ProcessSpec.shiftedRow (ShiftSpec.extend f) n := by
    funext h
    let i : ℤ := (n : ℤ) + h
    change ((RadialLimitSpec.normalizedObservation (fun n => ‖f n‖) B (fun _ => 0)
      (N j) i).2 : ℂ) * ↑(g.circleExtend i) = ShiftSpec.extend f i
    by_cases hi : 0 < i
    · simpa [RadialLimitSpec.normalizedObservation, ShiftSpec.extend, hi, radial_centre_zero,
        ShiftLimits.Phase.circleExtend] using (hg ⟨i.toNat, by omega⟩).symm
    · rw [circleExtend_of_nonpos g (le_of_not_gt hi)]
      simp [RadialLimitSpec.normalizedObservation, ShiftSpec.extend, hi]
  let a : RadialLogWeights B := fun _ => 0
  let R (u : A × ProfiniteInt) := (u, RadialLimitSpec.radialObservation B a u.2)
  have hO : Measurable (RadialLimitSpec.radialObservation B a) := by
    apply Measurable.of_eval
    intro h
    exact ((measurableRadialMask B).prodMk (measurableRadialRadius B a)).comp
      (translate_preserving h).measurable
  have hRmeas : Measurable R := measurable_id.prodMk (hO.comp measurable_snd)
  have hC := ComplexShiftLimits.measurableComplexMarkedWord B a 0
  have hlimit :
      (((μ.map swap).map R).map read) =
        (radialPhaseMarkedLaw B a 0 μ).map (fun x => x.2.2) := by
    change _ = (μ.map (ComplexModelSpec.complexMarkedWord B a 0)).map (Prod.snd ∘ Prod.snd)
    rw [probability_map_comp _ hRmeas hread.measurable,
      probability_map_comp _ hswap.measurable (hread.measurable.comp hRmeas),
      probability_map_comp _ hC (measurable_snd.comp measurable_snd)]
    congr 1
    funext v h
    simp [read, Function.comp_def, R, swap, RadialLimitSpec.radialObservation,
      ComplexModelSpec.complexMarkedWord, ComplexModelSpec.complexWord, RadialSpec.radialRadiusPath]
  change Tendsto (fun j => ((uniformPrefix (N j)).map _).map read)
    atTop (𝓝 ((((μ.map swap).map R).map read))) at ht
  rw [hlimit] at ht
  simp only [probability_map_comp _ (measurable_of_countable _) hread.measurable] at ht
  refine ⟨hμ.1, ?_⟩
  exact ht.congr (fun j => by
    change (uniformPrefix (N j)).map _ = (uniformPrefix (N j)).map _
    congr 1
    exact funext (hr j))

private theorem uniform_live (B : Set Nat.Primes) (a : RadialLogWeights B)
    (χ : ModelCharacter) (w : Phase) (e : Positive)
    (x : Path ((ProfiniteInt × Circle) × ℂ)) (h : ℤ)
    (hl : translate h (x 0).1.1 ∈ radialLiveSet B) :
    ∃ v : Fin (e : ℕ) → ℂ, Function.Injective v ∧ (∀ i, v i ≠ 0) ∧
      (rootedK B a 0 χ w e ComplexAsMaskSpec.fixedNoise x h : Measure ℂ) =
        (uniformOn (Set.univ : Set (Fin (e : ℕ)))).map v := by
  let z := (x 0).1.1
  let d := localFactorPath χ w z h * (x h).1.2
  let A := scale B a 0 z h
  let s := ShiftLimits.rootSection e d
  let v := fun i => A (s * ShiftLimits.rootOfUnity e i)
  have hn : (radialAmplitude B a 0 (translate h z) : ℂ) ≠ 0 := by
    have hp := (ComplexShiftLimits.radialRadiusPosIff B a (translate h z)).2 hl
    exact_mod_cast (mul_pos (Real.exp_pos 0) hp).ne'
  refine ⟨v, ?_, fun i => mul_ne_zero hn (Circle.coe_ne_zero _), ?_⟩
  · intro i j hij
    apply ShiftLimits.rootOfUnity_injective e
    apply mul_left_cancel (a := s)
    apply Subtype.ext
    exact mul_left_cancel₀ hn hij
  have ha : Measurable A := measurable_const.mul measurable_subtype_coe
  change ((ShiftLimits.liftLaw e (ShiftLimits.ProcessSpec.rotateLaw d ComplexAsMaskSpec.fixedNoise)) :
    Measure Circle).map A = _
  have hd : (ShiftLimits.ProcessSpec.rotateLaw d ComplexAsMaskSpec.fixedNoise : Measure Circle) =
      Measure.dirac d := by
    rw [ShiftLimits.ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map]
    change (Measure.dirac (1 : Circle)).map (fun u => d * u) = _
    rw [Measure.map_dirac' (by fun_prop), mul_one]
  change ((ShiftLimits.rootKernel e) ∘ₘ
    (ShiftLimits.ProcessSpec.rotateLaw d ComplexAsMaskSpec.fixedNoise : Measure Circle)).map A = _
  rw [hd, Measure.dirac_bind (ShiftLimits.rootKernel e).measurable, ShiftLimits.rootKernel_apply]
  change ((ShiftLimits.ProcessSpec.rotateLaw s (ShiftLimits.uniformRoots e)) : Measure Circle).map A = _
  simp only [ShiftLimits.ProcessSpec.rotateLaw, ProbabilityMeasure.toMeasure_map]
  have hb : Measurable (fun u : Circle => s * u) := measurable_const.mul measurable_id
  rw [Measure.map_map ha hb]
  change (((uniformOn (Set.univ : Set (Fin (e : ℕ)))).map (ShiftLimits.rootOfUnity e))).map
    (A ∘ fun u : Circle => s * u) = _
  rw [Measure.map_map (ha.comp hb) (measurable_of_countable _)]
  rfl

theorem nonzeroLimit_conditional
    (marked : ExactLimitsSpec.markedLimitStatement) : nonzeroLimitStatement := by
  classical
  intro f hf hfin hn hB
  obtain ⟨k, hk⟩ := rootsOfUnity_conditional f hf hfin
  let g := FinitePhaseSpec.phaseExtension f
  have hg : g ^ (k : ℕ) = 1 := phase_pow_eq_one f k hk
  obtain ⟨e, he⟩ := exact_generator k hg
  have hemem : ((e : ℕ) : ℤ) ∈ exactPowers g := by
    rw [he]
    exact Int.mem_zmultiples_iff.mpr (dvd_refl _)
  have hleast : IsLeast {j : ℕ | 0 < j ∧ ExceptionalPower g j} (e : ℕ) := by
    refine ⟨⟨e.pos, (exact_iff_exceptional k hg _).1 hemem⟩, ?_⟩
    intro j hj
    have hj' := (exact_iff_exceptional k hg j).2 hj.2
    rw [he] at hj'
    have hd : (e : ℕ) ∣ j := Int.natCast_dvd_natCast.mp (Int.mem_zmultiples_iff.mp hj')
    exact Nat.le_of_dvd hj.1 hd
  obtain ⟨χ, w, t, hw⟩ := hemem
  rw [zpow_natCast] at hw
  have ht := exact_twist_zero k hg hw
  subst t
  have hwid : g ^ (e : ℕ) / ResidueSpec.characterStar χ = w := by
    rw [hw.2, zero_twist, mul_one, mul_comm, mul_div_cancel_right]
  have hs := exceptional_of_admissible w (hwid ▸ finite_residual k hg _ χ) hw.1
  obtain ⟨η, hη⟩ := centre_converges w hs
  let μ := phaseModelMarkedLaw (.fixed e χ w 0 η)
  have hmarked (N : ℕ → Positive) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
      IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N μ :=
    marked g e χ w 0 he hw N η hN (by
      simpa [PhaseModelSpec.fixedPhaseCentre, zero_twist, Function.comp_def] using hη.comp hN)
  refine ⟨e, χ, w, η, he, hleast, hw, hη, hmarked, ?_⟩
  let B := badPrimes f
  let a : RadialLogWeights B := fun _ => 0
  let ν := complexModelLaw (.nonzero B a 0 (.fixed e χ w 0 η))
  have ha : AdmissibleRadial B a := ⟨by simpa [one_div] using hB, by simp [a]⟩
  have hd : RadialLimitSpec.HasRadialData (fun n => ‖f n‖) B a := by
    intro p
    change ‖f ⟨p.val, p.property.pos⟩‖ =
      if hp : p ∈ B then 0 else Real.exp (a ⟨p, hp⟩)
    by_cases hp : p ∈ B
    · rw [dite_eq_left hp]
      exact norm_eq_zero.mpr hp
    · rw [dite_eq_right hp]
      simpa [a] using norm_eq_one (hk _ hp)
  have hfull : IsFullShiftLimit (ShiftSpec.extend f) ν := by
    apply tendsto_iff_seq_tendsto.mpr
    intro N hN
    exact (radial_limit_of_marked f hf B ha hd g (phase_factorization f hf hn k hk)
      μ N (hmarked N (tendsto_PNat_val_atTop_atTop.comp hN))).2
  obtain ⟨M, hM⟩ := ComplexShiftLimits.complexMask B a 0 (fun _ => 1) ha measurable_const
  have hδ := (ComplexShiftLimits.liveMask M B a 0 (fun _ => 1) ha hM).2.1
  let ρ : AbstractMaskSpec.MaskNoise := ⟨ComplexAsMaskSpec.fixedNoise, ComplexShiftLimits.fixedNoise⟩
  have hP : RootedPrediction B a 0 χ w e ComplexAsMaskSpec.fixedNoise (.fixed 0 η) ν :=
    rootedPrediction ha e ρ (.fixed 0 η) ν ((ComplexShiftLimits.complexMaskObservation B a 0 χ w e).1 0 η)
  have h0 : atomicEntropy ComplexAsMaskSpec.fixedNoise = 0 := (AtomicEntropy.zeroIffDirac _).2 ⟨1, rfl⟩
  exact ⟨hfull, hδ, hP, by simpa only [h0, add_zero] using hP.2.1,
    uniform_live B a χ w e⟩

theorem fullConvergence_conditional
    (marked : ExactLimitsSpec.markedLimitStatement) : fullConvergenceStatement := by
  classical
  intro f hf hfin
  by_cases he : ∃ n, f n ≠ 0
  · by_cases hs : Summable (fun p : badPrimes f => (p.val.val : ℝ)⁻¹)
    · obtain ⟨e, χ, w, η, _, _, _, _, _, h, _⟩ :=
        nonzeroLimit_conditional marked f hf hfin he hs
      exact ⟨_, h⟩
    · refine ⟨_, (zeroLimit_conditional f hf (Or.inr ?_)).1⟩
      intro h
      apply hs
      apply (summable_subtype_iff_indicator (s := badPrimes f)
        (f := fun p : Nat.Primes => (p.val : ℝ)⁻¹)).2
      convert h using 1
      ext p
      simp [badPrimes, Set.indicator]
      rfl
  · push Not at he
    exact ⟨_, (zeroLimit_conditional f hf (Or.inl he)).1⟩

end
end ComplexShiftLimits.FinitePhase

theorem _root_.«ComplexShiftLimits».«FinitePhase».«fullConvergence» : _root_.«ComplexShiftLimits».«FinitePhaseSpec».«fullConvergenceStatement» :=
  @_root_.«ComplexShiftLimits».«FinitePhase».«fullConvergence_conditional» (@_root_.«ComplexShiftLimits».«ExactLimits».«markedLimit»)
theorem _root_.«ComplexShiftLimits».«FinitePhase».«nonzeroLimit» : _root_.«ComplexShiftLimits».«FinitePhaseSpec».«nonzeroLimitStatement» :=
  @_root_.«ComplexShiftLimits».«FinitePhase».«nonzeroLimit_conditional» (@_root_.«ComplexShiftLimits».«ExactLimits».«markedLimit»)
theorem _root_.«ComplexShiftLimits».«FinitePhase».«rootsOfUnity» : _root_.«ComplexShiftLimits».«FinitePhaseSpec».«rootsOfUnityStatement» :=
  @_root_.«ComplexShiftLimits».«FinitePhase».«rootsOfUnity_conditional»
theorem _root_.«ComplexShiftLimits».«FinitePhase».«zeroLimit» : _root_.«ComplexShiftLimits».«FinitePhaseSpec».«zeroLimitStatement» :=
  @_root_.«ComplexShiftLimits».«FinitePhase».«zeroLimit_conditional»
