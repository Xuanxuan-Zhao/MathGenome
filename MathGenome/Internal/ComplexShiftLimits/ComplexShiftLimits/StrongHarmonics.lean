import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.StrongHarmonics
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MomentInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StrongExclusion
import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.HaarHarmonics
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace ComplexShiftLimits.StrongHarmonics

open ShiftSpec StrongHarmonicsSpec
open ShiftLimits.MomentsSpec
open private harmonic_condExp_iff from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.HarmonicDistance
open private fourierMoment_circleHaar_of_ne_zero processMoment_eq_zero_of_origin
  zpow_neg_eq_conj from MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.HaarHarmonics
open private stronglyAperiodic_iff_uniform from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StrongExclusion

private theorem vanishing_iff_moments (X : ProcessLaw Circle) (b : Positive) :
    VanishingHarmonic X b ↔
      ∀ (H : Finset ℤ), 0 ∉ H → ∀ a : ℤ → ℤ,
      (∫ x, (x 0 : ℂ) ^ (b : ℕ) * circleMonomial H a x ∂(X : Measure _)) = 0 := by
  have hfield : ShiftLimits.StructureSpec.observationField
      {i : ℤ | i ≠ 0} (id : Path Circle → Path Circle) = otherSiteField := rfl
  simpa only [VanishingHarmonic, ShiftLimits.StructureSpec.siteConditionalExpectation,
    hfield, id_eq, zpow_natCast, ShiftLimits.circleMonomial] using
      harmonic_condExp_iff X ((b : ℕ) : ℤ)

private theorem vanishing_of_strong (g : Phase) (b : Positive)
    (hg : StronglyAperiodic (g ^ (b : ℕ))) (X : ProcessLaw Circle)
    (hX : X ∈ shiftLimitSet g.circleExtend) : VanishingHarmonic X b := by
  classical
  obtain ⟨N, hN⟩ := hX
  apply (vanishing_iff_moments X b).mpr
  intro H hH a
  let c := Function.update a 0 ((b : ℕ) : ℤ)
  have hc0 : c 0 = (b : ℕ) := by simp [c]
  have heq :
      (∫ x, (x 0 : ℂ) ^ (b : ℕ) * circleMonomial H a x ∂(X : Measure _)) =
        processMoment X (insert 0 H) c := by
    apply integral_congr_ae
    filter_upwards with x
    unfold circleMonomial
    rw [Finset.prod_insert hH, hc0, zpow_natCast]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hi0 : i ≠ 0 := fun h => hH (h ▸ hi)
    simp [c, hi0]
  rw [heq]
  by_contra hn
  obtain ⟨C, _, hC⟩ := ComplexShiftLimits.momentInverse g N X hN (insert 0 H) c hn
  have hb : c 0 ≠ 0 := by rw [hc0]; exact_mod_cast b.ne_zero
  choose χ t hχ ht _ hd using fun j => hC j 0 (Finset.mem_insert_self _ _) hb
  apply strongExclusionBoundedConductor (g ^ (b : ℕ)) N χ t C hg hN.1
  exact Eventually.of_forall fun j =>
    ⟨hχ j, by simpa only [hc0, zpow_natCast, Companion.AnalyticDataSpec.twistPhase] using hd j, ht j⟩

/-- The zero-extended character used by the classical harmonic criterion
differs from the completed primitive character only at conductor primes. -/
private theorem strong_of_classical_distance (F : Phase)
    (hF : OrdinaryV89.D F.toArithmeticSequence) : StronglyAperiodic F := by
  classical
  rw [stronglyAperiodic_iff_uniform]
  intro χ B
  let : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
  let E := ∑ p ∈ χ.character.conductor.primeFactors, 1 / (p : ℝ)
  have h := (OrdinaryV89.dAtHeight_iff_uniform 1 F.toArithmeticSequence).mp hF
    (χ.level : ℕ) χ.character (B + E)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN t ht
  have hN' := hN t (by simpa only [Real.rpow_one] using ht)
  have hzero : OrdinaryV89.pretentiousDistanceSq F.toArithmeticSequence
      (OrdinaryV89.characterTwist χ.character t) (N : ℝ) =
      AffineDataSpec.affineDistanceZero N (fun n => (F (n : ℕ) : ℂ)) χ t := by
    rw [OrdinaryV89.pretentiousDistanceSq_twist]
    unfold AffineDataSpec.affineDistanceZero
    rw [show LocalUniformity.primesUpTo (N : ℝ) = (Finset.Icc 1 N).filter Nat.Prime by
      simp [LocalUniformity.primesUpTo]]
    apply Finset.sum_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have htwist : LocalUniformity.archimedeanTwist (-t) p =
        (ShiftSpec.twist (-t) p : ℂ) := by
      change Complex.exp ((↑(-t) : ℂ) * Complex.I * (Real.log (p : ℝ) : ℂ)) =
        Complex.exp ((↑(-t * Real.log (p : ℝ)) : ℂ) * Complex.I)
      push_cast
      congr 1
      ring
    simp only [ShiftLimits.Phase.toArithmeticSequence, max_eq_left hp1, htwist,
      OrdinaryV89.characterSequence, LocalUniformity.characterSequence] 
    rfl
  have hcost := affineDistanceZeroCost N (fun n => (F (n : ℕ) : ℂ)) χ t
    (fun n => (Circle.norm_coe (F (n : ℕ))).le)
  rw [hzero] at hN'
  exact (le_sub_iff_add_le.mpr hN').trans (sub_le_comm.mp ((abs_le.mp hcost).2))

theorem strongHarmonics : strongHarmonicsStatement := by
  intro g b
  refine ⟨?_, vanishing_of_strong g b⟩
  intro h
  have hb : ((b : ℕ) : ℤ) ≠ 0 := by exact_mod_cast b.ne_zero
  apply strong_of_classical_distance
  rw [← zpow_natCast]
  apply (ShiftLimits.harmonicDistance_iff g ((b : ℕ) : ℤ) hb).mpr
  intro X hX
  have hfield : ShiftLimits.StructureSpec.observationField
      {i : ℤ | i ≠ 0} (id : Path Circle → Path Circle) = otherSiteField := rfl
  simpa only [VanishingHarmonic, ShiftLimits.StructureSpec.siteConditionalExpectation,
    hfield, id_eq, zpow_natCast] using h X hX

open ShiftLimits.ProcessSpec (iid circleHaar Stationary)

private theorem iid_vanishing (b : Positive) : VanishingHarmonic (iid circleHaar) b := by
  classical
  apply (vanishing_iff_moments _ b).mpr
  intro H hH a
  let c := Function.update a 0 ((b : ℕ) : ℤ)
  have hc : c 0 = (b : ℕ) := by simp [c]
  have hb : c 0 ≠ 0 := by rw [hc]; exact_mod_cast b.ne_zero
  have hm := (ShiftLimits.processLaw_eq_iid_iff_moments (iid circleHaar) circleHaar).mp
    rfl (insert 0 H) c
  rw [Finset.prod_eq_zero (f := fun i => fourierMoment circleHaar (c i)) (Finset.mem_insert_self _ _)
    (fourierMoment_circleHaar_of_ne_zero hb)] at hm
  rw [← hm]
  apply integral_congr_ae
  filter_upwards with x
  unfold circleMonomial
  rw [Finset.prod_insert hH, hc, zpow_natCast]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hi0 : i ≠ 0 := fun h => hH (h ▸ hi)
  simp [c, hi0]

private theorem iid_of_vanishing {X : ProcessLaw Circle} (hstat : Stationary X)
    (h : ∀ b : Positive, VanishingHarmonic X b) : X = iid circleHaar := by
  classical
  have hp (a : ℤ) (ha : 0 < a) (H : Finset ℤ) (hH : 0 ∉ H) (c : ℤ → ℤ) :
      (∫ x, (x 0 : ℂ) ^ a * circleMonomial H c x ∂(X : Measure _)) = 0 := by
    let b : Positive := ⟨a.toNat, by omega⟩
    have hb : ((b : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha.le
    simpa only [← zpow_natCast, hb] using (vanishing_iff_moments X b).mp (h b) H hH c
  apply (ShiftLimits.processLaw_eq_iid_iff_moments X circleHaar).mpr
  intro H c
  by_cases hs : ∃ i ∈ H, c i ≠ 0
  · obtain ⟨i, hi, hci⟩ := hs
    rw [Finset.prod_eq_zero (f := fun i => fourierMoment circleHaar (c i)) hi (fourierMoment_circleHaar_of_ne_zero hci)]
    apply processMoment_eq_zero_of_origin X hstat H c i hi
    intro K hK a
    rcases lt_or_gt_of_ne hci with hn | hpos
    · have hz := hp (-c i) (neg_pos.mpr hn) K hK (fun j => -a j)
      have he (x : Path Circle) :
          (x 0 : ℂ) ^ (-c i) * circleMonomial K (fun j => -a j) x =
            conj ((x 0 : ℂ) ^ c i * circleMonomial K a x) := by
        simp only [circleMonomial, map_mul, map_prod, zpow_neg_eq_conj]
      simp_rw [he, integral_conj] at hz
      apply (starRingEnd ℂ).injective
      simpa only [map_zero] using hz
    · exact hp _ hpos K hK a
  · have hz (i : ℤ) (hi : i ∈ H) : c i = 0 := by
      by_contra hn
      exact hs ⟨i, hi, hn⟩
    rw [Finset.prod_congr rfl (fun i hi => by rw [hz i hi, ShiftLimits.fourierMoment_zero]),
      Finset.prod_const_one]
    have hprod (x : Path Circle) : circleMonomial H c x = 1 :=
      Finset.prod_eq_one fun i hi => by rw [hz i hi, zpow_zero]
    simp [processMoment, hprod]

theorem iidHaarConvergence : iidHaarConvergenceStatement := by
  intro g
  constructor
  · intro h b
    apply (strongHarmonics g b).mp
    intro X hX
    obtain ⟨N, hN, hlim⟩ := hX
    have hN' : Tendsto N atTop atTop := by
      apply tendsto_atTop.mpr
      intro n
      exact (hN.eventually_ge_atTop (n : ℕ)).mono fun _ hj => hj
    rw [tendsto_nhds_unique hlim (h.comp hN')]
    exact iid_vanishing b
  · intro h
    apply tendsto_of_subseq_tendsto
    intro N hN
    obtain ⟨φ, X, _, hlim, hstat⟩ := ShiftLimits.exists_shiftLimit_subsequence
      (fun _ => g.circleExtend) N (tendsto_PNat_val_atTop_atTop.comp hN)
    have hX : X ∈ shiftLimitSet g.circleExtend := ⟨N ∘ φ, hlim⟩
    have he := iid_of_vanishing hstat (fun b => (strongHarmonics g b).mpr (h b) X hX)
    exact ⟨φ, he ▸ hlim.2⟩

end ComplexShiftLimits.StrongHarmonics
