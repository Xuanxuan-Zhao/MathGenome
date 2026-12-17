import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Stabilize
import Mathlib.Data.Finsupp.Encodable
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.FiniteFourier
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RotationTail

open Filter MeasureTheory
open scoped Topology BigOperators

set_option synthInstance.maxSize 1024

namespace ArithmeticShiftLaws

open CharacterDataSpec (CharacterExponent CharacterComparison ComparisonSucceeds
  StabilizedComparisonTests admissibleExponents IsCharacterComparisonAlong
  IsCharacterComparisonFamily zeroCharacterComparison comparisonPhase comparisonQuotient
  characterMonomial residualPhase characterPrimeAngle HasCharacterCentreLimit HasResidualMeanLimit)
open CharacterPhaseSpec (primeDistance)
open ShiftLimits.Phase (delta sqrt_delta_triangle sqrt_delta_mul)

noncomputable section

abbrev jointSampleLaw := @StabilizeSpec.jointSampleLaw
abbrev HasResidualBounds := @StabilizeSpec.HasResidualBounds

theorem stabilizeComparisonTests : StabilizeSpec.stabilizeComparisonTestsStatement := by
  classical
  intro I _ N f
  let tests (j : ℕ) (a : CharacterExponent I × ℕ) : Bool :=
    decide (ComparisonSucceeds (N j) (characterMonomial (f j) a.1) a.2)
  obtain ⟨b, φ, hφ, hb⟩ := SeqCompactSpace.tendsto_subseq tests
  refine ⟨φ, hφ, fun a C _ => ?_⟩
  have hc := tendsto_pi_nhds.mp hb (a, C)
  rw [nhds_discrete, tendsto_pure] at hc
  cases h : b (a, C)
  · right
    filter_upwards [hc] with j hj
    simpa [tests, h] using hj
  · left
    filter_upwards [hc] with j hj
    simpa [tests, h] using hj

theorem stabilizedTestsSubsequence : StabilizeSpec.stabilizedTestsSubsequenceStatement := by
  intro I N f φ hs hφ
  have pos (a : CharacterExponent I) (C : ℕ)
      (h : ∀ᶠ j in atTop, ComparisonSucceeds (N j) (characterMonomial (f j) a) C) :
      ∀ᶠ j in atTop, ComparisonSucceeds (N (φ j)) (characterMonomial (f (φ j)) a) C :=
    hφ.tendsto_atTop.eventually h
  have neg (a : CharacterExponent I) (C : ℕ)
      (h : ∀ᶠ j in atTop, ¬ ComparisonSucceeds (N j) (characterMonomial (f j) a) C) :
      ∀ᶠ j in atTop, ¬ ComparisonSucceeds (N (φ j)) (characterMonomial (f (φ j)) a) C :=
    hφ.tendsto_atTop.eventually h
  refine ⟨fun a C hC => (hs a C hC).imp (pos a C) (neg a C), ?_⟩
  ext a
  constructor
  · rintro ⟨C, hC, h⟩
    rcases hs a C hC with hp | hn
    · exact ⟨C, hC, hp⟩
    · exact (by
        obtain ⟨j, hj, hnj⟩ := (h.and (neg a C hn)).exists
        exact (hnj hj).elim)
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, pos a C h⟩

open private twist_sub delta_le_of_agree_above changeLevel_apply_nat sqrt_le_bound_add_one from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup

private theorem comparison_sub {N C D : ℕ} (hN : 0 < N)
    {v w : CoreSpec.CompletePhase}
    (hv : ComparisonSucceeds ⟨N, hN⟩ v C)
    (hw : ComparisonSucceeds ⟨N, hN⟩ w D) :
    ComparisonSucceeds ⟨N, hN⟩ (v / w)
      (let K := C + D + 4 * (C * D) + 3
       K ^ 2 + C + D + C * D + 1) := by
  obtain ⟨hC, q, χ, s, hq, hs, hv⟩ := hv
  obtain ⟨hD, r, ψ, t, hr, ht, hw⟩ := hw
  let Q : ℕ := (q : ℕ) * (r : ℕ)
  have hQ : 0 < Q := Nat.mul_pos q.pos r.pos
  let : NeZero Q := ⟨hQ.ne'⟩
  let dq : (q : ℕ) ∣ Q := dvd_mul_right _ _
  let dr : (r : ℕ) ∣ Q := dvd_mul_left _ _
  let η : DirichletCharacter ℂ Q := χ.changeLevel dq / ψ.changeLevel dr
  let K : ℕ := C + D + 4 * (C * D) + 3
  let B : ℕ := K ^ 2 + C + D + C * D + 1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hQC : Q ≤ C * D := Nat.mul_le_mul hq hr
  refine ⟨hB, ⟨Q, hQ⟩, η, s - t, hQC.trans (by dsimp [B]; omega), ?_, ?_⟩
  · change |s - t| ≤ (B : ℝ) * (N : ℝ) ^ B
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hCB : C ≤ B := by dsimp [B]; omega
    have hDB : D ≤ B := by dsimp [B]; omega
    calc
      |s - t| ≤ |s| + |t| := abs_sub _ _
      _ ≤ (C : ℝ) * (N : ℝ) ^ B + (D : ℝ) * (N : ℝ) ^ B :=
        add_le_add
          (hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hCB) (Nat.cast_nonneg _)))
          (ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hDB) (Nat.cast_nonneg _)))
      _ = ((C + D : ℕ) : ℝ) * (N : ℝ) ^ B := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show C + D ≤ B by
        dsimp [B]; omega)) (by positivity)
  let x := CharacterPhaseSpec.characterStar χ * CharacterPhaseSpec.twist s
  let y := CharacterPhaseSpec.characterStar ψ * CharacterPhaseSpec.twist t
  let z := CharacterPhaseSpec.characterStar η * CharacterPhaseSpec.twist (s - t)
  change delta N (v / w) z ≤ (B : ℝ)
  have hd : delta N (x / y) z ≤ 4 * (Q : ℝ) := by
    apply delta_le_of_agree_above
    intro p hp _ hpQ
    have hnd : ¬ p ∣ Q := fun h => (not_le_of_gt hpQ) (Nat.le_of_dvd hQ h)
    have hq' : ¬ p ∣ (q : ℕ) := fun h => hnd (h.trans dq)
    have hr' : ¬ p ∣ (r : ℕ) := fun h => hnd (h.trans dr)
    have he : (x / y) =
        (CharacterPhaseSpec.characterStar χ / CharacterPhaseSpec.characterStar ψ) *
          CharacterPhaseSpec.twist (s - t) := by
      dsimp only [x, y, CharacterPhaseSpec.twist]
      rw [twist_sub]
      simp only [ShiftLimits.Phase.conj, div_eq_mul_inv, mul_inv]
      exact mul_mul_mul_comm ..
    rw [he]
    change (_ * _ : Circle) = _ * _
    congr 1
    apply Subtype.ext
    change (↑(CharacterPhaseSpec.characterStar χ p / CharacterPhaseSpec.characterStar ψ p) : ℂ) =
      (CharacterPhaseSpec.characterStar η p : ℂ)
    rw [Circle.coe_div,
      characterStar_apply_prime χ p hp, characterStar_apply_prime ψ p hp,
      characterStar_apply_prime η p hp, ite_eq_right hq', ite_eq_right hr', ite_eq_right hnd]
    dsimp only [η]
    rw [div_eq_mul_inv (χ.changeLevel dq) (ψ.changeLevel dr), MulChar.mul_apply, MulChar.inv_apply_eq_inv',
      changeLevel_apply_nat dq _ hp hnd, changeLevel_apply_nat dr _ hp hnd, div_eq_mul_inv]
  have hv' : delta N v x ≤ (C : ℝ) := hv
  have hw' : delta N w y ≤ (D : ℝ) := hw
  have hm := sqrt_delta_mul N v w.conj x y.conj
  rw [ShiftLimits.Phase.delta_conj] at hm
  have ht' := sqrt_delta_triangle N (v / w) (x / y) z
  have hcv := sqrt_le_bound_add_one (Nat.cast_nonneg (α := ℝ) C) hv'
  have hdw := sqrt_le_bound_add_one (Nat.cast_nonneg (α := ℝ) D) hw'
  have hcq : (Q : ℝ) ≤ (C : ℝ) * D := by exact_mod_cast hQC
  have hdz := sqrt_le_bound_add_one (show 0 ≤ 4 * ((C : ℝ) * D) by positivity)
    (hd.trans (mul_le_mul_of_nonneg_left hcq (by norm_num)))
  have hmul : √(delta N (v / w) (x / y)) ≤ √(delta N v x) + √(delta N w y) := by
    simpa only [div_eq_mul_inv, ShiftLimits.Phase.conj] using hm
  have hfinal : √(delta N (v / w) z) ≤ (K : ℝ) := by
    dsimp [K]
    push_cast
    linarith
  refine (Real.sqrt_le_iff.mp hfinal).2.trans ?_
  dsimp [B]
  push_cast
  have hprod : 0 ≤ (C : ℝ) * D := by positivity
  linarith [Nat.cast_nonneg (α := ℝ) C, Nat.cast_nonneg (α := ℝ) D]

theorem admissibleSubgroup : StabilizeSpec.admissibleSubgroupStatement := by
  intro I N f
  have hzero : (0 : CharacterExponent I) ∈ admissibleExponents N f := by
    refine ⟨1, le_rfl, Eventually.of_forall fun j => ?_⟩
    rw [characterMonomial_zero]
    refine ⟨le_rfl, 1, 1, 0, le_rfl, by simp, ?_⟩
    have he := (zeroCharacterComparison_spec N).2.1 j
    change primeDistance (N j) (fun n => (1 : CoreSpec.CompletePhase) n)
      (fun n => comparisonPhase zeroCharacterComparison j n) ≤ ((1 : ℕ) : ℝ)
    have hphase : comparisonPhase zeroCharacterComparison j = 1 := he.1
    simp [hphase, CharacterPhaseSpec.primeDistance]
  have hsub : ∀ a b : CharacterExponent I, a ∈ admissibleExponents N f →
      b ∈ admissibleExponents N f → a - b ∈ admissibleExponents N f := by
    rintro a b ⟨C, hC, ha⟩ ⟨D, hD, hb⟩
    let K := C + D + 4 * (C * D) + 3
    let B := K ^ 2 + C + D + C * D + 1
    refine ⟨B, by dsimp [B]; omega, ?_⟩
    filter_upwards [ha, hb] with j hj hk
    have he : characterMonomial (f j) a =
        characterMonomial (f j) (a - b) * characterMonomial (f j) b := by
      rw [← characterMonomial_add, sub_add_cancel]
    change ComparisonSucceeds (N j) (characterMonomial (f j) (a - b)) B
    rw [eq_div_iff_mul_eq'.mpr he.symm]
    exact comparison_sub (N j).pos hj hk
  exact ⟨AddSubgroup.ofSub (admissibleExponents N f) ⟨0, hzero⟩ (fun a ha b hb => by simpa [sub_eq_add_neg] using hsub a b ha hb), rfl⟩

open private angle_sq_le from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RotationTail

private theorem delta_div_one (N : ℕ) (x y : CoreSpec.CompletePhase) :
    delta N (x / y) 1 = delta N x y := by
  unfold delta
  apply Finset.sum_congr rfl
  intro p _
  change ‖(↑(x p / y p) : ℂ) - 1‖ ^ 2 / (p : ℝ) =
    ‖(x p : ℂ) - (y p : ℂ)‖ ^ 2 / (p : ℝ)
  rw [Circle.coe_div, div_sub_one (Circle.coe_ne_zero _), norm_div, Circle.norm_coe, div_one]

private def chord (w : CoreSpec.CompletePhase) (p : Nat.Primes) : ℝ :=
  ‖(w p.val : ℂ) - 1‖ ^ 2 / (p.val : ℝ)

private theorem chord_nonneg (w : CoreSpec.CompletePhase) (p : Nat.Primes) : 0 ≤ chord w p := by
  unfold chord
  positivity

private def primeEmbedding : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩

private theorem sum_chord_le_delta (N : ℕ) (w : CoreSpec.CompletePhase)
    (s : Finset Nat.Primes) (hs : ∀ p ∈ s, p.val ≤ N) :
    ∑ p ∈ s, chord w p ≤ delta N w 1 := by
  unfold delta
  rw [show (∑ p ∈ s, chord w p) = ∑ p ∈ s.map primeEmbedding,
      ‖(w p : ℂ) - (↑((1 : CoreSpec.CompletePhase) p) : ℂ)‖ ^ 2 / (p : ℝ) by
    rw [Finset.sum_map]
    simp only [ShiftLimits.Phase.one_eval, Circle.coe_one]
    rfl]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨q.2.one_lt.le, hs q hq⟩, q.2⟩
  · intro p _ _
    positivity

private theorem delta_le_tsum_chord (N : ℕ) (w : CoreSpec.CompletePhase)
    (hw : Summable (chord w)) : delta N w 1 ≤ ∑' p, chord w p := by
  classical
  let s := ((Finset.Icc 1 N).filter Nat.Prime).attach
  let e : (↥((Finset.Icc 1 N).filter Nat.Prime)) ↪ Nat.Primes :=
    ⟨fun p => ⟨p.val, (Finset.mem_filter.mp p.2).2⟩,
     fun a b h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩
  calc
    delta N w 1 = ∑ p ∈ s.map e, chord w p := by
      rw [Finset.sum_map]
      unfold delta
      rw [← Finset.sum_attach]
      simp only [ShiftLimits.Phase.one_eval, Circle.coe_one]
      rfl
    _ ≤ _ := hw.sum_le_tsum _ (fun p _ => chord_nonneg w p)

private theorem quotient_bounds (N : ℕ → ℕ+) (f : ℕ → CoreSpec.CompletePhase)
    (d : CharacterComparison) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (h : IsCharacterComparisonAlong N f d) :
    (Summable fun p : Nat.Primes => characterPrimeAngle d.limitPhase p ^ 2 / (p.val : ℝ)) ∧
      HasResidualBounds N (residualPhase d f) := by
  obtain ⟨⟨C, _, _, hC⟩, hc⟩ := h
  let w := comparisonQuotient d f
  have hδ : ∀ᶠ j in atTop, delta (N j) (w j) 1 ≤ (C : ℝ) := by
    filter_upwards [hC] with j hj
    change delta (N j) (f j / comparisonPhase d j) 1 ≤ (C : ℝ)
    rw [delta_div_one]
    exact hj.2
  have hsum : ∀ s : Finset Nat.Primes, ∑ p ∈ s, chord d.limitPhase p ≤ (C : ℝ) := by
    intro s
    have hcont (p : Nat.Primes) : Continuous fun z : Circle =>
        ‖(z : ℂ) - 1‖ ^ 2 / (p.val : ℝ) :=
      ((continuous_subtype_val.sub continuous_const).norm.pow 2).div_const _
    have hlim : Tendsto (fun j => ∑ p ∈ s, chord (w j) p) atTop
        (𝓝 (∑ p ∈ s, chord d.limitPhase p)) := by
      apply tendsto_finsetSum
      intro p _
      exact (hcont p).continuousAt.tendsto.comp (hc p)
    apply le_of_tendsto hlim
    filter_upwards [hδ, hN.eventually_ge_atTop (s.sup Subtype.val)] with j hj hcut
    exact (sum_chord_le_delta _ _ s (fun p hp => (Finset.le_sup hp).trans hcut)).trans hj
  have hs := summable_of_sum_le (chord_nonneg d.limitPhase) hsum
  have hds (n : ℕ) : delta n d.limitPhase 1 ≤ (C : ℝ) :=
    (delta_le_tsum_chord n _ hs).trans (Real.tsum_le_of_sum_le (chord_nonneg _) hsum)
  constructor
  · refine Summable.of_nonneg_of_le (fun p => by positivity)
      (fun p => ?_) (hs.mul_left (Real.pi ^ 2 / 4))
    rw [chord, ← mul_div_assoc, norm_sub_rev]
    exact div_le_div_of_nonneg_right (angle_sq_le d.limitPhase p.val) (Nat.cast_nonneg _)
  · refine ⟨fun p => ?_, ?_⟩
    · change Tendsto (fun j => w j p.val / d.limitPhase p.val) atTop (𝓝 (1 : Circle))
      simpa only [div_self'] using (hc p).div' (tendsto_const_nhds (x := d.limitPhase p.val))
    · have hbound : ∀ᶠ j in atTop, delta (N j) (residualPhase d f j) 1 ≤ (2 * (C + 1) : ℝ) ^ 2 := by
        filter_upwards [hδ] with j hj
        rw [show residualPhase d f j = w j / d.limitPhase from rfl, delta_div_one]
        have ht := sqrt_delta_triangle (N j) (w j) 1 d.limitPhase
        have hsym : delta (N j) 1 d.limitPhase = delta (N j) d.limitPhase 1 := by
          unfold delta
          apply Finset.sum_congr rfl
          intro p _
          rw [norm_sub_rev]
        rw [hsym] at ht
        have h₁ := sqrt_le_bound_add_one (Nat.cast_nonneg (α := ℝ) C) hj
        have h₂ := sqrt_le_bound_add_one (Nat.cast_nonneg (α := ℝ) C) (hds (N j))
        exact (Real.sqrt_le_iff.mp (show √(delta (N j) (w j) d.limitPhase) ≤
          2 * ((C : ℝ) + 1) by linarith)).2
      obtain ⟨k, hk⟩ := eventually_atTop.mp hbound
      refine ⟨(2 * (C + 1) : ℝ) ^ 2 + 4 * ∑ j ∈ Finset.range k, (N j : ℝ), fun j => ?_⟩
      change delta (N j) (residualPhase d f j) 1 ≤ _
      by_cases hj : k ≤ j
      · exact (hk j hj).trans (le_add_of_nonneg_right (by positivity))
      · have hsmall := delta_le_of_agree_above (N j) (N j) (residualPhase d f j) 1
          (fun p _ hp hlt => (not_lt_of_ge hp hlt).elim)
        have hsum' : (N j : ℝ) ≤ ∑ i ∈ Finset.range k, (N i : ℝ) :=
          Finset.single_le_sum (fun i _ => Nat.cast_nonneg (N i : ℕ))
            (Finset.mem_range.mpr (lt_of_not_ge hj))
        exact (hsmall.trans (mul_le_mul_of_nonneg_left hsum' (by norm_num))).trans
          (le_add_of_nonneg_left (by positivity))

private theorem residual_bounds_mul (N : ℕ → ℕ+) {g h : ℕ → CoreSpec.CompletePhase}
    (hg : HasResidualBounds N g) (hh : HasResidualBounds N h) :
    HasResidualBounds N (fun j => g j * h j) := by
  obtain ⟨hg, C, hC⟩ := hg
  obtain ⟨hh, D, hD⟩ := hh
  refine ⟨fun p => ?_, (max C 0 + max D 0 + 2) ^ 2, fun j => ?_⟩
  · simpa only [ShiftLimits.Phase.mul_eval, one_mul] using (hg p).mul (hh p)
  · change ∀ j, delta (N j) (g j) 1 ≤ C at hC
    change ∀ j, delta (N j) (h j) 1 ≤ D at hD
    change delta (N j) (g j * h j) 1 ≤ _
    have ht := sqrt_delta_mul (N j) (g j) (h j) 1 1
    rw [one_mul] at ht
    have h₁ := sqrt_le_bound_add_one (le_max_right C 0) ((hC j).trans (le_max_left C 0))
    have h₂ := sqrt_le_bound_add_one (le_max_right D 0) ((hD j).trans (le_max_left D 0))
    exact (Real.sqrt_le_iff.mp (show √(delta (N j) (g j * h j) 1) ≤
      max C 0 + max D 0 + 2 by linarith)).2

theorem comparisonResidualBounds : StabilizeSpec.comparisonResidualBoundsStatement := by
  classical
  intro J N f d hN hd
  let g (i : J) := residualPhase (d i) (fun j => f j i)
  have h i := quotient_bounds N (fun j => f j i) (d i) hN (hd i)
  refine ⟨fun i => (h i).1, fun u => ?_⟩
  have powers (i : J) : HasResidualBounds N (fun j => g i j ^ u i) := by
    have hi := (h i).2
    have hr : ShiftLimits.Phase.RowConditions (fun j => (N j : ℕ)) (g i) :=
      ⟨fun j => (N j).pos, hN, fun p hp => hi.1 ⟨p, hp⟩, hi.2⟩
    have hp := ShiftLimits.Phase.rowConditions_zpow _ _ (u i) hr
    exact ⟨fun p => hp.2.2.1 p.val p.2, hp.2.2.2⟩
  change HasResidualBounds N (fun j => ∏ i ∈ u.support, (g i j) ^ u i)
  generalize u.support = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨fun _ => tendsto_const_nhds, 0, fun j => by simp [CharacterPhaseSpec.primeDistance]⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact residual_bounds_mul N (powers i) ih


/-- The set of bounded-modulus characters is finite, with the modulus retained. -/
private abbrev BoundedCharacter (C : ℕ) :=
  Σ q : {q : ℕ+ // (q : ℕ) ≤ C}, DirichletCharacter ℂ (q.val : ℕ)

private instance (C : ℕ) : Finite (BoundedCharacter C) := by
  let e (q : {q : ℕ+ // (q : ℕ) ≤ C}) : Fin (C + 1) := ⟨q.val, Nat.lt_succ_of_le q.2⟩
  let : Finite {q : ℕ+ // (q : ℕ) ≤ C} :=
    Finite.of_injective e (fun a b h => Subtype.ext (Subtype.ext (congrArg Fin.val h)))
  infer_instance

private def reindexComparison (d : CharacterComparison) (φ : ℕ → ℕ) : CharacterComparison :=
  {d with frequency := d.frequency ∘ φ}

private theorem extract_comparison_family {I J : Type*} [Countable J]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase) (a : J → CharacterExponent I)
    (ha : ∀ i, a i ∈ admissibleExponents N f) :
    ∃ (φ : ℕ → ℕ) (d : J → CharacterComparison), StrictMono φ ∧
      IsCharacterComparisonFamily (N ∘ φ) (f ∘ φ) a d ∧
      BackgroundSpec.HasPolynomialFrequencyGrowth (N ∘ φ) (fun j i => (d i).frequency j) := by
  classical
  choose C hC hsuccess using ha
  let good (j : ℕ) (i : J) (x : BoundedCharacter (C i)) (t : ℝ) :=
    |t| ≤ (C i : ℝ) * ((N j : ℕ) : ℝ) ^ C i ∧
      primeDistance (N j) (fun n => characterMonomial (f j) (a i) n)
        (fun n => (CharacterPhaseSpec.characterStar x.2 * CharacterPhaseSpec.twist t) n) ≤ (C i : ℝ)
  have hex (j : ℕ) (i : J) : ∃ (x : BoundedCharacter (C i)) (t : ℝ),
      |t| ≤ (C i : ℝ) * ((N j : ℕ) : ℝ) ^ C i ∧
      (ComparisonSucceeds (N j) (characterMonomial (f j) (a i)) (C i) → good j i x t) := by
    by_cases h : ComparisonSucceeds (N j) (characterMonomial (f j) (a i)) (C i)
    · obtain ⟨_, q, χ, t, hq, ht, hd⟩ := h
      exact ⟨⟨⟨q, hq⟩, χ⟩, t, ht, fun _ => ⟨ht, hd⟩⟩
    · exact ⟨⟨⟨1, hC i⟩, 1⟩, 0, by simp, fun hh => (h hh).elim⟩
  choose x t ht hg using hex
  let (i : J) : TopologicalSpace (BoundedCharacter (C i)) := ⊥
  let (i : J) : DiscreteTopology (BoundedCharacter (C i)) := ⟨rfl⟩
  obtain ⟨y, φ, hφ, hy⟩ := SeqCompactSpace.tendsto_subseq x
  have hy' (i : J) : ∀ᶠ j in atTop, x (φ j) i = y i := by
    have hl := tendsto_pi_nhds.mp hy i
    rwa [nhds_discrete, tendsto_pure] at hl
  let base (i : J) : CharacterComparison := ⟨(y i).1.val, (y i).2, fun j => t (φ j) i, 1⟩
  let w (j : ℕ) (i : J) (p : Nat.Primes) : Circle :=
    comparisonQuotient (base i) (fun k => characterMonomial (f (φ k)) (a i)) j p.val
  obtain ⟨W, ψ, hψ, hW⟩ := SeqCompactSpace.tendsto_subseq w
  let phase (i : J) : CoreSpec.CompletePhase :=
    ShiftLimits.Phase.ofPrimeValues (fun p => if hp : p.Prime then W i ⟨p, hp⟩ else 1)
  have phase_at_prime (i : J) (p : Nat.Primes) : phase i p.val = W i p := by
    rw [show phase i p.val = ShiftLimits.Phase.ofPrimeValues
      (fun n => if hn : n.Prime then W i ⟨n, hn⟩ else 1) p.val from rfl,
      ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ p.2, dite_eq_left p.2]
    rfl
  let d (i : J) : CharacterComparison :=
    if a i = 0 then zeroCharacterComparison
    else {reindexComparison (base i) ψ with limitPhase := phase i}
  refine ⟨φ ∘ ψ, d, hφ.comp hψ, ?_, ?_⟩
  · intro i
    by_cases hi : a i = 0
    · have hz : d i = zeroCharacterComparison := ite_eq_left hi
      simp only [hz, hi, implies_true, and_true]
      exact (zeroCharacterComparison_spec (N ∘ φ ∘ ψ)).1
    · have hz : d i = {reindexComparison (base i) ψ with limitPhase := phase i} := ite_eq_right hi
      refine ⟨⟨⟨C i, hC i, ?_, ?_⟩, ?_⟩, fun e => (hi e).elim⟩
      · exact hz ▸ (y i).1.2
      · have he := ((hy' i).and (hφ.tendsto_atTop.eventually (hsuccess i)))
        filter_upwards [hψ.tendsto_atTop.eventually he] with j hj
        obtain ⟨hh, hj⟩ := hj
        have hb := hg (φ (ψ j)) i hj
        change good (φ (ψ j)) i (x (φ (ψ j)) i) (t (φ (ψ j)) i) at hb
        rw [hh] at hb
        exact hz.symm ▸ hb
      · intro p
        rw [hz]
        change Tendsto (fun j => w (ψ j) i p) atTop (𝓝 (phase i p.val))
        rw [phase_at_prime]
        exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW i) p
  · intro i
    by_cases hi : a i = 0
    · refine ⟨1, le_rfl, fun j => ?_⟩
      simp [d, hi, CharacterDataSpec.zeroCharacterComparison]
    · refine ⟨C i, by exact_mod_cast hC i, fun j => ?_⟩
      simpa [d, hi, reindexComparison, base, Real.rpow_natCast] using ht (φ (ψ j)) i

private theorem prefixAverage_divisor (N : ℕ) (v : ℕ → ℂ) :
    CoreSpec.prefixAverage N v =
      (∑ d ∈ Finset.Icc 1 N, CoreSpec.dirichletConvolution CoreSpec.moebius v d *
        (↑(N / d) : ℂ)) / (N : ℂ) := by
  classical
  let S := Finset.Icc 1 N
  let k := CoreSpec.dirichletConvolution CoreSpec.moebius v
  have hinv : ∀ n > 0, ∑ d ∈ n.divisors, k d = v n := by
    apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr
    intro n _
    exact (Nat.sum_divisorsAntidiagonal (fun d e => CoreSpec.moebius d * v e))
  have hdiv {n : ℕ} (hn : n ∈ S) : n.divisors = S.filter (· ∣ n) := by
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    ext d
    change d ∈ n.divisors ↔ d ∈ (Finset.Icc 1 N).filter (· ∣ n)
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨h, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hn₁, (Nat.le_of_dvd hn₁ h).trans hn₂⟩, h⟩,
      fun h => ⟨h.2, Nat.ne_of_gt hn₁⟩⟩
  unfold CoreSpec.prefixAverage
  congr 1
  change ∑ n ∈ S, v n = ∑ d ∈ S, k d * (↑(N / d) : ℂ)
  calc
    ∑ n ∈ S, v n = ∑ n ∈ S, ∑ d ∈ S, if d ∣ n then k d else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Finset.sum_filter, ← hdiv hn, hinv n (Finset.mem_Icc.mp hn).1]
    _ = ∑ d ∈ S, ∑ n ∈ S, if d ∣ n then k d else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hS : S = Finset.Ioc 0 N := by ext x; simp [S]; omega
      rw [hS, Nat.Ioc_filter_dvd_card_eq_div]


open Set ProbabilityTheory
local notation "prefixLaw" => ShiftLimits.ProcessSpec.uniformPrefix
open private map_map prefix_map_apply tightPair from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
open private integral_uniformPrefix from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private theorem jointSampleLaw_observations {I J E : Type*} [MeasurableSpace E]
    (N : ℕ+) (f : I → CoreSpec.CompletePhase) (a : J → CharacterExponent I)
    (d : J → CharacterComparison) (j : ℕ) (obs : ℕ → E) :
    (jointSampleLaw N f a d j obs).map (fun x => x.2.2) = (prefixLaw N).map obs := by
  unfold jointSampleLaw StabilizeSpec.jointSampleLaw
  rw [map_map _ (measurable_of_countable _) measurable_snd.snd]
  rfl

private theorem jointSampleLaw_background {I J E : Type*} [MeasurableSpace E]
    (N : ℕ+) (f : I → CoreSpec.CompletePhase) (a : J → CharacterExponent I)
    (d : J → CharacterComparison) (j : ℕ) (obs : ℕ → E) :
    (jointSampleLaw N f a d j obs).map Prod.fst =
      BackgroundSpec.backgroundEmpiricalLaw N (fun i => (d i).frequency j) := by
  unfold jointSampleLaw StabilizeSpec.jointSampleLaw
  rw [map_map _ (measurable_of_countable _) measurable_fst]
  rfl

private theorem tightBackground {J : Type*} [Countable J]
    (N : ℕ → ℕ+) (t : ℕ → J → ℝ) :
    ExtractSpec.TightLaws (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (t j)) := by
  let K : Set (BackgroundSpec.Point J) :=
    univ ×ˢ (Icc 0 1 ×ˢ univ)
  have hK : IsCompact K := isCompact_univ.prod (isCompact_Icc.prod isCompact_univ)
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  rintro ε hε
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨j, rfl⟩
  unfold BackgroundSpec.backgroundEmpiricalLaw ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
  rw [prefix_map_apply _ _ hK.isClosed.measurableSet.compl]
  apply (le_of_eq ?_).trans hε.le
  let sample (n : ℕ) : BackgroundSpec.Point J :=
    ((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / ((N j : ℕ) : ℝ),
      ShiftLimits.ProcessSpec.shiftedRow (fun n i => BackgroundSpec.frequencyPhase (t j i) n) n)
  change uniformOn (Set.Icc 1 (N j : ℕ)) (sample ⁻¹' Kᶜ) = 0
  have hpre : (sample ⁻¹' Kᶜ) ∩ Set.Icc 1 (N j : ℕ) = (∅ : Set ℕ) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨hm, hn⟩ := hn
    apply hm
    have hNj : 0 < ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).pos
    exact ⟨mem_univ _, ⟨⟨by positivity, (div_le_one hNj).2
      (by exact_mod_cast hn.2)⟩, mem_univ _⟩⟩
  simp only [uniformOn, ProbabilityTheory.cond_apply MeasurableSet.of_discrete, Set.inter_comm (Set.Icc 1 (N j : ℕ)), hpre,
    measure_empty, mul_zero]

private theorem extract_joint_sample {I J E : Type*} [Countable I] [Countable J]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase) (a : J → CharacterExponent I)
    (d : J → CharacterComparison) (obs : ℕ → ℕ → E) (ρ : ProbabilityMeasure E)
    (hobs : Tendsto (fun j => (prefixLaw (N j)).map (obs j)) atTop (𝓝 ρ)) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (StabilizeSpec.JointPoint I J E)), StrictMono φ ∧
      Tendsto (fun j => jointSampleLaw (N (φ j)) (f (φ j)) a d (φ j) (obs (φ j))) atTop (𝓝 μ) ∧
      μ.map (fun x => x.2.2) = ρ := by
  let L j := jointSampleLaw (N j) (f j) a d j (obs j)
  have hfst : ExtractSpec.TightLaws (fun j => (L j).map Prod.fst) := by
    simpa only [L, jointSampleLaw_background] using tightBackground N (fun j i => (d i).frequency j)
  have hsnd j : ((L j).map Prod.snd).map Prod.snd = (prefixLaw (N j)).map (obs j) := by
    rw [map_map _ measurable_snd measurable_snd]
    exact jointSampleLaw_observations _ _ _ _ _ _
  have ht₂ : ExtractSpec.TightLaws (fun j => ((L j).map Prod.snd).map Prod.snd) := by
    simpa only [hsnd] using Extract.weakLimitTight _ _ hobs
  let : PolishSpace Circle := (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  let : ∀ p : Nat.Primes, PolishSpace (OrdinaryV89.PrimeIntegers p) := fun p => by infer_instance
  let : PolishSpace ResidueSpecs.profiniteIntValue :=
    inferInstanceAs (PolishSpace (∀ p : Nat.Primes, OrdinaryV89.PrimeIntegers p))
  obtain ⟨φ, μ, hφ, hμ⟩ := Extract.probabilitySubsequence L
    (tightPair L hfst (tightPair _ IsTightMeasureSet.of_compactSpace ht₂))
  refine ⟨φ, μ, hφ, hμ, ?_⟩
  exact Extract.preserveMarginal L μ ρ (fun x => x.2.2) φ continuous_snd.snd hφ
    (by simpa only [L, jointSampleLaw_observations] using hobs) hμ

private theorem monomial_continuous {J : Type*} (u : CharacterExponent J) :
    Continuous (fun z : J → Circle => characterMonomial z u) := by
  classical
  change Continuous (fun z : J → Circle => ∏ i ∈ u.support, z i ^ u i)
  exact continuous_finsetProd _ (fun i _ => (continuous_apply i).zpow _)

private theorem residual_site_moment {I J E : Type*} [Countable J] [MeasurableSpace E]
    (N : ℕ+) (f : I → CoreSpec.CompletePhase) (a : J → CharacterExponent I)
    (d : J → CharacterComparison) (j : ℕ) (obs : ℕ → E) (u : CharacterExponent J) :
    (∫ z, (↑(characterMonomial z u : Circle) : ℂ)
      ∂((jointSampleLaw N f a d j obs).map (fun x => x.2.1.2 0) : Measure (J → Circle))) =
      CoreSpec.prefixAverage N (fun n => (↑(characterMonomial
        (fun i => residualPhase (d i) (fun _ => characterMonomial f (a i)) j n) u : Circle) : ℂ)) := by
  let test : (J → Circle) → ℂ := fun z => (characterMonomial z u : Circle)
  have hmap : Measurable (fun x : StabilizeSpec.JointPoint I J E => x.2.1.2 0) :=
    (measurable_pi_apply 0).comp measurable_snd.fst.snd
  let g (n : ℕ) (i : J) : Circle := CoreSpec.signedExtension 1
    (fun k => residualPhase (d i) (fun _ => characterMonomial f (a i)) j k) (n : ℤ)
  have he : (jointSampleLaw N f a d j obs).map (fun x => x.2.1.2 0) =
      (prefixLaw N).map g := by
    unfold jointSampleLaw StabilizeSpec.jointSampleLaw
    rw [map_map _ (measurable_of_countable _) hmap]
    rfl
  have htest : Continuous test := continuous_subtype_val.comp (monomial_continuous u)
  change (∫ z, test z ∂(_ : Measure (J → Circle))) = _
  rw [he, ProbabilityMeasure.toMeasure_map]
  erw [integral_map (measurable_of_countable g).aemeasurable htest.aestronglyMeasurable,
    integral_uniformPrefix]
  simp only [CoreSpec.prefixAverage, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, div_eq_mul_inv]
  rw [mul_comm (((N : ℕ) : ℂ)⁻¹)]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
  simp [test, g, CoreSpec.signedExtension, hn']


private theorem reindex_family {I J : Type*} {N : ℕ → ℕ+}
    {f : ℕ → I → CoreSpec.CompletePhase} {a : J → CharacterExponent I}
    {d : J → CharacterComparison} (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (h : IsCharacterComparisonFamily N f a d) :
    IsCharacterComparisonFamily (N ∘ φ) (f ∘ φ) a (fun i => reindexComparison (d i) φ) := by
  intro i
  obtain ⟨⟨⟨C, hC, hq, hbound⟩, hlim⟩, hz⟩ := h i
  exact ⟨⟨⟨C, hC, hq, hφ.tendsto_atTop.eventually hbound⟩,
    fun p => (hlim p).comp hφ.tendsto_atTop⟩, fun he => by
    change reindexComparison (d i) φ = zeroCharacterComparison
    rw [hz he]
    rfl⟩

private theorem monomial_single {J : Type*} (z : J → Circle) (i : J) :
    characterMonomial z (Finsupp.single i 1) = z i := by
  simp [CharacterDataSpec.characterMonomial, Finsupp.prod_single_index]

set_option maxHeartbeats 800000 in
theorem extractCharacterComparisons : StabilizeSpec.extractCharacterComparisonsStatement := by
  classical
  intro I J E _ _ _ _ _ _ N f a obs ρ hN _ ha hobs
  obtain ⟨α, e, hα, he, hpoly⟩ := extract_comparison_family N f a ha
  let centre (j : ℕ) (i : J) := characterCentreRotation (e i).limitPhase (N (α j))
  obtain ⟨c, β, hβ, hc⟩ := SeqCompactSpace.tendsto_subseq centre
  let η := α ∘ β
  have hη : StrictMono η := hα.comp hβ
  let d₀ (i : J) := reindexComparison (e i) β
  have hd₀ : IsCharacterComparisonFamily (N ∘ η) (f ∘ η) a d₀ :=
    reindex_family β hβ he
  obtain ⟨γ, μ, hγ, hμ₀, hρ⟩ :=
    extract_joint_sample (N ∘ η) (f ∘ η) a d₀ (obs ∘ η) ρ (hobs.comp hη.tendsto_atTop)
  let φ := η ∘ γ
  let d (i : J) := reindexComparison (d₀ i) γ
  have hφ : StrictMono φ := hη.comp hγ
  have hd : IsCharacterComparisonFamily (N ∘ φ) (f ∘ φ) a d :=
    reindex_family γ hγ hd₀
  let L j := jointSampleLaw (N (φ j)) (f (φ j)) a d j (obs (φ j))
  have hμ : Tendsto L atTop (𝓝 μ) := hμ₀
  let site (x : StabilizeSpec.JointPoint I J E) := x.2.1.2 0
  let ν := μ.map site
  have hsite : Continuous site := (continuous_apply 0).comp continuous_snd.fst.snd
  have hν := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hsite
  let m (i : J) : ℂ := ∫ z, (z i : ℂ) ∂(ν : Measure (J → Circle))
  have moments (u : CharacterExponent J) :
      Tendsto (fun j => CoreSpec.prefixAverage (N (φ j)) (fun n =>
        (↑(characterMonomial (fun i =>
          residualPhase (d i) (fun k => characterMonomial (f (φ k)) (a i)) j n) u : Circle) : ℂ)))
        atTop (𝓝 (∫ z, (↑(characterMonomial z u : Circle) : ℂ) ∂(ν : Measure (J → Circle)))) := by
    let test : BoundedContinuousFunction (J → Circle) ℂ := BoundedContinuousFunction.mkOfCompact
      ⟨fun z => (characterMonomial z u : Circle), continuous_subtype_val.comp (monomial_continuous u)⟩
    have hh := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hν test
    change Tendsto (fun j => ∫ z, (↑(characterMonomial z u : Circle) : ℂ)
      ∂((L j).map site : Measure (J → Circle))) atTop
      (𝓝 (∫ z, (↑(characterMonomial z u : Circle) : ℂ) ∂(ν : Measure (J → Circle)))) at hh
    simp only [L, site, residual_site_moment] at hh
    exact hh
  refine ⟨φ, d, c, m, μ, hφ, hd, ?_, hμ, hρ, ?_, ν, rfl, ?_⟩
  · intro i
    have hcentre : HasCharacterCentreLimit (N ∘ φ) (d i) (c i) :=
      (tendsto_pi_nhds.mp hc i).comp hγ.tendsto_atTop
    have hmean : HasResidualMeanLimit (N ∘ φ) (d i)
        (fun j => characterMonomial (f (φ j)) (a i)) (m i) := by
      simpa only [CharacterDataSpec.HasResidualMeanLimit, CharacterDataSpec.residualMean,
        Function.comp_apply, monomial_single, m] using moments (Finsupp.single i 1)
    refine ⟨hcentre, hmean, fun hz => ?_⟩
    have heq : d i = zeroCharacterComparison := (hd i).2 hz
    have hzero := zeroCharacterComparison_spec (N ∘ φ)
    have hcentre' : HasCharacterCentreLimit (N ∘ φ) zeroCharacterComparison (c i) := heq ▸ hcentre
    have hmean' : HasResidualMeanLimit (N ∘ φ) zeroCharacterComparison (fun _ => 1) (m i) := by
      have hf : (fun j => characterMonomial (f (φ j)) (a i)) = (fun _ => 1) := by
        funext j
        rw [hz]
        exact characterMonomial_zero _
      rw [heq, hf] at hmean
      exact hmean
    exact ⟨tendsto_nhds_unique hcentre' hzero.2.2.1,
      tendsto_nhds_unique hmean' hzero.2.2.2.1⟩
  · refine ⟨?_, hN.comp hφ.tendsto_atTop, ?_⟩
    · intro i
      obtain ⟨C, hC, h⟩ := hpoly i
      exact ⟨C, hC, fun j => h (β (γ j))⟩
    · have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_fst
      simpa only [L, jointSampleLaw_background, Function.comp_apply] using hh
  · intro u
    simpa only [prefixAverage_divisor] using moments u


theorem finiteResidualLawUnique : StabilizeSpec.finiteResidualLawUniqueStatement := by
  classical
  intro J _ μ ν h
  apply (ShiftLimits.finiteLaw_eq_iff_moments μ ν).2
  intro a
  let u : CharacterExponent J := Finsupp.equivFunOnFinite.symm a
  have he (z : J → Circle) :
      (↑(characterMonomial z u : Circle) : ℂ) = ShiftLimits.finiteCircleMonomial a z := by
    rw [ShiftLimits.finiteCircleMonomial_apply]
    change Circle.coeHom (u.prod (fun i k => z i ^ k)) = ∏ i, (z i : ℂ) ^ a i
    rw [Finsupp.prod_fintype _ _ (fun i => zpow_zero (z i)), map_prod]
    exact Finset.prod_congr rfl (fun i _ => Circle.coe_zpow (z i) (a i))
  change (∫ z, ShiftLimits.finiteCircleMonomial a z ∂(μ : Measure (J → Circle))) =
    ∫ z, ShiftLimits.finiteCircleMonomial a z ∂(ν : Measure (J → Circle))
  simpa only [he] using h u

end
end ArithmeticShiftLaws
