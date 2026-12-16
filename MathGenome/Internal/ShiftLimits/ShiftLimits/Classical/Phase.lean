import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Phase
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeIntervals
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Monic

open scoped BigOperators

namespace OrdinaryV89.ClassicalPhase

open ClassicalPhaseSpec
open LocalUniformity (CubeVertex ShortInterval additivePhase conjugate finiteAverage)
open LocalUniformity.CubeSpec
open Polynomial

noncomputable section

abbrev twistWord {m : ℕ} (P : Polynomial ℝ) (f : Fin m → ℂ) : Fin m → ℂ :=
  twistWordValue P f

abbrev wordFromOne {m : ℕ} (f : Fin m → ℂ) : IntegerSequence := wordFromOneValue f

abbrev wordFromZero {m : ℕ} (f : Fin m → ℂ) : IntegerSequence := wordFromZeroValue f

private theorem difference_degree (P : Polynomial ℝ) (d : ℝ) (n : ℕ)
    (hP : P.degree < ↑(n + 1)) : (P - P.comp (X + Polynomial.C d)).degree < ↑n := by
  by_cases hp : P = 0
  · simp [hp]
  have hq : (X + Polynomial.C d : Polynomial ℝ).natDegree = 1 := natDegree_X_add_C d
  have hd : (P.comp (X + Polynomial.C d)).degree = P.degree := by
    rw [degree_comp (by simp [degree_X_add_C]), degree_X_add_C, mul_one]
  have hc : (P.comp (X + Polynomial.C d)).leadingCoeff = P.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [hq]; exact one_ne_zero),
      (monic_X_add_C d).leadingCoeff, one_pow, mul_one]
  have hle : P.natDegree ≤ n :=
    Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hp).mpr hP)
  exact (degree_sub_lt_left hd.symm hp hc.symm).trans_le (degree_le_of_natDegree_le hle)

private theorem sum_powerset_eval_eq_zero {ι : Type*} (S : Finset ι) (h : ι → ℝ)
    (x : ℝ) (P : Polynomial ℝ) (hp : P.degree < ↑S.card) :
    (∑ t ∈ S.powerset, (-1 : ℝ) ^ t.card * P.eval (x + ∑ j ∈ t, h j)) = 0 := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have hzero : P = 0 := by
      ext k
      exact (degree_lt_iff_coeff_zero P 0).mp (by simpa using hp) k (Nat.zero_le k)
    simp [hzero]
  | insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    let Q := P - P.comp (X + Polynomial.C (h a))
    have hq : Q.degree < ↑S.card :=
      difference_degree P (h a) S.card (by simpa [Finset.card_insert_of_notMem ha] using hp)
    rw [← ih Q hq]
    apply Finset.sum_congr rfl
    intro t ht
    have hat : a ∉ t := fun hmem => ha (Finset.mem_powerset.mp ht hmem)
    rw [Finset.card_insert_of_notMem hat, Finset.sum_insert hat, pow_succ]
    simp only [Q, eval_sub, eval_comp, eval_add, eval_X, eval_C]
    rw [show x + (h a + ∑ j ∈ t, h j) = (x + ∑ j ∈ t, h j) + h a by ac_rfl]
    ring

theorem alternatingSum : alternatingSumStatement := by
  intro s P hp i h
  simpa only [position, Int.cast_add, Int.cast_sum, Finset.powerset_univ] using
    (sum_powerset_eval_eq_zero (Finset.univ : Finset (Fin s)) (fun j => (h j : ℝ)) (i : ℝ)
      P (by simpa using hp))

private theorem conjugate_phase (x : ℝ) :
    conjugate (additivePhase x) = additivePhase (-x) := by
  unfold conjugate additivePhase
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem prod_phase {ι : Type*} (S : Finset ι) (u : ι → ℝ) :
    (∏ j ∈ S, additivePhase (u j)) = additivePhase (∑ j ∈ S, u j) := by
  simp only [additivePhase, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

private theorem conjugateAt_phase {s : ℕ} (ω : CubeVertex s) (x : ℝ) :
    conjugateAt ω (additivePhase x) = additivePhase ((-1 : ℝ) ^ ω.card * x) := by
  rcases Nat.even_or_odd ω.card with he | ho
  · simp [conjugateAt, he, he.neg_one_pow]
  · simp [conjugateAt, (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow, conjugate_phase]

private theorem conjugateAt_mul {s : ℕ} (ω : CubeVertex s) (z w : ℂ) :
    conjugateAt ω (z * w) = conjugateAt ω z * conjugateAt ω w := by
  by_cases h : Even ω.card <;> simp [conjugateAt, h, conjugate]

theorem cornerPhase : cornerPhaseStatement := by
  intro s P hp f i h
  simp only [cornerProduct, conjugateAt_mul, Finset.prod_mul_distrib, conjugateAt_phase,
    prod_phase, alternatingSum P hp i h]
  simp [additivePhase]

theorem wordExtensionTranslate : wordExtensionTranslateStatement := by
  intro m f i
  by_cases hi : 0 ≤ i
  · have hp : 0 < 1 + i := by omega
    have hj : (1 + i).toNat - 1 = i.toNat := by omega
    simp [wordFromZeroValue, AffinePredictionSpec.zeroExtendWord, wordFromOneValue,
      LocalUniformity.zeroExtend, hi, hp, hj]
  · have hp : ¬0 < 1 + i := by omega
    simp [wordFromZeroValue, AffinePredictionSpec.zeroExtendWord, wordFromOneValue,
      LocalUniformity.zeroExtend, hi, hp]

theorem wordExtension : wordExtensionStatement := by
  intro m f j
  have hp : 0 < 1 + (j.val : ℤ) := by omega
  have hn : (1 + (j.val : ℤ)).toNat - 1 = j.val := by omega
  rw [wordExtensionTranslate, add_comm (j.val : ℤ) 1]
  simp [wordFromOneValue, LocalUniformity.zeroExtend, hp, hn, j.isLt]

private theorem twist_extension {m : ℕ} (P : Polynomial ℝ) (f : Fin m → ℂ) (i : ℤ) :
    wordFromZero (twistWord P f) i = wordFromZero f i * additivePhase (P.eval (i : ℝ)) := by
  simp only [wordFromZero, wordFromZeroValue, AffinePredictionSpec.zeroExtendWord]
  split
  next hi =>
    split
    next hj =>
      have hcast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
      have hr : ((i.toNat : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hcast
      simp [twistWord, twistWordValue, hr]
    next => simp
  next => simp

theorem wordCornerPhase : wordCornerPhaseStatement := by
  intro m s P hp f i h
  change cornerProduct (fun _ => wordFromZero (twistWord P f)) i h = _
  simp only [cornerProduct, twist_extension]
  exact cornerPhase P hp (wordFromZero f) i h

theorem wordNormPhase : wordNormPhaseStatement := by
  intro m s P hp f
  rw [blockGowers_formula, blockGowers_formula]
  simp only [wordCornerPhase P hp f]

theorem square : squareStatement := by
  intro f i h
  have hu : (Finset.univ : Finset (CubeVertex 2)) =
      {∅, {0}, {1}, {0, 1}} := by decide
  have he : (∅ : CubeVertex 2) ∉ ({({0} : CubeVertex 2), {1}, {0, 1}} :
      Finset (CubeVertex 2)) := by decide
  have h0 : ({0} : CubeVertex 2) ∉ ({({1} : CubeVertex 2), {0, 1}} :
      Finset (CubeVertex 2)) := by decide
  have h1 : ({1} : CubeVertex 2) ∉ ({({0, 1} : CubeVertex 2)} :
      Finset (CubeVertex 2)) := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [cornerProduct, hu, Finset.prod_insert he, Finset.prod_insert h0, Finset.prod_insert h1,
    Finset.prod_singleton]
  simp [conjugateAt, position, Finset.card_pair h01, Finset.sum_pair h01, mul_assoc, add_assoc]

theorem linearSquare : linearSquareStatement := by
  intro a b f i h
  let P : Polynomial ℝ := Polynomial.C a * X + Polynomial.C b
  have hd : P.natDegree ≤ 1 := by
    dsimp [P]
    calc
      _ ≤ max (Polynomial.C a * X : Polynomial ℝ).natDegree (Polynomial.C b).natDegree := natDegree_add_le ..
      _ ≤ 1 := by
        simp only [natDegree_C, max_le_iff, zero_le, and_true]
        exact (natDegree_mul_le).trans (by simp)
  have hp : P.degree < (2 : ℕ) :=
    (degree_le_of_natDegree_le hd).trans_lt (by decide)
  simpa only [P, eval_add, eval_mul, eval_C, eval_X, square f i h] using cornerPhase P hp f i h

theorem wordCubeMembership : wordCubeMembershipStatement := by
  intro s m i h
  exact mem_cubes

theorem wordCubesNonempty : wordCubesNonemptyStatement := by
  intro s m hm
  refine ⟨(0, fun _ => 0), (wordCubeMembership _ _).mpr (fun ω => ?_)⟩
  simpa [position] using hm

theorem wordNorm : wordNormStatement := by
  intro s m f
  exact blockGowers_formula s m (wordFromZero f)

theorem wordNormPower : wordNormPowerStatement := by
  intro s m hs _hm f
  have h := (AffineCubeCs.intervalCube_power (blockInterval m) (wordFromZero f) (by omega : 0 < s)).2.2
  simpa only [blockGowers, cubes, intervalCubeMean, finiteAverage, Finset.expect_eq_sum_div_card]
    using h.symm

theorem translatedWordNorm : translatedWordNormStatement := by
  intro s m a f
  let I : ShortInterval := ⟨(a : ℝ) - 1, m⟩
  have hfloor : ⌊I.v⌋ = a - 1 := by
    change ⌊(a : ℝ) - 1⌋ = a - 1
    rw [← Int.cast_one, Int.floor_sub_intCast, Int.floor_intCast]
  have hsize : I.integers.card = m := by
    have hc := CubeIntervals.integerCount I.v m (Nat.cast_nonneg m)
    rw [Int.floor_add_natCast, add_sub_cancel_left] at hc
    exact_mod_cast hc
  refine ⟨by simpa only [hsize] using CubeIntervals.cubeCount s I, ?_⟩
  rw [CubeIntervals.translateGowers, hsize, hfloor, sub_add_cancel]
  simp only [add_sub_cancel_left]

theorem oneBasedCubeMembership : oneBasedCubeMembershipStatement := by
  intro s m i h
  rw [LocalUniformity.Cube.mem_intervalCubes]
  refine forall_congr' fun ω => ?_
  simp only [ShortInterval.integers, zero_add, Int.floor_zero, Int.floor_natCast, Finset.mem_Ioc]
  omega

private theorem oneBasedSize (m : ℕ) : (ShortInterval.mk 0 m).integers.card = m := by
  have h := CubeIntervals.integerCount 0 m (Nat.cast_nonneg m)
  simpa using h

theorem oneBasedCubeCount : oneBasedCubeCountStatement := by
  intro s m
  simpa only [oneBasedSize] using CubeIntervals.cubeCount s (ShortInterval.mk 0 m)

theorem oneBasedNorm : oneBasedNormStatement := by
  intro s m f
  have hw : wordFromZeroValue f = (fun i => wordFromOneValue f (1 + i)) :=
    funext (wordExtensionTranslate f)
  calc
    _ = blockGowers s m (fun i => wordFromOneValue f (1 + i)) := by
      simpa only [oneBasedSize, Int.floor_zero, zero_add] using
        CubeIntervals.translateGowers s (ShortInterval.mk 0 m) (wordFromOne f)
    _ = _ := congrArg (blockGowers s m) hw.symm

private theorem wordFromOne_bound {m : ℕ} (f : Fin m → ℂ)
    (hf : ∀ j, ‖f j‖ ≤ 1) (i : ℤ) : ‖wordFromOne f i‖ ≤ 1 := by
  simp only [wordFromOne, wordFromOneValue, LocalUniformity.zeroExtend]
  split
  · split
    · exact hf _
    · simp
  · simp

theorem wordNormBounds : wordNormBoundsStatement := by
  intro s m hs _hm f hf
  rw [← oneBasedNorm f]
  exact AffineCubeCs.intervalGowers_bounds ⟨0, m⟩ (wordFromOne f) (by omega)
    (fun i _ => wordFromOne_bound f hf i)

theorem localNorm : localNormStatement := by
  intro s m n hn b
  unfold A
  rw [blockGowers_formula, blockGowers_formula]
  congr 3
  apply Finset.sum_congr rfl
  intro c hc
  unfold cornerProduct
  apply Finset.prod_congr rfl
  intro ω _
  obtain ⟨hl, hr⟩ := (wordCubeMembership c.1 c.2).mp hc ω
  let i := position c.1 c.2 ω
  change 0 ≤ i at hl
  change i < (m : ℤ) at hr
  let j : Fin m := ⟨i.toNat, by omega⟩
  have hj : (j.val : ℤ) = i := Int.toNat_of_nonneg hl
  change conjugateAt ω (zeroExtend b ((n : ℤ) + i)) =
    conjugateAt ω (wordFromZero (fun j : Fin m => b (n + j.val)) i)
  rw [← hj]
  simp only [wordFromZero, (wordExtension (fun j : Fin m => b (n + j.val)) j).1]
  simp [LocalUniformity.zeroExtend, show (0 : ℤ) < (n : ℤ) + (j.val : ℤ) by omega]
  rw [← Int.natCast_add, Int.toNat_natCast]

theorem localNormBounds : localNormBoundsStatement := by
  intro s m n hs hm hn b hb
  rw [localNorm hn b]
  exact wordNormBounds hs hm _ (fun j => hb _ (by omega))

end

end OrdinaryV89.ClassicalPhase
