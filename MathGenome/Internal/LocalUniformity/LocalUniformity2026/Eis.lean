import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZConventions
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Eis
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LocalUniformity.Eisenstein.Eis

noncomputable section

def idealNorm : EisSpec.idealNormType := Eisenstein.idealNorm
def idealValuation : EisSpec.idealValuationType := Eisenstein.idealValuation
def idealMobius : EisSpec.idealMobiusType := Eisenstein.idealMobius
def idealDivisorCount : EisSpec.idealDivisorCountType := Eisenstein.idealDivisorCount
def idealRadical : EisSpec.idealRadicalType := Eisenstein.idealRadical
def idealSquarefreePart : EisSpec.idealSquarefreePartType := Eisenstein.idealSquarefreePart
def normalizedGenerator : EisSpec.normalizedGeneratorType := Eisenstein.normalizedGenerator

private def plane (s t : ℝ) : ℂ := (s : ℂ) - (t : ℂ) * omega
private def quad (s t : ℝ) : ℝ := s ^ 2 + s * t + t ^ 2

private lemma plane_sub (s t a b : ℝ) :
    plane s t - plane a b = plane (s - a) (t - b) := by
  simp only [plane, Complex.ofReal_sub]
  ring

private lemma plane_sq (s t : ℝ) : ‖plane s t‖ ^ 2 = quad s t := by
  have ho := omega_coordinates
  change omega.re = _ ∧ omega.im = _ at ho
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [plane, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, ho.1, ho.2, quad]
  linear_combination (t ^ 2 / 4) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private lemma plane_int (m n : ℤ) :
    embedding (⟨m, -n⟩ : Integer) = plane (m : ℝ) (n : ℝ) := by
  rw [show embedding (⟨m, -n⟩ : Integer) =
    ((⟨m, -n⟩ : Integer).re : ℂ) + ((⟨m, -n⟩ : Integer).im : ℂ) * omega from
      embedding_apply (⟨m, -n⟩ : Integer)]
  simp [plane, neg_mul, sub_eq_add_neg]

private lemma plane_surjective (z : ℂ) : ∃ s t : ℝ, plane s t = z := by
  have hi : omega.im ≠ 0 := by
    have h : omega.im = Real.sqrt 3 / 2 := omega_coordinates.2
    rw [h]
    positivity
  let t := -z.im / omega.im
  refine ⟨z.re + t * omega.re, t, Complex.ext ?_ ?_⟩
  · simp [plane, Complex.sub_re, Complex.mul_re]
  · simp only [plane, Complex.sub_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, add_zero, zero_sub, t]
    field_simp

/-- The barycentric average of the three squared distances is at most `1/3`. -/
private lemma triangle_approx {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    quad s t ≤ 1 / 3 ∨ quad (s - 1) t ≤ 1 / 3 ∨ quad s (t - 1) ≤ 1 / 3 := by
  let u := 1 - s - t
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hmean : u * quad s t + s * quad (s - 1) t + t * quad s (t - 1) =
      s * t + s * u + t * u := by
    dsimp [quad, u]
    ring
  have hvar : s * t + s * u + t * u ≤ 1 / 3 := by
    dsimp [u]
    nlinarith [sq_nonneg (s - t), sq_nonneg (s - (1 - s - t)),
      sq_nonneg (t - (1 - s - t))]
  by_contra! h
  rcases h with ⟨h₀, h₁, h₂⟩
  have h₀' := mul_nonneg hu (sub_nonneg.mpr h₀.le)
  have h₁' := mul_nonneg hs (sub_nonneg.mpr h₁.le)
  have h₂' := mul_nonneg ht (sub_nonneg.mpr h₂.le)
  have hsum : u + s + t = 1 := by dsimp [u]; ring
  have hpos : 0 < u * (quad s t - 1 / 3) + s * (quad (s - 1) t - 1 / 3) +
      t * (quad s (t - 1) - 1 / 3) := by
    rcases hu.eq_or_lt with hzu | hpu
    · rcases hs.eq_or_lt with hzs | hps
      · have hpt : 0 < t := by linarith
        have := mul_pos hpt (sub_pos.mpr h₂)
        linarith
      · have := mul_pos hps (sub_pos.mpr h₁)
        linarith
    · have := mul_pos hpu (sub_pos.mpr h₀)
      linarith
  linarith

private lemma rhombus_approx (s t : ℝ) :
    ∃ m n : ℤ, quad (s - m) (t - n) ≤ 1 / 3 := by
  let m : ℤ := ⌊s⌋
  let n : ℤ := ⌊t⌋
  let a := s - (m : ℝ)
  let b := t - (n : ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr (Int.floor_le s)
  have hb : 0 ≤ b := sub_nonneg.mpr (Int.floor_le t)
  have ha' : a ≤ 1 := by
    apply sub_le_iff_le_add.mpr
    simpa [add_comm] using (Int.lt_floor_add_one s).le
  have hb' : b ≤ 1 := by
    apply sub_le_iff_le_add.mpr
    simpa [add_comm] using (Int.lt_floor_add_one t).le
  by_cases h : a + b ≤ 1
  · rcases triangle_approx ha hb h with h₀ | h₁ | h₂
    · exact ⟨m, n, h₀⟩
    · refine ⟨m + 1, n, ?_⟩
      push_cast
      rwa [show s - ((m : ℝ) + 1) = a - 1 by dsimp [a]; ring]
    · refine ⟨m, n + 1, ?_⟩
      push_cast
      rwa [show t - ((n : ℝ) + 1) = b - 1 by dsimp [b]; ring]
  · have h' : (1 - a) + (1 - b) ≤ 1 := by linarith
    rcases triangle_approx (sub_nonneg.mpr ha') (sub_nonneg.mpr hb') h' with h₀ | h₁ | h₂
    · refine ⟨m + 1, n + 1, ?_⟩
      push_cast
      convert h₀ using 1
      dsimp [a, b, quad]
      ring
    · refine ⟨m, n + 1, ?_⟩
      push_cast
      convert h₁ using 1
      dsimp [a, b, quad]
      ring
    · refine ⟨m + 1, n, ?_⟩
      push_cast
      convert h₂ using 1
      dsimp [a, b, quad]
      ring

private lemma radius_sq : (1 / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), one_pow]

theorem covering_radius : EisSpec.coveringStatement := by
  constructor
  · intro z
    obtain ⟨s, t, rfl⟩ := plane_surjective z
    obtain ⟨m, n, h⟩ := rhombus_approx s t
    refine ⟨plane m n, ⟨(⟨m, -n⟩ : Integer), plane_int m n⟩, ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [plane_sub, plane_sq, radius_sq]
  · refine ⟨plane (1 / 3) (1 / 3), ?_⟩
    rintro w ⟨⟨m, n⟩, rfl⟩
    have hw : embedding (⟨m, n⟩ : Integer) = plane (m : ℝ) ((-n : ℤ) : ℝ) := by
      simpa using plane_int m (-n)
    rw [hw]
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [plane_sub, plane_sq, radius_sq]
    let j : ℤ := m ^ 2 - m * n + n ^ 2 - m + n
    have he : quad (1 / 3 - (m : ℝ)) (1 / 3 - ((-n : ℤ) : ℝ)) = (j : ℝ) + 1 / 3 := by
      push_cast
      dsimp [quad, j]
      push_cast
      ring
    rw [he]
    have hnon : 0 ≤ quad (1 / 3 - (m : ℝ)) (1 / 3 - ((-n : ℤ) : ℝ)) := by
      rw [← plane_sq]
      positivity
    rw [he] at hnon
    have hj : -1 < j := by
      exact_mod_cast (show (-1 : ℝ) < (j : ℝ) by linarith)
    have hj' : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 0 ≤ j by omega)
    linarith

private lemma embedding_ne_zero {b : Integer} (hb : b ≠ 0) : embedding b ≠ 0 := by
  simpa using (embedding_injective.ne hb)

private lemma norm_eq (x : Integer) :
    normSquared (embedding x) = (x.norm : ℝ) := (embedding_norm x).1

theorem euclidean_division : EisSpec.divisionStatement := by
  intro a b hb
  obtain ⟨w, ⟨q, rfl⟩, hq⟩ := covering_radius.1 (embedding a / embedding b)
  refine ⟨q, a - b * q, by ring, ?_⟩
  have he : embedding (a - b * q) =
      embedding b * (embedding a / embedding b - embedding q) := by
    simp only [map_sub, map_mul, mul_sub]
    field_simp [embedding_ne_zero hb]
  have hq' := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hq
  rw [radius_sq] at hq'
  rw [normSquared, he, norm_mul, mul_pow, normSquared]
  nlinarith [mul_le_mul_of_nonneg_left hq' (sq_nonneg ‖embedding b‖)]

instance instIsDomain : IsDomain Integer :=
  Function.Injective.isDomain embedding embedding_injective

private lemma norm_nonnegative (x : Integer) : 0 ≤ x.norm := by
  exact_mod_cast (show (0 : ℝ) ≤ (x.norm : ℝ) by rw [← norm_eq]; exact sq_nonneg _)

private lemma norm_positive {x : Integer} (hx : x ≠ 0) : 0 < x.norm := by
  exact_mod_cast (show (0 : ℝ) < (x.norm : ℝ) by
    rw [← norm_eq, normSquared]
    exact pow_pos (norm_pos_iff.mpr (embedding_ne_zero hx)) _)

private def quotient (a b : Integer) : Integer :=
  if hb : b = 0 then 0 else Classical.choose (euclidean_division a b hb)

private lemma quotient_bound (a b : Integer) (hb : b ≠ 0) :
    (a - b * quotient a b).norm < b.norm := by
  obtain ⟨r, hr, hle⟩ := Classical.choose_spec (euclidean_division a b hb)
  have hr' : r = a - b * quotient a b := by
    rw [quotient, dite_eq_right hb]
    exact eq_sub_of_add_eq ((add_comm _ _).trans hr.symm)
  rw [hr', norm_eq, norm_eq] at hle
  have hpos : (0 : ℝ) < (b.norm : ℝ) := by exact_mod_cast norm_positive hb
  exact_mod_cast (show ((a - b * quotient a b).norm : ℝ) < (b.norm : ℝ) by linarith)

instance instEuclideanDomain : EuclideanDomain Integer where
  quotient := quotient
  quotient_zero a := by simp [quotient]
  remainder a b := a - b * quotient a b
  quotient_mul_add_remainder_eq a b := by ring
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := (measure fun a : Integer => a.norm.natAbs).wf
  remainder_lt a b hb := by
    have h := quotient_bound a b hb
    have ha := Int.natAbs_of_nonneg (norm_nonnegative (a - b * quotient a b))
    have hb' := Int.natAbs_of_nonneg (norm_nonnegative b)
    omega
  mul_left_not_lt a b hb := by
    have ha := Int.natAbs_of_nonneg (norm_nonnegative a)
    have hab := Int.natAbs_of_nonneg (norm_nonnegative (a * b))
    have hmul : a.norm ≤ (a * b).norm := by
      rw [map_mul]
      exact le_mul_of_one_le_right (norm_nonnegative a) (by have := norm_positive hb; omega)
    omega

theorem euclidean_domain : EisSpec.euclideanStatement := ⟨instEuclideanDomain⟩
theorem principal_ideal_ring : EisSpec.principalType := inferInstanceAs (IsPrincipalIdealRing Integer)
theorem unique_factorization : EisSpec.factorizationType :=
  inferInstanceAs (UniqueFactorizationMonoid Integer)

private lemma norm_formula (x : Integer) : x.norm = x.re ^ 2 - x.re * x.im + x.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

private lemma norm_one_iff_unit (x : Integer) : x.norm = 1 ↔ IsUnit x := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have := norm_nonnegative x
  omega

private lemma omega_square : integralOmega ^ 2 = (⟨-1, -1⟩ : Integer) := by
  ext <;> norm_num [integralOmega, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

theorem units_classification : EisSpec.unitsStatement := by
  rintro ⟨a, b⟩
  rw [← norm_one_iff_unit, norm_formula, omega_square]
  change a ^ 2 - a * b + b ^ 2 = 1 ↔ _
  constructor
  · intro h
    have ha : 3 * a ^ 2 ≤ 4 := by nlinarith only [h, sq_nonneg (a - 2 * b)]
    have hb : 3 * b ^ 2 ≤ 4 := by nlinarith only [h, sq_nonneg (b - 2 * a)]
    have bound (k : ℤ) (hk : 3 * k ^ 2 ≤ 4) : -1 ≤ k ∧ k ≤ 1 := by
      constructor <;> by_contra! hh
      · have h' : k ≤ -2 := by omega
        nlinarith only [hk, mul_nonneg (show 0 ≤ -2 - k by omega)
          (show 0 ≤ 2 - k by omega)]
      · have h' : 2 ≤ k := by omega
        nlinarith only [hk, mul_nonneg (show 0 ≤ k - 2 by omega)
          (show 0 ≤ k + 2 by omega)]
    obtain ⟨ha₁, ha₂⟩ := bound a ha
    obtain ⟨hb₁, hb₂⟩ := bound b hb
    interval_cases a <;> interval_cases b <;>
      first | (exfalso; revert h; decide) |
        norm_num [integralOmega, Set.mem_insert_iff, Set.mem_singleton_iff,
          QuadraticAlgebra.ext_iff]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    intro h
    rcases h with h | h | h | h | h | h <;>
      have ha := congrArg QuadraticAlgebra.re h <;>
      have hb := congrArg QuadraticAlgebra.im h <;>
      change a = _ at ha <;> change b = _ at hb <;>
      rw [ha, hb] <;> rfl

private lemma omega_embedding : embedding integralOmega = omega := by
  rw [show embedding integralOmega = (integralOmega.re : ℂ) + (integralOmega.im : ℂ) * omega
    from embedding_apply _]
  norm_num [integralOmega]

private lemma lambda_embedding : embedding ramifiedInteger = lambda := by
  simp only [ramifiedInteger, lambda, map_add, map_one, map_mul, omega_embedding]
  rw [show (2 : Integer) = ((2 : ℕ) : Integer) by rfl, map_natCast]
  rfl

private lemma lambda_coords : ramifiedInteger = (⟨1, 2⟩ : Integer) := by
  decide

private lemma lambda_sq : ramifiedInteger ^ 2 = -3 := by
  rw [lambda_coords]
  ext <;> norm_num [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private lemma lambda_norm : ramifiedInteger.norm = 3 := by
  rw [lambda_coords, norm_formula]
  decide

private lemma lambda_dvd_iff (x : Integer) : ramifiedInteger ∣ x ↔ 3 ∣ x.re + x.im := by
  rw [lambda_coords]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y.re - y.im, ?_⟩
    simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨⟨2 * k - x.re, k - x.re⟩, ?_⟩
    ext
    · simp; omega
    · simp; omega

private def modLambda : Integer →+* ZMod 3 :=
  (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := -1) (A := ZMod 3)
    ⟨1, by decide⟩).toRingHom

private lemma modLambda_apply (x : Integer) : modLambda x = ((x.re + x.im : ℤ) : ZMod 3) := by
  change (QuadraticAlgebra.lift _ : Integer →ₐ[ℤ] ZMod 3) x = _
  simp [QuadraticAlgebra.lift_apply_apply]

private lemma lambda_ideal : principal ramifiedInteger = RingHom.ker modLambda := by
  ext x
  simp only [principal, Ideal.mem_span_singleton, lambda_dvd_iff, RingHom.mem_ker, modLambda_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm

private lemma lambda_maximal : (principal ramifiedInteger).IsMaximal := by
  rw [lambda_ideal]
  apply RingHom.ker_isMaximal_of_surjective
  intro z
  refine ⟨(z.val : Integer), ?_⟩
  rw [modLambda_apply]
  simp only [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, add_zero, Int.cast_natCast]
  exact ZMod.natCast_zmod_val z

theorem ramified_prime : EisSpec.ramifiedStatement := by
  refine ⟨omega_embedding, lambda_embedding, lambda_sq, ?_, lambda_maximal.isPrime, ?_⟩
  · rw [norm_eq, lambda_norm]
    norm_num
  · intro P hP h3
    symm
    apply lambda_maximal.eq_of_le hP.ne_top
    rw [principal, Ideal.span_le, Set.singleton_subset_iff]
    have hs : ramifiedInteger ^ 2 ∈ P := by rw [lambda_sq]; exact P.neg_mem h3
    exact hP.mem_of_pow_mem 2 hs

private lemma principal_mem (x y : Integer) : x ∈ principal y ↔ y ∣ x :=
  Ideal.mem_span_singleton

private lemma principal_mul (x y : Integer) : principal (x * y) = principal x * principal y :=
  (Ideal.span_singleton_mul_span_singleton _ _).symm

private lemma principal_pow (x : Integer) (k : ℕ) : principal (x ^ k) = principal x ^ k := by
  induction k with
  | zero => simp [principal, Ideal.one_eq_top]
  | succ k ih => simp only [pow_succ, principal_mul, ih]

private lemma principal_nonzero (x : Integer) : principal x ≠ ⊥ ↔ x ≠ 0 := by
  simp [principal]

private lemma exists_generator (I : NonzeroIdeal) : ∃ x : Integer, principal x = I.val := by
  obtain ⟨x, hx⟩ := (inferInstance : I.val.IsPrincipal).principal
  exact ⟨x, hx.symm⟩

theorem norm_index : EisSpec.normIndexStatement := by
  intro x hx
  let f : Integer →ₗ[ℤ] Integer := LinearMap.mulLeft ℤ x
  have hf : Function.Injective f := fun a b h => mul_left_cancel₀ hx h
  have hr : LinearMap.range f = (principal x).restrictScalars ℤ := by
    ext y
    rw [LinearMap.mem_range]
    change (∃ z, x * z = y) ↔ y ∈ principal x
    rw [principal_mem, dvd_def]
    exact exists_congr fun _ => eq_comm
  let B : Module.Basis (Fin 2) ℤ Integer := QuadraticAlgebra.basis (-1) (-1)
  let : Module.Free ℤ Integer := Module.Free.of_basis B
  let : Module.Finite ℤ Integer := Module.Finite.of_basis B
  let e := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)
  have hi := Submodule.natAbs_det_equiv ((principal x).restrictScalars ℤ) e.toAddEquiv
  change (LinearMap.det f).natAbs = Nat.card (Integer ⧸ principal x) at hi
  have hmatrix : LinearMap.toMatrix B B f =
      !![x.re, -x.im; x.im, x.re - x.im] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, f, LinearMap.toMatrix_apply, sub_eq_add_neg,
        QuadraticAlgebra.basis, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  have hd : LinearMap.det f = x.norm := by
    rw [← LinearMap.det_toMatrix B, hmatrix, Matrix.det_fin_two, norm_formula]
    simp
    ring
  rw [← hi, hd, norm_eq]
  rw [Nat.cast_natAbs, abs_of_nonneg]
  exact_mod_cast norm_nonnegative x

private def sixUnits (i : Fin 6) : Integer :=
  ![1, -1, integralOmega, -integralOmega, integralOmega ^ 2, -(integralOmega ^ 2)] i

private lemma sixUnits_spec (u : Integer) : IsUnit u ↔ ∃ i, sixUnits i = u := by
  rw [show IsUnit u ↔ _ from units_classification u]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_succ,
    Fin.exists_fin_zero, sixUnits]
  aesop

private def residue (x : Integer) : ZMod 3 × ZMod 3 := ((x.re : ZMod 3), (x.im : ZMod 3))

private lemma modThree_dvd_iff (x : Integer) : (3 : Integer) ∣ x ↔
    (3 : ℤ) ∣ x.re ∧ (3 : ℤ) ∣ x.im := by
  constructor
  · rintro ⟨y, rfl⟩
    simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, show (3 : Integer).re = 3 by rfl,
      show (3 : Integer).im = 0 by rfl]
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, ha, hb,
      show (3 : Integer).re = 3 by rfl, show (3 : Integer).im = 0 by rfl]

private lemma cast_mod_three (a : ℤ) : (a : ZMod 3) = 0 ↔ (3 : ℤ) ∣ a :=
  ZMod.intCast_zmod_eq_zero_iff_dvd a 3

private lemma same_residue (x y : Integer) :
    Ideal.Quotient.mk (principal 3) x = Ideal.Quotient.mk (principal 3) y ↔
      residue x = residue y := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, principal_mem, modThree_dvd_iff]
  simp only [residue, Prod.mk.injEq, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  rw [← cast_mod_three, ← cast_mod_three]
  simp only [Int.cast_sub, sub_eq_zero]

private lemma sixUnits_residue_injective : Function.Injective (residue ∘ sixUnits) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The six residue pairs with nonzero coordinate sum are the six lifted units. -/
private lemma residue_lifts (a b : ZMod 3) (h : a + b ≠ 0) :
    ∃ i : Fin 6, residue (sixUnits i) = (a, b) := by
  revert h
  fin_cases a <;> fin_cases b <;> decide

private def modLambdaOnThree : (Integer ⧸ principal 3) →+* ZMod 3 :=
  Ideal.Quotient.lift (principal 3) modLambda (by
    intro x hx
    rcases (principal_mem x 3).mp hx with ⟨y, rfl⟩
    have h : modLambda (3 : Integer) = 0 := by decide
    rw [map_mul, h, zero_mul])

private lemma quotient_unit_of_not_lambda (x : Integer) (hx : ¬ ramifiedInteger ∣ x) :
    IsUnit (Ideal.Quotient.mk (principal 3) x) := by
  obtain ⟨i, hi⟩ := residue_lifts (x.re : ZMod 3) (x.im : ZMod 3) (by
    rw [lambda_dvd_iff, ← cast_mod_three] at hx
    exact fun h => hx (by simpa using h))
  rw [← (same_residue (sixUnits i) x).mpr hi]
  exact (sixUnits_spec _ |>.mpr ⟨i, rfl⟩).map _

theorem units_modulo_three : EisSpec.unitsModuloThreeStatement := by
  intro v hv
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective v
  have hne : modLambda x ≠ 0 := by
    have hu := hv.map modLambdaOnThree
    exact hu.ne_zero
  have hab : (x.re : ZMod 3) + (x.im : ZMod 3) ≠ 0 := by
    simpa [modLambda_apply] using hne
  obtain ⟨i, hi⟩ := residue_lifts _ _ hab
  refine ⟨sixUnits i, ⟨(sixUnits_spec _).mpr ⟨i, rfl⟩, (same_residue _ _).mpr hi⟩, ?_⟩
  intro y hy
  obtain ⟨j, rfl⟩ := (sixUnits_spec _).mp hy.1
  have hj := (same_residue _ _).mp hy.2
  have hij : j = i := sixUnits_residue_injective (hj.trans hi.symm)
  rw [hij]

private lemma primary_iff (x : Integer) :
    IsPrimary x ↔ Ideal.Quotient.mk (principal 3) x = 1 := by
  rw [← map_one (Ideal.Quotient.mk (principal 3)), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  rfl

private lemma primary_mul {x y : Integer} (hx : IsPrimary x) (hy : IsPrimary y) :
    IsPrimary (x * y) := by
  rw [primary_iff] at hx hy ⊢
  rw [map_mul, hx, hy, mul_one]

private lemma primary_not_lambda {x : Integer} (hx : IsPrimary x) : ¬ ramifiedInteger ∣ x := by
  rw [primary_iff] at hx
  intro hd
  have h := congrArg modLambdaOnThree hx
  change modLambda x = modLambdaOnThree 1 at h
  rw [map_one] at h
  have hz : modLambda x = 0 := by
    apply RingHom.mem_ker.mp
    rw [← lambda_ideal]
    exact (principal_mem _ _).mpr hd
  rw [hz] at h
  exact zero_ne_one h

private lemma primary_associated_eq {x y : Integer}
    (hx : IsPrimary x) (hy : IsPrimary y) (h : Associated x y) : x = y := by
  obtain ⟨u, hu⟩ := h
  have hm := congrArg (Ideal.Quotient.mk (principal 3)) hu
  rw [map_mul, (primary_iff _).mp hx, (primary_iff _).mp hy, one_mul] at hm
  have he : (u : Integer) = 1 := by
    obtain ⟨v, _, hunique⟩ := units_modulo_three 1 isUnit_one
    exact (hunique _ ⟨u.isUnit, hm⟩).trans (hunique _ ⟨isUnit_one, map_one _⟩).symm
  simpa [he] using hu

private lemma associate_primary (x : Integer) (hx : ¬ ramifiedInteger ∣ x) :
    ∃ y : Integer, IsPrimary y ∧ principal y = principal x := by
  let f := Ideal.Quotient.mk (principal (3 : Integer))
  obtain ⟨u, hu⟩ := quotient_unit_of_not_lambda x hx
  obtain ⟨v, ⟨hv, hev⟩, _⟩ := units_modulo_three (↑(u⁻¹)) (u⁻¹).isUnit
  refine ⟨x * v, (primary_iff _).mpr ?_, ?_⟩
  · change f (x * v) = 1
    rw [map_mul, show f x = (u : Integer ⧸ principal 3) from hu.symm,
      show f v = _ from hev, Units.mul_inv]
  · exact Ideal.span_singleton_mul_right_unit hv x

theorem primary_generator : EisSpec.primaryGeneratorStatement := by
  intro I hI
  obtain ⟨x, hx⟩ := exists_generator I
  have hn : ¬ ramifiedInteger ∣ x := by
    intro h
    have hxp : I.val ≤ principal ramifiedInteger := by
      rw [← hx, principal, principal, Ideal.span_singleton_le_span_singleton]
      exact h
    have h3p : principal (3 : Integer) ≤ principal ramifiedInteger := by
      apply Ideal.span_le.mpr
      rw [Set.singleton_subset_iff]
      apply (principal_mem _ _).mpr
      rw [← neg_neg (3 : Integer), ← lambda_sq]
      exact dvd_neg.mpr (dvd_pow_self _ (by decide))
    exact lambda_maximal.ne_top (top_unique (hI ▸ sup_le hxp h3p))
  obtain ⟨y, hy, hxy⟩ := associate_primary x hn
  refine ⟨y, ⟨hxy.trans hx, hy⟩, ?_⟩
  intro z hz
  apply primary_associated_eq hz.2 hy
  apply Ideal.span_singleton_eq_span_singleton.mp
  exact hz.1.trans (hxy.trans hx).symm

private lemma lambda_ne_zero : ramifiedInteger ≠ 0 := by decide

private lemma lambda_prime : Prime ramifiedInteger := by
  apply Ideal.prime_span_singleton_iff.mp
  exact Ideal.prime_of_isPrime ((principal_nonzero _).mpr lambda_ne_zero) lambda_maximal.isPrime

private lemma emultiplicity_normalized {y : Integer} (hy : IsPrimary y) (k : ℕ) :
    emultiplicity ramifiedInteger (ramifiedInteger ^ k * y) = (k : ℕ∞) := by
  rw [emultiplicity_mul lambda_prime, emultiplicity_pow_self_of_prime lambda_prime,
    emultiplicity_eq_zero.mpr (primary_not_lambda hy), add_zero]

private lemma normalized_unique {I : NonzeroIdeal} {x y : Integer}
    (hx : IsNormalizedGenerator I x) (hy : IsNormalizedGenerator I y) : x = y := by
  obtain ⟨hx, k, a, ha, rfl⟩ := hx
  obtain ⟨hy, l, b, hb, rfl⟩ := hy
  have hab := Ideal.span_singleton_eq_span_singleton.mp (hx.trans hy.symm)
  have hk := emultiplicity_eq_of_associated_right (a := ramifiedInteger) hab
  rw [emultiplicity_normalized ha, emultiplicity_normalized hb] at hk
  have hkl : k = l := by exact_mod_cast hk
  subst l
  congr 1
  apply primary_associated_eq ha hb
  obtain ⟨u, hu⟩ := hab
  refine ⟨u, mul_left_cancel₀ (pow_ne_zero k lambda_ne_zero) ?_⟩
  simpa only [mul_assoc] using hu

private lemma exists_normalized (I : NonzeroIdeal) : ∃ x, IsNormalizedGenerator I x := by
  obtain ⟨x, hx⟩ := exists_generator I
  have hne : x ≠ 0 := (principal_nonzero _).mp (hx.symm ▸ I.property)
  obtain ⟨c, hc, hndvd⟩ :=
    (FiniteMultiplicity.of_prime_left lambda_prime hne).exists_eq_pow_mul_and_not_dvd
  obtain ⟨y, hy, hyc⟩ := associate_primary c hndvd
  let k := multiplicity ramifiedInteger x
  refine ⟨ramifiedInteger ^ k * y, ?_, k, y, hy, rfl⟩
  rw [principal_mul, hyc, ← principal_mul, ← hc, hx]

theorem normalized_generator_spec : EisSpec.normalizedGeneratorStatement := by
  intro I
  have h : IsNormalizedGenerator I (normalizedGenerator I) :=
    Classical.epsilon_spec (exists_normalized I)
  exact ⟨h, fun _ hx => normalized_unique hx h⟩

theorem normalized_generator_primary : EisSpec.normalizedGeneratorPrimaryStatement := by
  intro I hI
  obtain ⟨x, ⟨hx, hp⟩, _⟩ := primary_generator I hI
  have h := (normalized_generator_spec I).2 x ⟨hx, 0, x, hp, by simp⟩
  rwa [← h]

theorem normalized_generator_mul : EisSpec.normalizedGeneratorMultiplicativeStatement := by
  intro I J K hK
  obtain ⟨hI, k, x, hx, heI⟩ := (normalized_generator_spec I).1
  obtain ⟨hJ, l, y, hy, heJ⟩ := (normalized_generator_spec J).1
  symm
  apply (normalized_generator_spec K).2
  refine ⟨?_, k + l, x * y, primary_mul hx hy, ?_⟩
  · rw [principal_mul, hI, hJ, hK]
  · rw [heI, heJ, pow_add]
    ac_rfl

theorem normalized_generator_ramified : EisSpec.normalizedGeneratorRamifiedStatement := by
  intro I hI
  symm
  apply (normalized_generator_spec I).2
  refine ⟨hI.symm, 1, 1, (primary_iff _).mpr (map_one _), by simp⟩

open UniqueFactorizationMonoid
open scoped BigOperators

private lemma ideal_ne_zero (I : NonzeroIdeal) : I.val ≠ 0 := I.property

private lemma le_count_iff (P : Ideal Integer) (I : NonzeroIdeal)
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) (k : ℕ) :
    k ≤ (normalizedFactors I.val).count P ↔ I.val ≤ P ^ k := by
  have hp := Ideal.prime_of_isPrime hP0 hP
  rw [← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
    emultiplicity_eq_count_normalizedFactors hp.irreducible (ideal_ne_zero I), normalize_eq]
  norm_cast

private lemma valuation_eq_count (P : Ideal Integer) (I : NonzeroIdeal) :
    idealValuation P I = (normalizedFactors I.val).count P := by
  classical
  change Eisenstein.idealValuation P I = _
  unfold Eisenstein.idealValuation
  split_ifs with h
  · have he : {k : ℕ | I.val ≤ P ^ k} = Set.Iic ((normalizedFactors I.val).count P) := by
      ext k
      exact (le_count_iff P I h.1 h.2 k).symm
    rw [he]
    exact csSup_Iic
  · symm
    apply Multiset.count_eq_zero_of_notMem
    intro hm
    have hp := prime_of_normalized_factor P hm
    exact h ⟨Ideal.isPrime_of_prime hp, hp.ne_zero⟩

theorem valuation_le_iff : EisSpec.valuationStatement := by
  intro P I hP hP0 k
  change k ≤ idealValuation P I ↔ _
  rw [valuation_eq_count]
  exact le_count_iff P I hP hP0 k

theorem prime_ideal_factorization : EisSpec.primeFactorizationStatement := by
  intro I
  classical
  let m := normalizedFactors I.val
  have hcount (P : Ideal Integer) : Eisenstein.idealValuation P I = m.count P :=
    valuation_eq_count P I
  have hsupport : Function.support (fun P => Eisenstein.idealValuation P I) = ↑m.toFinset := by
    ext P
    simp [hcount]
  refine ⟨hsupport ▸ m.toFinset.finite_toSet, ?_⟩
  change (∏ᶠ P : Ideal Integer, P ^ Eisenstein.idealValuation P I) = I.val
  simp_rw [hcount]
  calc
    _ = (m.map id).prod := (Multiset.prod_map_eq_finprod m id).symm
    _ = I.val := by
      rw [Multiset.map_id]
      exact associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_zero I))

private lemma mobius_eq_factors (I : NonzeroIdeal) :
    Eisenstein.idealMobius I =
      if (normalizedFactors I.val).Nodup then (-1) ^ (normalizedFactors I.val).card else 0 := by
  classical
  unfold Eisenstein.idealMobius
  simp_rw [show ∀ P, Eisenstein.idealValuation P I = (normalizedFactors I.val).count P
    from fun P => valuation_eq_count P I]
  rw [← Multiset.nodup_iff_count_le_one]
  congr 1
  rw [finsum_eq_sum_of_support_subset (s := (normalizedFactors I.val).toFinset)]
  · rw [Multiset.toFinset_sum_count_eq]
  · intro P hP
    exact Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hP)

theorem mobius_divisor_sum : EisSpec.mobiusSumStatement := by
  classical
  intro I
  let m := normalizedFactors I.val
  let s := m.toFinset
  have hle (t : s.powerset) : t.val.val ≤ m := by
    have ht : t.val ≤ s := Finset.mem_powerset.mp t.property
    exact ((Finset.val_le_iff.mpr ht).trans (Multiset.dedup_le m))
  have hprime (t : s.powerset) : ∀ p ∈ t.val.val, Prime p :=
    fun p hp => prime_of_normalized_factor p (Multiset.mem_of_le (hle t) hp)
  -- Subsets of the prime support give precisely the squarefree divisors.
  let f (t : s.powerset) : NonzeroIdeal :=
    ⟨t.val.val.prod, t.val.val.prod_ne_zero_of_prime (hprime t)⟩
  have hf (t : s.powerset) : normalizedFactors (f t).val = t.val.val :=
    normalizedFactors_prod_of_prime (hprime t)
  have hdvd (t : s.powerset) : I.val ≤ (f t).val := by
    rw [← Ideal.dvd_iff_le, dvd_iff_normalizedFactors_le_normalizedFactors
      (ideal_ne_zero (f t)) (ideal_ne_zero I), hf]
    exact hle t
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Finset.val_injective
    rw [← hf a, ← hf b, hab]
  let g (J : NonzeroIdeal) : ℤ :=
    if I.val ≤ J.val then Eisenstein.idealMobius J else 0
  have hsupp : g.support ⊆ (s.powerset.attach.image f : Finset NonzeroIdeal) := by
    intro J hJ
    have hJi : I.val ≤ J.val := by
      by_contra! hn
      exact hJ (ite_eq_right hn)
    have hsq : (normalizedFactors J.val).Nodup := by
      by_contra hn
      exact hJ (by simp [g, mobius_eq_factors, hn])
    let t : s.powerset := ⟨(normalizedFactors J.val).toFinset, by
      apply Finset.mem_powerset.mpr
      have h := (dvd_iff_normalizedFactors_le_normalizedFactors (ideal_ne_zero J)
        (ideal_ne_zero I)).mp (Ideal.dvd_iff_le.mpr hJi)
      exact Multiset.toFinset_subset.mpr (Multiset.subset_of_le h)⟩
    refine Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, Subtype.ext ?_⟩
    change (normalizedFactors J.val).toFinset.val.prod = J.val
    rw [Multiset.toFinset_val, hsq.dedup]
    exact associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_zero J))
  change ∑ᶠ J, g J = _
  rw [finsum_eq_sum_of_support_subset g hsupp,
    Finset.sum_image (fun a _ b _ h => hinj h)]
  have hg (t : s.powerset) : g (f t) = (-1 : ℤ) ^ t.val.card := by
    simp only [g, ite_eq_left (hdvd t), mobius_eq_factors, hf, t.val.nodup, ite_true]
    rfl
  simp_rw [hg]
  rw [Finset.sum_attach s.powerset (fun t : Finset (Ideal Integer) => (-1 : ℤ) ^ t.card)]
  have hexpand := Finset.prod_sub (fun _ : Ideal Integer => (1 : ℤ)) (fun _ => 1) s
  simp only [sub_self, Finset.prod_const_one, mul_one] at hexpand
  rw [← hexpand]
  by_cases hI : I.val = ⊤
  · have hs : s = ∅ := by simp [s, m, hI, ← Ideal.one_eq_top]
    simp [hs, hI]
  · have hs : s.Nonempty := by
      by_contra hn
      have hm : m = 0 := by simpa [s] using Finset.not_nonempty_iff_eq_empty.mp hn
      have he := associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_zero I))
      exact hI (by simpa [show normalizedFactors I.val = 0 from hm, Ideal.one_eq_top] using he.symm)
    obtain ⟨p, hp⟩ := hs
    rw [Finset.prod_eq_zero hp rfl, ite_eq_right hI]

end
end LocalUniformity.Eisenstein.Eis
