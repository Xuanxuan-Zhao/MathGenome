import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.QuadraticFormula
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.ZMod.Basic
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPoisson
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace LocalUniformity.Eisenstein.QuadraticFormula

open QuadraticSpec
open scoped BigOperators

noncomputable section

noncomputable def gamma : gammaType := gammaValue

noncomputable def reciprocity : reciprocityType := reciprocityValue

open private phaseArgument phaseOnLattice embedding_im from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZConventions

private theorem phase_add (x y : ℂ) : phase (x + y) = phase x * phase y := by
  unfold phase LocalUniformity.additivePhase
  rw [← Complex.exp_add, add_div, trace, trace, trace, star_add]
  rw [show (x / lambda + y / lambda + (star (x / lambda) + star (y / lambda))) =
    (x / lambda + star (x / lambda)) + (y / lambda + star (y / lambda)) by abel]
  rw [Complex.add_re]
  push_cast
  ring

private theorem eq_add_mul_of_residue_eq {n x y : Integer} (h : residue n x = residue n y) :
    ∃ k : Integer, x = y + n * k := by
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).mp h)
  exact ⟨k, by rw [← hk]; abel⟩

theorem phase_descent : phaseDescentStatement := by
  constructor
  · intro c hc x y h
    obtain ⟨k, rfl⟩ := eq_add_mul_of_residue_eq h
    have hzc : embedding c ≠ 0 := fun hz => hc (embedding_injective (hz.trans (map_zero _).symm))
    rw [show embedding (y + c * k) ^ 2 / embedding c =
        embedding y ^ 2 / embedding c + embedding (2 * y * k + c * k ^ 2) by
      simp only [map_add, map_mul, map_pow, map_ofNat]
      field_simp
      ring]
    rw [phase_add, phaseOnLattice, mul_one]
  · intro c x y h
    obtain ⟨k, rfl⟩ := eq_add_mul_of_residue_eq h
    rw [show -embedding c * embedding (y + 2 * k) ^ 2 / 4 =
        -embedding c * embedding y ^ 2 / 4 + embedding (-c * (y * k + k ^ 2)) by
      simp only [map_add, map_mul, map_pow, map_ofNat, map_neg]
      ring]
    rw [phase_add, phaseOnLattice, mul_one]

private abbrev ModAlg (n : ℕ) := QuadraticAlgebra (ZMod n) (-1) (-1)

private def modMap (n : ℕ) : Integer →+* ModAlg n :=
  { toFun := fun x => ⟨(x.re : ZMod n), (x.im : ZMod n)⟩
    map_zero' := by ext <;> simp
    map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    map_add' := by intro x y; ext <;> simp
    map_mul' := by
      intro x y
      ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] }

private theorem modMap_apply (n : ℕ) (x : Integer) :
    modMap n x = ⟨(x.re : ZMod n), (x.im : ZMod n)⟩ := by
  rfl

private theorem modMap_surjective (n : ℕ) : Function.Surjective (modMap n) := by
  intro x
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x.re
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective x.im
  exact ⟨⟨a, b⟩, by rw [modMap_apply, ha, hb]⟩

private theorem modMap_ker (n : ℕ) : RingHom.ker (modMap n) = principal (n : Integer) := by
  ext x
  rw [RingHom.mem_ker, principal, Ideal.mem_span_singleton]
  constructor
  · intro h
    rw [modMap_apply] at h
    have h₁ : (x.re : ZMod n) = 0 := congrArg QuadraticAlgebra.re h
    have h₂ : (x.im : ZMod n) = 0 := congrArg QuadraticAlgebra.im h
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.re n).mp h₁
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.im n).mp h₂
    refine ⟨⟨a, b⟩, ?_⟩
    ext <;> simp [ha, hb]
  · rintro ⟨k, rfl⟩
    rw [map_mul, modMap_apply]
    simp [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]

private def residueEquiv (n : ℕ) : Residues (n : Integer) ≃+* ModAlg n :=
  (Ideal.quotEquivOfEq (modMap_ker n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (modMap_surjective n))

private theorem residueEquiv_mk (n : ℕ) (x : Integer) :
    residueEquiv n (residue n x) = modMap n x := rfl

private def modCoords (n : ℕ) : ModAlg n ≃ ZMod n × ZMod n where
  toFun a := (a.re, a.im)
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (n : ℕ) [NeZero n] : Fintype (ModAlg n) :=
  Fintype.ofEquiv _ (modCoords n).symm

private instance (n : ℕ) : DecidableEq (ModAlg n) :=
  fun a b => decidable_of_iff ((a.re, a.im) = (b.re, b.im))
    ((modCoords n).injective.eq_iff)

private def modTwoRep : Fin 4 → Integer :=
  ![0, 1, integralOmega, integralOmega ^ 2]

private theorem modTwoRep_bijective : Function.Bijective (modMap 2 ∘ modTwoRep) := by
  decide

private def residuesTwo : Fin 4 ≃ Residues (2 : Integer) :=
  (Equiv.ofBijective _ modTwoRep_bijective).trans (residueEquiv 2).symm.toEquiv

private theorem residuesTwo_apply (k : Fin 4) :
    residuesTwo k = residue 2 (modTwoRep k) :=
  (residueEquiv 2).injective (by
    change residueEquiv 2 ((residueEquiv 2).symm (modMap 2 (modTwoRep k))) = _
    rw [RingEquiv.apply_symm_apply]
    exact (residueEquiv_mk 2 _).symm)

private theorem phase_quarter (x : Integer) :
    phase (embedding x / 4) = Complex.I ^ x.im := by
  rw [phase, phaseArgument, Complex.div_ofNat_im, embedding_im]
  have hroot : Real.sqrt 3 ≠ 0 := by positivity
  rw [show 2 * ((x.im : ℝ) * Real.sqrt 3 / 2 / 4) / Real.sqrt 3 = (x.im : ℝ) / 4 by
    field_simp, LocalUniformity.additivePhase]
  calc
    _ = Complex.exp ((x.im : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I)) := by
      push_cast
      congr 1
      ring
    _ = _ := by rw [Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]

private theorem dual_at (c y : Integer) :
    phase (-embedding c * embedding y ^ 2 / 4) = Complex.I ^ (-(c * y ^ 2).im) := by
  calc
    _ = phase (embedding (-(c * y ^ 2)) / 4) := by rw [map_neg, map_mul, map_pow, neg_mul]
    _ = _ := by rw [phase_quarter, QuadraticAlgebra.im_neg]

private theorem omega_cube : integralOmega ^ 3 = 1 := by
  ext <;> norm_num [pow_succ, integralOmega, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem closed_form : closedFormStatement := by
  intro c
  unfold dualSum fourTerm
  rw [← finsum_comp_equiv residuesTwo, finsum_eq_sum_of_fintype, Fin.sum_univ_four]
  simp only [residuesTwo_apply]
  have h (j : Fin 4) := phase_descent.2 c
    (Quotient.out (residue 2 (modTwoRep j))) (modTwoRep j) (Ideal.Quotient.mk_out _)
  rw [h 0, h 1, h 2, h 3]
  simp only [dual_at]
  change (Complex.I ^ (-(c * (0 : Integer) ^ 2).im) +
    Complex.I ^ (-(c * (1 : Integer) ^ 2).im) +
    Complex.I ^ (-(c * integralOmega ^ 2).im) +
    Complex.I ^ (-(c * (integralOmega ^ 2) ^ 2).im)) / 2 = _
  have w : (integralOmega ^ 2 : Integer) ^ 2 = integralOmega := by
    rw [← pow_mul]; change integralOmega ^ (3 + 1) = _
    rw [pow_succ, omega_cube, one_mul]
  rw [w]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, QuadraticAlgebra.im_zero, neg_zero,
    zpow_zero, one_pow, mul_one]
  have h₁ : (c * integralOmega ^ 2).im = -c.re := by
    simp [pow_two, integralOmega]
  have h₂ : (c * integralOmega).im = c.re - c.im := by
    simp [integralOmega, sub_eq_add_neg]
  rw [h₁, h₂, neg_neg, neg_sub]

private instance (n : ℕ) [NeZero n] (x : ModAlg n) : Decidable (IsUnit x) :=
  decidable_of_iff (∃ y : ModAlg n, x * y = 1) isUnit_iff_exists_inv.symm

private theorem isUnit_equiv {R S : Type} [Ring R] [Ring S]
    (e : R ≃+* S) (x : R) : IsUnit (e x) ↔ IsUnit x :=
  ⟨fun h => by simpa using h.map e.symm.toRingHom, fun h => h.map e.toRingHom⟩

private def liftFour (x : ModAlg 4) : Integer := ⟨(x.re.val : ℤ), (x.im.val : ℤ)⟩

private theorem modMap_liftFour (x : ModAlg 4) : modMap 4 (liftFour x) = x := by
  rw [modMap_apply]
  ext <;> simp [liftFour]

private theorem modMap_two_eq_of_four_eq {x y : Integer} (h : modMap 4 x = modMap 4 y) :
    modMap 2 x = modMap 2 y := by
  have hr : residue 4 x = residue 4 y :=
    (residueEquiv 4).injective ((residueEquiv_mk 4 x).trans (h.trans (residueEquiv_mk 4 y).symm))
  obtain ⟨k, rfl⟩ := eq_add_mul_of_residue_eq hr
  have h4 : modMap 2 (4 : Integer) = 0 := by decide
  rw [map_add, map_mul, h4, zero_mul, add_zero]

private theorem unit_liftFour : ∀ x : ModAlg 4, IsUnit (modMap 2 (liftFour x)) ↔ IsUnit x := by
  decide

private theorem odd_iff_modFour (c : Integer) : odd c ↔ IsUnit (residue 4 c) := by
  have h := unit_liftFour (modMap 4 c)
  rw [modMap_two_eq_of_four_eq (modMap_liftFour (modMap 4 c))] at h
  unfold odd
  rw [← isUnit_equiv (residueEquiv 2), ← isUnit_equiv (residueEquiv 4)]
  exact h

private theorem squares_modFour : ∀ y : ModAlg 4,
    (∃ u : ModAlg 4, IsUnit u ∧ y = u ^ 2) ↔
      y = 1 ∨ y = modMap 4 integralOmega ∨ y = modMap 4 (integralOmega ^ 2) := by
  decide

theorem square_subgroup : squareSubgroupStatement := by
  refine ⟨odd_iff_modFour, fun y => ?_⟩
  have h := squares_modFour (residueEquiv 4 y)
  simp only [← residueEquiv_mk, ← map_one (residueEquiv 4), (residueEquiv 4).injective.eq_iff] at h
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine Iff.trans ?_ h
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨residueEquiv 4 u, (isUnit_equiv _ _).mpr hu, map_pow _ _ _⟩
  · rintro ⟨u, hu, he⟩
    refine ⟨(residueEquiv 4).symm u, (isUnit_equiv _ _).mpr hu, ?_⟩
    exact (residueEquiv 4).injective (by rw [map_pow, RingEquiv.apply_symm_apply, he])

private def classContains (u : ModAlg 4) (ef : Bool × Bool) : Prop :=
  ∃ v : ModAlg 4, IsUnit v ∧ u = modMap 4 (classRep ef.1 ef.2) * v ^ 2

private instance (u : ModAlg 4) (ef : Bool × Bool) : Decidable (classContains u ef) := by
  unfold classContains
  infer_instance

private theorem classes_modFour :
    ∀ u : ModAlg 4, IsUnit u →
      ∃ ef : Bool × Bool, classContains u ef ∧
        ∀ gh : Bool × Bool, classContains u gh → gh = ef := by
  decide

theorem square_classes : squareClassesStatement := by
  intro u hu
  let e := residueEquiv 4
  have hu' : IsUnit (e u) := hu.map e.toRingHom
  have h (ef : Bool × Bool) : classContains (e u) ef ↔
      (∃ v : Residues (4 : Integer), IsUnit v ∧ u = residue 4 (classRep ef.1 ef.2) * v ^ 2) := by
    constructor
    · rintro ⟨v, hv, eq⟩
      refine ⟨e.symm v, (isUnit_equiv _ _).mpr hv, e.injective ?_⟩
      rw [map_mul, map_pow, RingEquiv.apply_symm_apply]
      exact eq
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e v, hv.map e.toRingHom, by rw [map_mul, map_pow]; rfl⟩
  obtain ⟨ef, hef, hefu⟩ := classes_modFour (e u) hu'
  exact ⟨ef, (h _).mp hef, fun gh hgh => hefu gh ((h _).mpr hgh)⟩

private theorem odd_ne_zero {c : Integer} (h : odd c) : c ≠ 0 := by
  intro hc
  subst c
  have hz : IsUnit (modMap 2 (0 : Integer)) := h.map (residueEquiv 2).toRingHom
  rw [map_zero] at hz
  exact not_isUnit_zero hz

private theorem dual_congr {c d : Integer} (h : residue 4 c = residue 4 d) :
    dualSum c = dualSum d := by
  obtain ⟨k, rfl⟩ := eq_add_mul_of_residue_eq h
  unfold dualSum
  congr 1
  apply congrArg finsum
  funext y
  let x := Quotient.out y
  change phase (-embedding (d + 4 * k) * embedding x ^ 2 / 4) =
    phase (-embedding d * embedding x ^ 2 / 4)
  rw [show -embedding (d + 4 * k) * embedding x ^ 2 / 4 =
      -embedding d * embedding x ^ 2 / 4 + embedding (-k * x ^ 2) by
    simp only [map_add, map_mul, map_ofNat, map_neg, map_pow]
    ring]
  rw [phase_add, phaseOnLattice, mul_one]

private theorem dual_mul_sq (c v : Integer) (hv : odd v) :
    dualSum (c * v ^ 2) = dualSum c := by
  obtain ⟨u, hu⟩ := hv
  let e : Residues (2 : Integer) ≃ Residues (2 : Integer) := u.mulLeft
  unfold dualSum
  rw [← finsum_comp_equiv e (f := fun y =>
    phase (-embedding c * embedding (Quotient.out y) ^ 2 / 4))]
  congr 1
  apply congrArg finsum
  funext y
  have h : residue 2 (Quotient.out (e y)) = residue 2 (v * Quotient.out y) := by
    rw [show residue 2 (Quotient.out (e y)) = e y from Ideal.Quotient.mk_out _,
      map_mul, show residue 2 (Quotient.out y) = y from Ideal.Quotient.mk_out _, ← hu]
    rfl
  rw [phase_descent.2 c _ _ h]
  congr 1
  simp only [map_mul, map_pow]
  ring

private theorem invariance_of_identity (identity : finiteIdentityStatement) :
    invarianceStatement := by
  constructor
  · intro c d hc hd hco hdo heq
    rw [identity c hc hco, identity d hd hdo, dual_congr heq]
  · intro c v hc hco hvo
    have hodd : odd (c * v ^ 2) := by
      unfold odd at *
      rw [map_mul, map_pow]
      exact hco.mul (hvo.pow 2)
    rw [identity _ (odd_ne_zero hodd) hodd, identity _ hc hco, dual_mul_sq c v hvo]

private theorem gamma_congr (identity : finiteIdentityStatement) {a b : Integer}
    (ha : odd a) (hb : odd b) (h : residue 4 a = residue 4 b) :
    gammaValue a = gammaValue b :=
  (invariance_of_identity identity).1 a b (odd_ne_zero ha) (odd_ne_zero hb) ha hb h

private theorem fourTerm_table :
    fourTerm 1 = 1 ∧ fourTerm (-1) = 1 ∧
    fourTerm ramifiedInteger = Complex.I ∧ fourTerm (-ramifiedInteger) = -Complex.I := by
  have I2 : Complex.I ^ (2 : ℤ) = -1 := by exact_mod_cast Complex.I_sq
  have Im1 : Complex.I ^ (-1 : ℤ) = -Complex.I := by rw [zpow_neg_one, Complex.inv_I]
  have Im2 : Complex.I ^ (-2 : ℤ) = -1 := by rw [zpow_neg, I2, inv_neg, inv_one]
  norm_num [fourTerm, ramifiedInteger, integralOmega, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, I2, Im1, Im2]

private theorem odd_of_four_eq {a b : Integer} (ha : odd a) (h : residue 4 a = residue 4 b) :
    odd b := by
  rw [odd_iff_modFour] at ha ⊢
  rwa [← h]

private theorem odd_mul {a b : Integer} (ha : odd a) (hb : odd b) : odd (a * b) := by
  unfold odd at *
  rw [map_mul]
  exact ha.mul hb

private theorem odd_sq {a : Integer} (ha : odd a) : odd (a ^ 2) := by
  rw [pow_two]
  exact odd_mul ha ha

private theorem odd_classRep (e f : Bool) : odd (classRep e f) := by
  rw [odd, ← isUnit_equiv (residueEquiv 2)]
  change IsUnit (modMap 2 (classRep e f))
  cases e <;> cases f <;> decide

private theorem gamma_rep (identity : finiteIdentityStatement) (e f : Bool) :
    gammaValue (classRep e f) = if f then (if e then -Complex.I else Complex.I) else 1 := by
  rw [identity _ (odd_ne_zero (odd_classRep e f)) (odd_classRep e f), closed_form]
  cases e <;> cases f <;>
    simp only [classRep, Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one, neg_one_mul]
  exacts [fourTerm_table.1, fourTerm_table.2.2.1, fourTerm_table.2.1, fourTerm_table.2.2.2]

private theorem table_of_identity (identity : finiteIdentityStatement) : tableStatement := by
  have h := gamma_rep identity
  exact ⟨by simpa [classRep] using h false false,
    by simpa [classRep] using h true false,
    by simpa [classRep] using h false true,
    by simpa [classRep] using h true true⟩

private theorem representative_lifts {c : Integer} (hc : odd c) :
    ∃ e f v, odd v ∧ residue 4 c = residue 4 (classRep e f * v ^ 2) := by
  obtain ⟨⟨e, f⟩, ⟨v, hv, heq⟩, _⟩ :=
    square_classes _ ((odd_iff_modFour c).mp hc)
  refine ⟨e, f, Quotient.out v, (odd_iff_modFour _).mpr ?_, ?_⟩
  · rwa [show residue 4 (Quotient.out v) = v from Ideal.Quotient.mk_out _]
  · rwa [map_mul, map_pow, show residue 4 (Quotient.out v) = v from Ideal.Quotient.mk_out _]

private theorem gamma_rep_of_congr (identity : finiteIdentityStatement) {c v : Integer}
    {e f : Bool} (hc : odd c) (hv : odd v)
    (heq : residue 4 c = residue 4 (classRep e f * v ^ 2)) :
    gammaValue c = gammaValue (classRep e f) := by
  rw [gamma_congr identity hc (odd_mul (odd_classRep e f) (odd_sq hv)) heq]
  exact (invariance_of_identity identity).2 _ _ (odd_ne_zero (odd_classRep e f)) (odd_classRep e f) hv

private theorem norm_of_identity (identity : finiteIdentityStatement) : normStatement := by
  intro c _ hc
  obtain ⟨e, f, v, hv, heq⟩ := representative_lifts hc
  rw [gamma_rep_of_congr identity hc hv heq, gamma_rep identity]
  cases f <;> cases e <;> simp

private theorem classRep_mul_mod (e f g h : Bool) :
    residue 4 (classRep e f * classRep g h) = residue 4 (classRep (e ^^ g) (f ^^ h)) := by
  apply (residueEquiv 4).injective
  change modMap 4 (classRep e f * classRep g h) = modMap 4 (classRep (e ^^ g) (f ^^ h))
  cases e <;> cases f <;> cases g <;> cases h <;> decide

private theorem exponent_of_identity (identity : finiteIdentityStatement) :
    reciprocityExponentStatement := by
  intro e f g h
  unfold reciprocityValue
  rw [gamma_congr identity (odd_mul (odd_classRep e f) (odd_classRep g h))
    (odd_classRep (e ^^ g) (f ^^ h)) (classRep_mul_mod e f g h)]
  simp only [gamma_rep identity]
  cases e <;> cases f <;> cases g <;> cases h <;>
    norm_num [Complex.I_mul_I, Complex.I_ne_zero, Complex.inv_I, div_eq_mul_inv]

private theorem odd_reciprocity_congr (identity : finiteIdentityStatement)
    {a b c d : Integer} (ha : odd a) (hb : odd b) (hc : odd c) (hd : odd d)
    (hac : residue 4 a = residue 4 c) (hbd : residue 4 b = residue 4 d) :
    reciprocityValue a b = reciprocityValue c d := by
  unfold reciprocityValue
  rw [gamma_congr identity ha hc hac, gamma_congr identity hb hd hbd,
    gamma_congr identity (odd_mul ha hb) (odd_mul hc hd)]
  simp only [map_mul, hac, hbd]

private theorem reciprocity_mul_sq (identity : finiteIdentityStatement)
    {a b v : Integer} (ha : odd a) (hb : odd b) (hv : odd v) :
    reciprocityValue (a * v ^ 2) b = reciprocityValue a b := by
  have hs (c : Integer) (hc : odd c) :=
    (invariance_of_identity identity).2 c v (odd_ne_zero hc) hc hv
  unfold reciprocityValue
  rw [show a * v ^ 2 * b = (a * b) * v ^ 2 by ring, hs a ha, hs (a * b) (odd_mul ha hb)]

private theorem reciprocity_comm (a b : Integer) : reciprocityValue a b = reciprocityValue b a := by
  simp only [reciprocityValue, mul_comm]

private theorem reciprocity_rep_left (identity : finiteIdentityStatement) {a b v : Integer}
    {e f : Bool} (ha : odd a) (hb : odd b) (hv : odd v)
    (he : residue 4 a = residue 4 (classRep e f * v ^ 2)) :
    reciprocityValue a b = reciprocityValue (classRep e f) b := by
  rw [odd_reciprocity_congr identity ha hb (odd_mul (odd_classRep e f) (odd_sq hv)) hb he rfl]
  exact reciprocity_mul_sq identity (odd_classRep e f) hb hv

private theorem rep_product_lift {a b v w : Integer} {e f g h : Bool}
    (ha : residue 4 a = residue 4 (classRep e f * v ^ 2))
    (hb : residue 4 b = residue 4 (classRep g h * w ^ 2)) :
    residue 4 (a * b) = residue 4 (classRep (e ^^ g) (f ^^ h) * (v * w) ^ 2) := by
  calc
    _ = residue 4 ((classRep e f * classRep g h) * (v * w) ^ 2) := by
      simp only [map_mul, map_pow] at ha hb ⊢
      rw [ha, hb]
      ring
    _ = _ := by
      simpa only [map_mul] using
        congrArg (fun u => u * residue 4 ((v * w) ^ 2)) (classRep_mul_mod e f g h)

private def reciprocitySign (e f g h : Bool) : ℂ :=
  (-1 : ℂ) ^ (e.toNat * h.toNat + f.toNat * g.toNat + f.toNat * h.toNat)

private theorem sign_cases (e f g h : Bool) :
    reciprocitySign e f g h = 1 ∨ reciprocitySign e f g h = -1 := by
  cases e <;> cases f <;> cases g <;> cases h <;> norm_num [reciprocitySign]

private theorem sign_xor (e f g h i j : Bool) :
    reciprocitySign (e ^^ g) (f ^^ h) i j =
      reciprocitySign e f i j * reciprocitySign g h i j := by
  cases i <;> cases j <;> cases e <;> cases f <;> cases g <;> cases h <;>
    norm_num [reciprocitySign]

private theorem bicharacter_of_identity (identity : finiteIdentityStatement) :
    bicharacterStatement := by
  have hex (e f g h : Bool) := exponent_of_identity identity e f g h
  change ∀ _ _ _ _, _ = reciprocitySign _ _ _ _ at hex
  have repLeft := @reciprocity_rep_left identity
  have repRight {a b v : Integer} {e f : Bool} (ha : odd a) (hb : odd b) (hv : odd v)
      (he : residue 4 b = residue 4 (classRep e f * v ^ 2)) :
      reciprocityValue a b = reciprocityValue a (classRep e f) := by
    rw [reciprocity_comm a b, repLeft hb ha hv he, reciprocity_comm]
  have hsign {a b : Integer} (ha : odd a) (hb : odd b) :
      reciprocityValue a b ∈ ({1, -1} : Set ℂ) := by
    obtain ⟨e, f, v, hv, he⟩ := representative_lifts ha
    obtain ⟨g, h, w, hw, hg⟩ := representative_lifts hb
    rw [repLeft ha hb hv he, repRight (odd_classRep e f) hb hw hg, hex,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact sign_cases e f g h
  have hmul {a b c : Integer} (ha : odd a) (hb : odd b) (hc : odd c) :
      reciprocityValue (a * b) c = reciprocityValue a c * reciprocityValue b c := by
    obtain ⟨e, f, v, hv, he⟩ := representative_lifts ha
    obtain ⟨g, h, w, hw, hg⟩ := representative_lifts hb
    obtain ⟨i, j, u, hu, hi⟩ := representative_lifts hc
    rw [repLeft (odd_mul ha hb) hc (odd_mul hv hw) (rep_product_lift he hg),
      repLeft ha hc hv he, repLeft hb hc hw hg,
      repRight (odd_classRep (e ^^ g) (f ^^ h)) hc hu hi,
      repRight (odd_classRep e f) hc hu hi,
      repRight (odd_classRep g h) hc hu hi,
      hex, hex, hex]
    exact sign_xor e f g h i j
  refine ⟨fun a b ha hb => ⟨hsign ha hb, reciprocity_comm a b⟩, ?_, ?_⟩
  · intro a b c ha hb hc
    refine ⟨hmul ha hb hc, ?_⟩
    rw [reciprocity_comm a (b * c), hmul hb hc ha, reciprocity_comm b a, reciprocity_comm c a]
  · intro a b v ha hb hv
    refine ⟨reciprocity_mul_sq identity ha hb hv, ?_⟩
    rw [reciprocity_comm a (b * v ^ 2), reciprocity_mul_sq identity hb ha hv, reciprocity_comm]

open MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate

private def cosetEquiv (c : Integer) (hc : c ≠ 0) : Residues c × Integer ≃ Integer :=
  Equiv.ofBijective (fun p => Quotient.out p.1 + c * p.2) (by
    have hr (p : Residues c × Integer) : residue c (Quotient.out p.1 + c * p.2) = p.1 := by
      have hzero : residue c c = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c)
      rw [map_add, map_mul, hzero, zero_mul, add_zero]
      exact Ideal.Quotient.mk_out _
    constructor
    · rintro ⟨r, x⟩ ⟨s, y⟩ he
      have hs : r = s := by
        exact (hr (r, x)).symm.trans ((congrArg (residue c) he).trans (hr (s, y)))
      subst s
      exact Prod.ext rfl (mul_left_cancel₀ hc (add_left_cancel he))
    · intro x
      have hx : residue c x = residue c (Quotient.out (residue c x)) :=
        (Ideal.Quotient.mk_out _).symm
      obtain ⟨k, hk⟩ := eq_add_mul_of_residue_eq hx
      exact ⟨(residue c x, k), hk.symm⟩)

private theorem residue_finite (c : Integer) (hc : c ≠ 0) : Finite (Residues c) := by
  apply Nat.finite_of_card_ne_zero
  intro h
  have hi := Eis.norm_index c hc
  change (Nat.card (Residues c) : ℝ) = ‖embedding c‖ ^ 2 at hi
  have hz : embedding c ≠ 0 := fun he => hc (embedding_injective (he.trans (map_zero _).symm))
  rw [h, Nat.cast_zero] at hi
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)) hi.symm

private theorem phaseChirp_temperate (c : ℂ) :
    (fun z : ℂ => phase (z ^ 2 / c)).HasTemperateGrowth := by
  simp only [phase, phaseArgument, LocalUniformity.additivePhase]
  let q : ℂ → ℝ := fun z => 2 * Real.pi * (2 * (z ^ 2 / c).im / Real.sqrt 3)
  have hq : q.HasTemperateGrowth := by
    simp only [q, div_eq_mul_inv]
    fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hq

private theorem gaussian_polynomial_bound {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∃ B : ℝ, ∀ s : ℝ, (1 + |s|) ^ m * Real.exp (-a * s ^ 2) ≤ B := by
  have h (k : ℕ) : Tendsto (fun s : ℝ => |s| ^ k * Real.exp (-a * s ^ 2))
      (cocompact ℝ) (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha (k : ℝ)
  have hzero : Tendsto (fun s : ℝ => (1 + |s|) ^ m * Real.exp (-a * s ^ 2))
      (cocompact ℝ) (𝓝 0) := by
    have hsum := tendsto_finsetSum (Finset.range (m + 1))
      (fun k _ => (h k).const_mul (m.choose k : ℝ))
    simp only [mul_zero, Finset.sum_const_zero] at hsum
    convert hsum using 1
    ext s
    rw [add_comm, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow, mul_one]
    ring
  let f : ZeroAtInftyContinuousMap ℝ ℝ :=
    { toContinuousMap := ⟨_, by fun_prop⟩
      zero_at_infty' := hzero }
  obtain ⟨B, hB⟩ := f.isBounded_range.subset_closedBall (0 : ℝ)
  refine ⟨B, fun s => ?_⟩
  have hs := hB ⟨s, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
  exact (le_abs_self _).trans hs

private def realGaussian (a : ℝ) (ha : 0 < a) : SchwartzMap ℂ ℝ where
  toFun z := Real.exp (-a * ‖z‖ ^ 2)
  smooth' := Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
  decay' := by
    intro k n
    let q : ℂ → ℝ := fun z => -a * ‖z‖ ^ 2
    have hq : q.HasTemperateGrowth := by dsimp [q]; fun_prop
    obtain ⟨l, C, hC, hderiv⟩ := hq.norm_iteratedFDeriv_le_uniform n
    obtain ⟨B, hB⟩ := gaussian_polynomial_bound ha (k + l * n)
    refine ⟨(n.factorial : ℝ) * (C + 1) ^ n * B, fun z => ?_⟩
    have hexp (i : ℕ) (_ : i ≤ n) :
        ‖iteratedFDeriv ℝ i Real.exp (q z)‖ ≤ Real.exp (q z) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hqbound (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
        ‖iteratedFDeriv ℝ i q z‖ ≤ ((C + 1) * (1 + ‖z‖) ^ l) ^ i := by
      refine (hderiv i hin z).trans ?_
      have hbase : 1 ≤ (C + 1) * (1 + ‖z‖) ^ l := by
        exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith [norm_nonneg z]))
      calc
        _ ≤ (C + 1) * (1 + ‖z‖) ^ l := by gcongr; linarith
        _ ≤ _ := le_self_pow₀ hbase (by omega)
    have hcomp := norm_iteratedFDeriv_comp_le Real.contDiff_exp hq.1
      (by simp : (n : ℕ∞ω) ≤ ∞) z hexp hqbound
    change ‖z‖ ^ k * ‖iteratedFDeriv ℝ n (Real.exp ∘ q) z‖ ≤ _
    calc
      _ ≤ (1 + ‖z‖) ^ k * ((n.factorial : ℝ) * Real.exp (q z) *
          ((C + 1) * (1 + ‖z‖) ^ l) ^ n) := by
        apply mul_le_mul
        · gcongr; linarith
        · exact hcomp
        · positivity
        · positivity
      _ = (n.factorial : ℝ) * (C + 1) ^ n *
          ((1 + |‖z‖|) ^ (k + l * n) * Real.exp (-a * ‖z‖ ^ 2)) := by
        rw [abs_of_nonneg (norm_nonneg z), pow_add, pow_mul, mul_pow]
        dsimp [q]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB ‖z‖) (by positivity)

private def complexGaussian (a : ℝ) (ha : 0 < a) : SchwartzMap ℂ ℂ :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (realGaussian a ha)

private def dampedChirp (c : ℂ) (a : ℝ) (ha : 0 < a) : SchwartzMap ℂ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun z => phase (z ^ 2 / c)) (complexGaussian a ha)

private theorem dampedChirp_apply (c : ℂ) (a : ℝ) (ha : 0 < a) (z : ℂ) :
    dampedChirp c a ha z = phase (z ^ 2 / c) * (Real.exp (-a * normSquared z) : ℂ) := by
  have h := congrFun (SchwartzMap.smulLeftCLM_apply (F := ℂ) (phaseChirp_temperate c)
    (complexGaussian a ha)) z
  exact h

private def gaussianRate : ℝ := 2 * Real.pi / Real.sqrt 3

private theorem gaussianRate_pos : 0 < gaussianRate := by
  unfold gaussianRate
  positivity

private def gaussian (z : ℂ) : ℂ := (Real.exp (-gaussianRate * normSquared z) : ℂ)

private theorem phase_norm (z : ℂ) : ‖phase z‖ = 1 := by
  unfold phase LocalUniformity.additivePhase
  exact Complex.norm_exp_ofReal_mul_I _

private theorem phase_real_smul (t : ℝ) (z : ℂ) :
    phase (t • z) = LocalUniformity.additivePhase (t * (2 * z.im / Real.sqrt 3)) := by
  rw [phase, phaseArgument, Complex.smul_im]
  congr 1
  ring

private theorem gaussian_smul (t : ℝ) (z : ℂ) :
    gaussian (t • z) = (Real.exp (-(gaussianRate * t ^ 2) * normSquared z) : ℂ) := by
  unfold gaussian normSquared
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 2
  ring

/-- A translated Gaussian mean from self-duality, scaling, and dominated convergence. -/
private theorem gaussian_mean (b x : ℂ) (hb : b ≠ 0) :
    Tendsto (fun s : ℝ => ((s ^ 2)⁻¹ : ℝ) •
      (∑' n : Integer, gaussian (s⁻¹ • (x + b * embedding n)))) atTop
      (𝓝 ((normSquared b)⁻¹ : ℝ)) := by
  let w (n : Integer) := b⁻¹ * embedding n
  let F (s : ℝ) (n : Integer) := gaussian (s • w n) * phase (x * w n)
  have hsum : Summable (fun n : Integer => ‖gaussian (w n)‖) := by
    have h := (Poisson.scaledTranslated b hb (complexGaussian gaussianRate gaussianRate_pos) 0).2.1
    change Summable (fun n : Integer => ‖fourier gaussian (w n) * phase (0 * w n)‖) at h
    have hg : fourier gaussian = gaussian := Poisson.gaussian
    simpa only [hg, norm_mul, phase_norm, mul_one] using h
  have hdom : ∀ᶠ s : ℝ in atTop, ∀ n, ‖F s n‖ ≤ ‖gaussian (w n)‖ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs n
    rw [show F s n = gaussian (s • w n) * phase (x * w n) from rfl, gaussian_smul]
    simp only [norm_mul, phase_norm, mul_one, gaussian, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hq : 0 ≤ normSquared (w n) := sq_nonneg _
    have hp : 1 ≤ s ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg gaussianRate_pos.le hq)]
  let delta (n : Integer) : ℂ := if n = 0 then 1 else 0
  have hlim (n : Integer) : Tendsto (fun s => F s n) atTop (𝓝 (delta n)) := by
    by_cases hn : n = 0
    · subst n
      have hz : w 0 = 0 := by simp [w]
      simp only [F, delta, hz, smul_zero, mul_zero, ite_true, gaussian, normSquared, norm_zero,
        zero_pow (by decide : 2 ≠ 0), Real.exp_zero, Complex.ofReal_one]
      rw [show phase 0 = 1 from (map_zero embedding ▸ phaseOnLattice 0)]
      simp
    · have hwn : w n ≠ 0 := by
        intro h0
        exact hn (embedding_injective ((mul_eq_zero.mp h0).resolve_left (inv_ne_zero hb) |>.trans (map_zero _).symm))
      have hneg : -(gaussianRate * normSquared (w n)) < 0 := by
        unfold normSquared
        exact neg_neg_of_pos (mul_pos gaussianRate_pos (pow_pos (norm_pos_iff.mpr hwn) 2))
      have ht := Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop_of_neg hneg)
      have ht' := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const (phase (x * w n))
      simp only [delta, hn, ite_false, Complex.ofReal_zero, zero_mul] at ht' ⊢
      refine ht'.congr fun s => ?_
      unfold F
      rw [gaussian_smul]
      dsimp only [Function.comp_apply]
      congr 3
      ring
  have hlimit := tendsto_tsum_of_dominated_convergence hsum hlim hdom
  have hdelta : (∑' n, delta n) = 1 := by
    classical
    rw [tsum_eq_single 0 (fun n hn => ite_eq_right_iff.mpr (fun h => (hn h).elim))]
    simp
  rw [hdelta] at hlimit
  have h := hlimit.const_smul ((normSquared b)⁻¹ : ℝ)
  simp only [Complex.real_smul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hg' : fourier gaussian = gaussian := Poisson.gaussian
  have hP := (Poisson.dilatedClass b hb (complexGaussian gaussianRate gaussianRate_pos)
    x s⁻¹ (inv_pos.mpr hs)).2.2
  change (∑' n : Integer, gaussian (s⁻¹ • (x + b * embedding n))) =
    (normSquared b * s⁻¹ ^ 2)⁻¹ •
      (∑' n : Integer, fourier gaussian ((s⁻¹)⁻¹ • w n) * phase (x * w n)) at hP
  have hscale : (s ^ 2)⁻¹ * (normSquared b * s⁻¹ ^ 2)⁻¹ = (normSquared b)⁻¹ := by
    rw [inv_pow, mul_inv, inv_inv, mul_left_comm,
      inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), mul_one]
  rw [hP, hg', inv_inv, smul_smul, hscale, Complex.real_smul]

private def chirpRate : ℝ := 2 * gaussianRate

private theorem chirpRate_pos : 0 < chirpRate := mul_pos (by norm_num) gaussianRate_pos

private theorem phase_exp (z : ℂ) :
    phase z = Complex.exp ((chirpRate * z.im : ℝ) * Complex.I) := by
  rw [phase, phaseArgument, LocalUniformity.additivePhase]
  congr 2
  unfold chirpRate gaussianRate
  ring

private theorem rotation_for_chirp (c : ℂ) (hc : c ≠ 0) :
    ∃ u : Circle, (u : ℂ) ^ 2 = Complex.I * c / (‖c‖ : ℂ) := by
  let z : ℂ := Complex.I * c / (‖c‖ : ℂ)
  have hnorm : ‖z‖ = 1 := by
    simp [z, norm_ne_zero_iff.mpr hc]
  let u := z ^ (2⁻¹ : ℂ)
  have hu : ‖u‖ = 1 := by
    simpa only [u, Nat.cast_ofNat, hnorm, Real.one_rpow] using Complex.norm_cpow_inv_nat z 2
  refine ⟨⟨u, by simpa [Submonoid.unitSphere] using hu⟩, ?_⟩
  change u ^ (2 : ℕ) = z
  exact Complex.cpow_nat_inv_pow z (by decide : 2 ≠ 0)

private def chirpCoef (c : ℂ) (a : ℝ) : ℂ := a - (chirpRate / ‖c‖ : ℝ) * Complex.I

private def chirpDualDamping (c : ℂ) (a : ℝ) : ℝ :=
  chirpRate ^ 2 / (4 * Complex.normSq (chirpCoef c a))

private def chirpDualPhaseScale (c : ℂ) (a : ℝ) : ℝ :=
  (chirpRate / ‖c‖) ^ 2 / Complex.normSq (chirpCoef c a)

private def chirpAmplitude (c : ℂ) (a : ℝ) : ℝ :=
  gaussianRate / ‖chirpCoef c a‖

private theorem chirpCoef_re (c : ℂ) (a : ℝ) : (chirpCoef c a).re = a := by
  simp [chirpCoef, Complex.mul_re]

private theorem chirpCoef_im (c : ℂ) (a : ℝ) : (chirpCoef c a).im = -(chirpRate / ‖c‖) := by
  simp [chirpCoef, Complex.mul_im]

private theorem chirpCoef_ne_zero (c : ℂ) (a : ℝ) (hc : c ≠ 0) :
    chirpCoef c a ≠ 0 := by
  intro h
  have hz := congrArg Complex.im h
  rw [chirpCoef_im, Complex.zero_im] at hz
  exact (neg_ne_zero.mpr (div_ne_zero chirpRate_pos.ne' (norm_ne_zero_iff.mpr hc))) hz

private theorem chirp_coef_cpow_mul (c : ℂ) (a : ℝ) (ha : 0 < a) :
    ((Real.pi : ℂ) / chirpCoef c a) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) / conj (chirpCoef c a)) ^ (1 / 2 : ℂ) =
      ((Real.pi / ‖chirpCoef c a‖ : ℝ) : ℂ) := by
  let z : ℂ := (Real.pi : ℂ) / chirpCoef c a
  have hz : 0 < z.re := by
    dsimp only [z]
    rw [Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero, chirpCoef_re]
    have hnorm : 0 < Complex.normSq (chirpCoef c a) :=
      Complex.normSq_pos.mpr (fun h => ha.ne' (by simpa only [chirpCoef_re, Complex.zero_re] using congrArg Complex.re h))
    positivity
  have harg : z.arg ≠ Real.pi := ne_of_lt (Complex.arg_lt_pi_iff.mpr (Or.inl hz.le))
  have hconj : (Real.pi : ℂ) / conj (chirpCoef c a) = conj z := by simp [z]
  rw [hconj]
  change z ^ (1 / 2 : ℂ) * conj z ^ (1 / 2 : ℂ) = _
  rw [Complex.conj_cpow _ _ harg, map_div₀, map_one, map_ofNat, Complex.mul_conj']
  have hcpow : ‖z ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖z‖ := by
    simpa only [one_div, Nat.cast_ofNat, Real.sqrt_eq_rpow] using Complex.norm_cpow_inv_nat z 2
  rw [hcpow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _)]
  simp [z, abs_of_pos Real.pi_pos]

/-- Rotation by a unit with square `i c / |c|` diagonalizes the quadratic phase. -/
private theorem fourier_dampedChirp (c : ℂ) (a : ℝ) (hc : c ≠ 0) (ha : 0 < a)
    (w : ℂ) :
    fourier (dampedChirp c a ha) w = (chirpAmplitude c a : ℂ) *
      (Real.exp (-(a * chirpDualDamping c a) * normSquared w) : ℂ) *
      phase (chirpDualPhaseScale c a • (-c * w ^ 2 / 4)) := by
  obtain ⟨u, hu⟩ := rotation_for_chirp c hc
  let U := rotation u
  let W : ℂ := u * w
  let A : ℂ := chirpCoef c a
  let B : Fin 2 → ℂ := ![A, conj A]
  let L : Fin 2 → ℂ := ![(-chirpRate * W.im : ℝ) * Complex.I,
    (-chirpRate * W.re : ℝ) * Complex.I]
  have huNorm : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  have hnormc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
  have huDiv : (u : ℂ) ^ 2 / c = Complex.I / (‖c‖ : ℂ) := by
    rw [hu]
    field_simp
  have hnormU (z : ℂ) : normSquared (U z) = normSquared z := by simp [normSquared]
  have hdiag (v : Fin 2 → ℝ) :
      dampedChirp c a ha (U (Complex.measurableEquivPi.symm v)) *
        fourierKernel (U (Complex.measurableEquivPi.symm v)) w =
      Complex.exp (-∑ i, B i * (v i : ℂ) ^ 2 + ∑ i, L i * v i) := by
    have hsq (z : ℂ) : (U z) ^ 2 / c = (Complex.I / (‖c‖ : ℂ)) * z ^ 2 := by
      simp only [U, rotation_apply, mul_pow, ← huDiv]
      ring
    have hnorm (v : Fin 2 → ℝ) :
        normSquared (Complex.measurableEquivPi.symm v) = v 0 ^ 2 + v 1 ^ 2 := by
      rw [normSquared, Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im, sq]
    simp only [dampedChirp_apply, fourierKernel, phase_exp, hsq, hnormU, hnorm,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [Fin.sum_univ_two, B, L, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.measurableEquivPi_symm_apply]
    change _ = -(A * (v 0 : ℂ) ^ 2 + conj A * (v 1 : ℂ) ^ 2) +
      ((-chirpRate * W.im : ℝ) * Complex.I * (v 0 : ℂ) +
       (-chirpRate * W.re : ℝ) * Complex.I * (v 1 : ℂ))
    have hlin : (-(U (Complex.measurableEquivPi.symm v) * w)).im =
        -(v 0 * W.im + v 1 * W.re) := by
      rw [show U (Complex.measurableEquivPi.symm v) * w =
          ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) * W by
        simp only [U, W, rotation_apply, Complex.measurableEquivPi_symm_apply]
        ring]
      simp [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im]
    simp only [Complex.measurableEquivPi_symm_apply] at hlin
    rw [hlin]
    have him : ((Complex.I / (‖c‖ : ℂ)) *
        ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) ^ 2).im =
        (v 0 ^ 2 - v 1 ^ 2) / ‖c‖ := by
      rw [div_mul_eq_mul_div, Complex.div_ofReal_im]
      simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [him]
    simp only [A, chirpCoef, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hb (i : Fin 2) : 0 < (B i).re := by
    fin_cases i <;> simpa [B, A, chirpCoef_re] using ha
  unfold fourier haar
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / Real.sqrt 3),
    ← U.measurePreserving.integral_comp U.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding,
    ← Complex.volume_preserving_equiv_pi.symm.integral_comp
      Complex.measurableEquivPi.symm.measurableEmbedding]
  simp_rw [hdiag, GaussianFourier.integral_cexp_neg_sum_mul_add hb L, Fin.prod_univ_two]
  change (2 / Real.sqrt 3 : ℝ) •
    (((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ) * Complex.exp (L 0 ^ 2 / (4 * A)) *
    (((Real.pi : ℂ) / conj A) ^ (1 / 2 : ℂ) *
       Complex.exp (L 1 ^ 2 / (4 * conj A)))) = _
  have hprod := chirp_coef_cpow_mul c a ha
  change ((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ) *
    ((Real.pi : ℂ) / conj A) ^ (1 / 2 : ℂ) = _ at hprod
  rw [Complex.real_smul, mul_mul_mul_comm, hprod, ← Complex.exp_add, ← mul_assoc, ← Complex.ofReal_mul]
  rw [show (2 / Real.sqrt 3) * (Real.pi / ‖A‖) = chirpAmplitude c a by
    unfold A chirpAmplitude gaussianRate; ring]
  rw [phase_exp, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  have hW₁ : W.re ^ 2 + W.im ^ 2 = normSquared w := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_mul, huNorm, one_mul]
    rfl
  have hW₂ : W.re ^ 2 - W.im ^ 2 = -(c * w ^ 2).im / ‖c‖ := by
    have hsq : W ^ 2 = Complex.I * (c * w ^ 2) / (‖c‖ : ℂ) := by
      rw [show W ^ 2 = (u : ℂ) ^ 2 * w ^ 2 by exact mul_pow _ _ _, hu]
      ring
    have h := congrArg Complex.re hsq
    simpa only [pow_two, Complex.mul_re, Complex.div_ofReal_re,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] using h
  have hA : A ≠ 0 := chirpCoef_ne_zero c a hc
  have hD : Complex.normSq A ≠ 0 := (Complex.normSq_pos.mpr hA).ne'
  have hL (x : ℝ) : ((-chirpRate * x : ℝ) * Complex.I : ℂ) ^ 2 =
      (-(chirpRate ^ 2 * x ^ 2) : ℝ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  change ((-chirpRate * W.im : ℝ) * Complex.I : ℂ) ^ 2 / (4 * A) +
    ((-chirpRate * W.re : ℝ) * Complex.I : ℂ) ^ 2 / (4 * conj A) = _
  rw [hL, hL]
  rw [show (-(chirpRate ^ 2 * W.im ^ 2) : ℝ) / (4 * A) +
      (-(chirpRate ^ 2 * W.re ^ 2) : ℝ) / (4 * conj A) =
      (-(chirpRate ^ 2 / (4 * Complex.normSq A)) * a * (W.re ^ 2 + W.im ^ 2) : ℝ) +
        ((chirpRate ^ 2 / (4 * Complex.normSq A)) * (chirpRate / ‖c‖) *
          (W.re ^ 2 - W.im ^ 2) : ℝ) * Complex.I by
    have hAA : A * conj A = (Complex.normSq A : ℂ) := Complex.mul_conj A
    have hconj : conj A ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hA
    have hden : (Complex.normSq A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
    have hfrac (x : ℝ) : (x : ℂ) / (4 * A) =
        (x : ℂ) * conj A / (4 * Complex.normSq A) := by
      field_simp
      linear_combination -(x : ℂ) * hAA
    have hfrac' (x : ℝ) : (x : ℂ) / (4 * conj A) =
        (x : ℂ) * A / (4 * Complex.normSq A) := by
      field_simp
      linear_combination -(x : ℂ) * hAA
    rw [hfrac, hfrac']
    rw [show (4 : ℂ) * (Complex.normSq A : ℂ) = ((4 * Complex.normSq A : ℝ) : ℂ) by push_cast; rfl]
    apply Complex.ext <;>
      simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, show A.re = a from chirpCoef_re c a,
        show A.im = -(chirpRate / ‖c‖) from chirpCoef_im c a] <;>
      ring]
  rw [hW₁, hW₂, Complex.smul_im, Complex.div_ofNat_im]
  simp only [neg_mul, Complex.neg_im, chirpDualDamping, chirpDualPhaseScale, A]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    ring

private def latticeGaussian (r s : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (-(gaussianRate * s⁻¹ ^ 2 * r) * normSquared z) : ℂ)

private theorem latticeGaussian_norm (r s : ℝ) (z : ℂ) :
    ‖latticeGaussian r s z‖ = Real.exp (-(gaussianRate * s⁻¹ ^ 2 * r) * normSquared z) := by
  rw [latticeGaussian, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem latticeGaussian_summable (b x : ℂ) (hb : b ≠ 0) (s r : ℝ) (hs : s ≠ 0) (hr : 0 < r) :
    Summable (fun n : Integer => ‖latticeGaussian r s (x + b * embedding n)‖) :=
  (Poisson.scaledTranslated b hb (complexGaussian (gaussianRate * s⁻¹ ^ 2 * r)
    (mul_pos (mul_pos gaussianRate_pos (pow_pos (abs_pos.mpr (inv_ne_zero hs)) 2 |>.trans_eq
      (sq_abs _))) hr)) x).1

private theorem gaussian_variable_mean (b x : ℂ) (hb : b ≠ 0)
    {r : ℝ → ℝ} {R : ℝ} (hr : Tendsto r atTop (𝓝 R)) (hR : 0 < R) :
    Tendsto (fun s : ℝ => ((s ^ 2)⁻¹ : ℝ) •
      (∑' n : Integer, latticeGaussian (r s) s (x + b * embedding n))) atTop
      (𝓝 ((R * normSquared b)⁻¹ : ℝ)) := by
  have hroot := (Real.continuous_sqrt.continuousAt.tendsto.comp hr).inv₀ (Real.sqrt_pos.mpr hR).ne'
  have hpos : ∀ᶠ s in atTop, 0 < r s := hr.eventually (lt_mem_nhds hR)
  have hs' := tendsto_id.atTop_mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hR)) hroot
  have h := ((gaussian_mean b x hb).comp hs').div
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hr) (Complex.ofReal_ne_zero.mpr hR.ne')
  rw [show (↑(normSquared b)⁻¹ : ℂ) / (R : ℂ) = ((R * normSquared b)⁻¹ : ℝ) by
    push_cast
    simp [div_eq_mul_inv, mul_comm]] at h
  refine h.congr' ?_
  filter_upwards [hpos, eventually_gt_atTop (0 : ℝ)] with s hsr hs
  simp only [Function.comp_apply] at *
  have hsq : Real.sqrt (r s) ^ 2 = r s := Real.sq_sqrt hsr.le
  have hr0 : r s ≠ 0 := hsr.ne'
  have hrInv : (s * (Real.sqrt (r s))⁻¹)⁻¹ ^ 2 = s⁻¹ ^ 2 * r s := by
    rw [mul_inv, inv_inv, mul_pow, hsq]
  have hfun (z : ℂ) : gaussian ((s * (Real.sqrt (r s))⁻¹)⁻¹ • z) =
      latticeGaussian (r s) s z := by
    rw [gaussian_smul, hrInv, latticeGaussian, mul_assoc]
  change (( (s * (Real.sqrt (r s))⁻¹) ^ 2)⁻¹ : ℝ) •
      (∑' n : Integer, gaussian ((s * (Real.sqrt (r s))⁻¹)⁻¹ • (x + b * embedding n))) /
      (r s : ℂ) = _
  simp_rw [hfun]
  simp only [Complex.real_smul]
  rw [← inv_pow, hrInv]
  push_cast
  have hrC : (r s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  field_simp [hrC]

private theorem periodic_gaussian_mean {b : Integer} (hb : b ≠ 0)
    {p : Integer → ℂ} {r : ℝ → ℝ} {R : ℝ} (hr : Tendsto r atTop (𝓝 R)) (hR : 0 < R)
    (hp : ∀ x y, residue b x = residue b y → p x = p y)
    (hn : ∀ x, ‖p x‖ = 1) :
    Tendsto (fun s : ℝ => ((s ^ 2)⁻¹ : ℝ) •
      (∑' n : Integer, p n * latticeGaussian (r s) s (embedding n))) atTop
      (𝓝 ((R * normSquared (embedding b))⁻¹ •
        ∑ᶠ y : Residues b, p (Quotient.out y))) := by
  classical
  let : Finite (Residues b) := residue_finite b hb
  let : Fintype (Residues b) := Fintype.ofFinite _
  have hbC : embedding b ≠ 0 := fun h => hb (embedding_injective (h.trans (map_zero _).symm))
  have hcoset (y : Residues b) :=
    (gaussian_variable_mean (embedding b) (embedding (Quotient.out y)) hbC hr hR)
      |>.const_mul (p (Quotient.out y))
  rw [finsum_eq_sum_of_fintype]
  have h := tendsto_finsetSum Finset.univ (fun y _ => hcoset y)
  simp only [Complex.real_smul, mul_comm (p _) (↑(R * normSquared (embedding b))⁻¹),
    ← Finset.mul_sum] at h ⊢
  refine h.congr' ?_
  filter_upwards [hr.eventually (lt_mem_nhds hR), eventually_gt_atTop (0 : ℝ)] with s hrs hs
  let e := cosetEquiv b hb
  let f (x : Integer) := p x * latticeGaussian (r s) s (embedding x)
  have hf : Summable f := by
    apply Summable.of_norm
    have hsumm := latticeGaussian_summable 1 0 one_ne_zero s (r s) hs.ne' hrs
    simpa only [f, norm_mul, hn, one_mul, zero_add] using hsumm
  have hprod : (∑' n, f n) = ∑' y : Residues b, ∑' k : Integer,
      f (Quotient.out y + b * k) := by
    rw [← e.tsum_eq f]
    exact (hf.comp_injective e.injective).tsum_prod'
      (fun y => hf.comp_injective (e.injective.comp (Prod.mk_right_injective y)))
  change _ = (↑(s ^ 2)⁻¹ : ℂ) * ∑' n, f n
  rw [hprod, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hper (k : Integer) : p (Quotient.out y + b * k) = p (Quotient.out y) := by
    apply hp
    rw [map_add, map_mul,
      show residue b b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self b),
      zero_mul, add_zero]
  simp only [f, hper, map_add, map_mul, tsum_mul_left]
  ring

private theorem normSq_chirpCoef (c : ℂ) (a : ℝ) :
    Complex.normSq (chirpCoef c a) = a ^ 2 + (chirpRate / ‖c‖) ^ 2 := by
  rw [Complex.normSq_apply, chirpCoef_re, chirpCoef_im]
  ring

private theorem chirpDualDamping_pos (c : ℂ) (hc : c ≠ 0) (a : ℝ) :
    0 < chirpDualDamping c a :=
  div_pos (pow_pos chirpRate_pos _) (mul_pos (by norm_num)
    (Complex.normSq_pos.mpr (chirpCoef_ne_zero c a hc)))

private theorem phase_smul_error (d : ℝ) (z : ℂ) :
    ‖phase (d • z) - phase z‖ ≤ chirpRate * |d - 1| * ‖z‖ := by
  have hd : d • z = (d - 1) • z + z := by rw [sub_smul, one_smul, sub_add_cancel]
  rw [hd, phase_add, ← sub_one_mul, norm_mul, phase_norm, mul_one, phase_exp, Complex.smul_im,
    mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_mul, abs_of_pos chirpRate_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (abs_nonneg _)) chirpRate_pos.le

/-- Half of the Gaussian damping absorbs the quadratic factor in the phase error. -/
private theorem damped_phase_error (c : ℂ) (hc : c ≠ 0) (a : ℝ) (ha : 0 < a) (w : ℂ) :
    ‖(phase (chirpDualPhaseScale c a • (-c * w ^ 2 / 4)) - phase (-c * w ^ 2 / 4)) *
      (Real.exp (-(a * chirpDualDamping c a) * normSquared w) : ℂ)‖ ≤
      (2 * a * ‖c‖ / chirpRate) *
        Real.exp (-(a * (chirpDualDamping c a / 2)) * normSquared w) := by
  let D := Complex.normSq (chirpCoef c a)
  have hD : 0 < D := Complex.normSq_pos.mpr (chirpCoef_ne_zero c a hc)
  have hds : chirpDualPhaseScale c a - 1 = - (a ^ 2 / D) := by
    unfold chirpDualPhaseScale
    change (chirpRate / ‖c‖) ^ 2 / D - 1 = _
    rw [← neg_div]
    apply (eq_div_iff hD.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ hD.ne', one_mul,
      show D = a ^ 2 + (chirpRate / ‖c‖) ^ 2 from normSq_chirpCoef c a]
    ring
  have hz : ‖-c * w ^ 2 / 4‖ = ‖c‖ * normSquared w / 4 := by
    simp [normSquared]
  let t := a * (chirpDualDamping c a / 2) * normSquared w
  have ht : 0 ≤ t := mul_nonneg (mul_pos ha (half_pos (chirpDualDamping_pos c hc a))).le (sq_nonneg _)
  have he : t * Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp t]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (chirpRate * |chirpDualPhaseScale c a - 1| * ‖-c * w ^ 2 / 4‖) *
        Real.exp (-(a * chirpDualDamping c a) * normSquared w) :=
      mul_le_mul_of_nonneg_right (phase_smul_error _ _) (Real.exp_pos _).le
    _ = (2 * a * ‖c‖ / chirpRate) * (t * Real.exp (-t)) * Real.exp (-t) := by
      rw [hds, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) hD.le), hz,
        mul_assoc (2 * a * ‖c‖ / chirpRate) (t * Real.exp (-t)),
        mul_assoc t, ← Real.exp_add,
        show -t + -t = -(a * chirpDualDamping c a) * normSquared w by dsimp [t]; ring]
      dsimp [t, chirpDualDamping, D]
      field_simp [chirpRate_pos.ne', hD.ne']
    _ ≤ _ := by
      rw [show -(a * (chirpDualDamping c a / 2)) * normSquared w = -t by dsimp [t]; ring]
      calc
        _ ≤ (2 * a * ‖c‖ / chirpRate) * 1 * Real.exp (-t) := by
          gcongr
          exact div_nonneg (by positivity) chirpRate_pos.le
        _ = _ := by rw [mul_one]

private def regularization (s : ℝ) : ℝ := gaussianRate * s⁻¹ ^ 2

private theorem regularization_pos {s : ℝ} (hs : 0 < s) : 0 < regularization s :=
  mul_pos gaussianRate_pos (pow_pos (inv_pos.mpr hs) 2)

private theorem regularization_tendsto : Tendsto regularization atTop (𝓝 0) := by
  unfold regularization
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul gaussianRate

private theorem dualDamping_tendsto (c : ℂ) (hc : c ≠ 0) :
    Tendsto (fun s => chirpDualDamping c (regularization s)) atTop (𝓝 (normSquared c / 4)) := by
  have hnorm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hcoef : ContinuousAt (fun a => chirpCoef c a) 0 := by unfold chirpCoef; fun_prop
  have hnormSq := (Complex.continuous_normSq.continuousAt.tendsto.comp hcoef.tendsto).comp
    regularization_tendsto
  have h := (tendsto_const_nhds (x := chirpRate ^ 2)).div (hnormSq.const_mul (4 : ℝ))
    (mul_ne_zero (by norm_num) (Complex.normSq_pos.mpr (chirpCoef_ne_zero c 0 hc)).ne')
  change Tendsto (fun s => chirpDualDamping c (regularization s)) atTop _ at h
  rw [show chirpRate ^ 2 / (4 * Complex.normSq (chirpCoef c 0)) = normSquared c / 4 by
    rw [normSq_chirpCoef, normSquared]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add]
    field_simp [hnorm, chirpRate_pos.ne']] at h
  exact h

private theorem chirpAmplitude_tendsto (c : ℂ) (hc : c ≠ 0) :
    Tendsto (fun s => (chirpAmplitude c (regularization s) : ℂ)) atTop (𝓝 (‖c‖ / 2 : ℝ)) := by
  have hcoef : ContinuousAt (fun a => chirpCoef c a) 0 := by unfold chirpCoef; fun_prop
  have h := (tendsto_const_nhds (x := gaussianRate)).div ((hcoef.tendsto.comp regularization_tendsto).norm)
    (norm_ne_zero_iff.mpr (chirpCoef_ne_zero c 0 hc))
  change Tendsto (fun s => chirpAmplitude c (regularization s)) atTop _ at h
  have hnorm : ‖chirpCoef c 0‖ = chirpRate / ‖c‖ := by
    simp [chirpCoef, Real.norm_eq_abs, abs_of_pos chirpRate_pos]
  rw [hnorm, div_div_eq_mul_div,
    show gaussianRate * ‖c‖ / chirpRate = ‖c‖ / 2 by
      unfold chirpRate
      field_simp [gaussianRate_pos.ne']] at h
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp h

private def dualArgument (c : ℂ) (n : Integer) : ℂ := -c * embedding n ^ 2 / 4

private def twistedDual (c : ℂ) (s : ℝ) (n : Integer) : ℂ :=
  phase (chirpDualPhaseScale c (regularization s) • dualArgument c n) *
    latticeGaussian (chirpDualDamping c (regularization s)) s (embedding n)

private def untwistedDual (c : ℂ) (s : ℝ) (n : Integer) : ℂ :=
  phase (dualArgument c n) *
    latticeGaussian (chirpDualDamping c (regularization s)) s (embedding n)

private theorem dual_error_tendsto {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun s => ((s ^ 2)⁻¹ : ℝ) •
      ∑' n, (twistedDual c s n - untwistedDual c s n)) atTop (𝓝 (0 : ℂ)) := by
  let r (s : ℝ) := chirpDualDamping c (regularization s) / 2
  have hR : 0 < normSquared c / 4 / 2 :=
    half_pos (div_pos (pow_pos (norm_pos_iff.mpr hc) 2) (by norm_num))
  have hr : Tendsto r atTop (𝓝 (normSquared c / 4 / 2)) :=
    (dualDamping_tendsto c hc).div_const 2
  have hm := gaussian_variable_mean 1 0 one_ne_zero hr hR
  simp only [one_mul, zero_add] at hm
  have hmR := Complex.continuous_re.continuousAt.tendsto.comp hm
  let M (s : ℝ) := ((s ^ 2)⁻¹ : ℝ) *
    ∑' n : Integer, ‖latticeGaussian (r s) s (embedding n)‖
  have hMr : Tendsto M atTop (𝓝 ((normSquared c / 4 / 2 * normSquared 1)⁻¹ : ℝ)) := by
    have heq : ∀ᶠ s : ℝ in atTop, _ := eventually_gt_atTop (0 : ℝ)
    refine (show Tendsto (fun s : ℝ =>
      (((s ^ 2)⁻¹ : ℝ) • ∑' n : Integer, latticeGaussian (r s) s (embedding n) : ℂ).re)
      atTop _ by
        change Tendsto _ atTop (𝓝 ((↑((normSquared c / 4 / 2 * normSquared 1)⁻¹ : ℝ) : ℂ).re))
        exact hmR).congr' ?_
    filter_upwards [heq] with s hs
    have h := (latticeGaussian_summable 1 0 one_ne_zero s (r s) hs.ne'
      (half_pos (chirpDualDamping_pos c hc _))).of_norm
    simp only [one_mul, zero_add] at h
    rw [Complex.smul_re, Complex.re_tsum h]
    simp only [M, latticeGaussian_norm, smul_eq_mul]
    simp only [latticeGaussian, Complex.ofReal_re]
  have hlim : Tendsto (fun s => (2 * regularization s * ‖c‖ / chirpRate) * M s) atTop (𝓝 0) := by
    have h := (((regularization_tendsto.const_mul (2 : ℝ)).mul_const ‖c‖).div_const chirpRate).mul hMr
    simpa only [mul_zero, zero_mul, zero_div] using h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hpos := regularization_pos hs
  let a := regularization s
  let B (n : Integer) := (2 * a * ‖c‖ / chirpRate) * ‖latticeGaussian (r s) s (embedding n)‖
  have hB : Summable B := by
    have h := latticeGaussian_summable 1 0 one_ne_zero s (r s) hs.ne'
      (half_pos (chirpDualDamping_pos c hc _))
    simpa only [B, one_mul, zero_add] using h.mul_left (2 * a * ‖c‖ / chirpRate)
  have hpt (n : Integer) : ‖twistedDual c s n - untwistedDual c s n‖ ≤ B n := by
    rw [twistedDual, untwistedDual, ← sub_mul, show B n =
      (2 * a * ‖c‖ / chirpRate) * Real.exp (-(a * (chirpDualDamping c a / 2)) *
        normSquared (embedding n)) by dsimp only [B]; rw [latticeGaussian_norm]; rfl]
    exact damped_phase_error c hc a hpos (embedding n)
  have hS := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpt hB
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
  calc
    _ ≤ ((s ^ 2)⁻¹ : ℝ) * ∑' n, B n :=
      mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hS).trans (hS.tsum_le_tsum hpt hB))
        (inv_nonneg.mpr (sq_nonneg _))
    _ = _ := by simp only [B, M, tsum_mul_left]; ring

/-- Apply Poisson summation to the damped quadratic phase and compare the two
Gaussian means as the spatial scale tends to infinity. -/
theorem finite_identity : finiteIdentityStatement := by
  intro c hc _
  let C := embedding c
  have hC : C ≠ 0 := fun h => hc (embedding_injective (h.trans (map_zero _).symm))
  have hCpos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  let p (n : Integer) := phase (embedding n ^ 2 / C)
  let r (s : ℝ) := chirpDualDamping C (regularization s)
  let left (s : ℝ) := ((s ^ 2)⁻¹ : ℝ) •
    ∑' n : Integer, p n * latticeGaussian 1 s (embedding n)
  have hL := periodic_gaussian_mean hc (p := p) (r := fun _ => 1)
    (tendsto_const_nhds (x := (1 : ℝ))) zero_lt_one
    (phase_descent.1 c hc) (fun _ => phase_norm _)
  have hRpos : 0 < normSquared C / 4 := div_pos (pow_pos hCpos 2) (by norm_num)
  have hR := periodic_gaussian_mean (by
    exact_mod_cast (show (2 : ℤ) ≠ 0 by decide) : (2 : Integer) ≠ 0)
    (p := fun n => phase (dualArgument C n)) (dualDamping_tendsto C hC) hRpos
    (phase_descent.2 c) (fun _ => phase_norm _)
  have hR' := hR.add (dual_error_tendsto hC)
  simp only [add_zero] at hR'
  have hRT : Tendsto (fun s => ((s ^ 2)⁻¹ : ℝ) • ∑' n, twistedDual C s n) atTop
      (𝓝 ((normSquared C / 4 * normSquared (embedding 2))⁻¹ •
        ∑ᶠ y : Residues (2 : Integer), phase (dualArgument C (Quotient.out y)))) := by
    refine hR'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have hS := latticeGaussian_summable 1 0 one_ne_zero s (r s) hs.ne'
      (chirpDualDamping_pos C hC _)
    simp only [one_mul, zero_add] at hS
    have hU : Summable (untwistedDual C s) := by
      apply Summable.of_norm
      simpa only [untwistedDual, norm_mul, phase_norm, one_mul] using hS
    have hT : Summable (twistedDual C s) := by
      apply Summable.of_norm
      simpa only [twistedDual, norm_mul, phase_norm, one_mul] using hS
    change ((s ^ 2)⁻¹ : ℝ) • (∑' n, untwistedDual C s n) +
      ((s ^ 2)⁻¹ : ℝ) • ∑' n, (twistedDual C s n - untwistedDual C s n) = _
    rw [hT.tsum_sub hU, smul_sub, add_sub_cancel]
  have hRT' := (chirpAmplitude_tendsto C hC).mul hRT
  have hLR : ∀ᶠ s : ℝ in atTop, left s =
      (chirpAmplitude C (regularization s) : ℂ) * ((s ^ 2)⁻¹ : ℝ) •
        ∑' n, twistedDual C s n := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have h0 : phase 0 = 1 := (map_zero embedding ▸ phaseOnLattice 0)
    have hPoisson := (Poisson.scaledTranslated 1 one_ne_zero (dampedChirp C (regularization s)
      (regularization_pos hs)) 0).2.2
    simp only [one_mul, zero_add, inv_one, zero_mul, h0, mul_one, normSquared, norm_one,
      one_pow, one_smul] at hPoisson
    unfold left
    have hleft (n : Integer) :
        dampedChirp C (regularization s) (regularization_pos hs) (embedding n) =
          p n * latticeGaussian 1 s (embedding n) := by
      rw [dampedChirp_apply, latticeGaussian, mul_one]
      rfl
    have hright (n : Integer) :
        fourier (dampedChirp C (regularization s) (regularization_pos hs)) (embedding n) =
          (chirpAmplitude C (regularization s) : ℂ) * twistedDual C s n := by
      rw [fourier_dampedChirp C _ hC (regularization_pos hs), twistedDual, latticeGaussian,
        dualArgument, regularization]
      ring
    simp_rw [hleft, hright, tsum_mul_left] at hPoisson
    rw [hPoisson, Complex.real_smul, Complex.real_smul]
    ring
  have hEq := tendsto_nhds_unique hL (hRT'.congr' (hLR.mono fun _ h => h.symm))
  have htwo : normSquared (embedding (2 : Integer)) = 4 := by norm_num [normSquared, map_ofNat]
  rw [htwo, one_mul, div_mul_cancel₀ (normSquared C) (by norm_num)] at hEq
  change ((normSquared C)⁻¹ : ℝ) • (∑ᶠ y : Residues c, p (Quotient.out y)) =
    (‖C‖ / 2 : ℝ) * ((normSquared C)⁻¹ : ℝ) •
      ∑ᶠ y : Residues (2 : Integer), phase (dualArgument C (Quotient.out y)) at hEq
  unfold gammaValue dualSum
  change (‖C‖ : ℂ)⁻¹ * (∑ᶠ x : Residues c, p (Quotient.out x)) =
    (∑ᶠ y : Residues (2 : Integer), phase (dualArgument C (Quotient.out y))) / 2
  simp only [Complex.real_smul, normSquared] at hEq
  have hm := congrArg (fun z : ℂ => (‖C‖ : ℂ) * z) hEq
  push_cast at hm
  field_simp [Complex.ofReal_ne_zero.mpr hCpos.ne'] at hm ⊢
  linear_combination hm

theorem invariance : invarianceStatement :=
  invariance_of_identity (finite_identity)

theorem table : tableStatement :=
  table_of_identity (finite_identity)

theorem reciprocity_exponent : reciprocityExponentStatement :=
  exponent_of_identity (finite_identity)

theorem norm_gamma : normStatement :=
  norm_of_identity (finite_identity)

theorem bicharacter : bicharacterStatement :=
  bicharacter_of_identity (finite_identity)

end
end LocalUniformity.Eisenstein.QuadraticFormula
