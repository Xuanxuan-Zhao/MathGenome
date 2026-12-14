import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LargePrime
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SplitShifts
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Padic
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeData
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Polynomial.BigOperators

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SplitShifts
open scoped BigOperators ENNReal
open MeasureTheory Set

namespace LocalUniformity.LargePrime

noncomputable section

open CubeDataSpec PadicSpec
open Compatible (haar residue)
variable {p : ℕ} [hp : Fact p.Prime]

local instance : Fact (p ^ 1).Prime := ⟨by simpa using hp.out⟩

private def cylinder (r : ZMod (p ^ 1)) : Set ℤ_[p] :=
  residue p 1 ⁻¹' {r}

private theorem cylinder_measurable (r : ZMod (p ^ 1)) :
    MeasurableSet (cylinder r) :=
  (Compatible.Results.residue_continuous p 1).measurable (measurableSet_singleton r)

private theorem cylinder_mass (r : ZMod (p ^ 1)) :
    haar p (cylinder r) = (p : ℝ≥0∞)⁻¹ := by
  simpa [cylinder] using Compatible.Results.cylinderMass p 1 r

private theorem integral_cylinders (F : ℤ_[p] → ℂ) (hF : Integrable F (haar p)) :
    (∫ x, F x ∂haar p) = ∑ r : ZMod (p ^ 1), ∫ x in cylinder r, F x ∂haar p := by
  simp_rw [← integral_indicator (cylinder_measurable _)]
  rw [← integral_finsetSum _ (fun r _ => hF.indicator (cylinder_measurable r))]
  congr 1
  funext x
  rw [Finset.sum_eq_single ((residue p 1) x)]
  · simp [cylinder]
  · intro r _ hr
    exact indicator_of_notMem (show x ∉ cylinder r from Ne.symm hr) F
  · simp

private theorem norm_cylinder_integral (F : ℤ_[p] → ℂ) (r : ZMod (p ^ 1))
    (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖∫ x in cylinder r, F x ∂haar p‖ ≤ (p : ℝ)⁻¹ := by
  simpa [Measure.real, cylinder_mass] using norm_setIntegral_le_of_norm_le_const
    (measure_lt_top (haar p) (cylinder r)) (fun x _ => hF x)

private theorem integrand_norm {j : ℕ} {b : ℤ_[p] → ℂ} (hb : ∀ x, ‖b x‖ ≤ 1)
    (c : CubeTuple j) (x : ℤ_[p]) : ‖localCubeIntegrand p b c x‖ ≤ 1 := by
  unfold localCubeIntegrand
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro ω _
  unfold CubeSpec.conjugateAt
  split_ifs <;> simpa [conjugate] using hb (x + (CubeSpec.position c.1 c.2 ω : ℤ))

private theorem valuation_zero_of_good (x : ℤ_[p]) (hn : x ≠ 0)
    (hx : residue p 1 x ≠ 0) : x.valuation = 0 := by
  by_contra h
  apply hx
  apply (Compatible.Results.residue_zero_iff p 1 x).mpr
  exact (PadicInt.mem_span_pow_iff_le_valuation x hn 1).mpr (Nat.pos_of_ne_zero h)

private theorem localFactor_on_unit {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q)
    (f : ArithmeticSequence) (hf : CoprimeMultiplicative f)
    (hfn : ∃ n : ℕ, 0 < n ∧ f n ≠ 0) (τ : ℝ) (atZero : ℂ) (x : ℤ_[p])
    (hx : (residue p 1) x ≠ 0) :
    localFactor ξ f τ p atZero x = localCharacter ξ p (residue p _ x) := by
  classical
  have hn : x ≠ 0 := fun h => hx (by simp [h])
  have hv := valuation_zero_of_good x hn hx
  have hu := PadicInt.unitCoeff_spec hn
  rw [hv, pow_zero, mul_one] at hu
  change (if h : x = 0 then atZero else
    localCoefficient ξ f τ p x.valuation * localCharacter ξ p (residue p _ (PadicInt.unitCoeff h))) = _
  rw [dite_eq_right hn, hv, Padic.local_coefficient_zero ξ f hf hfn τ p, one_mul]
  exact congrArg (fun z => localCharacter ξ p (residue p _ z)) hu.symm

private def signed {m : ℕ} (χ : DirichletCharacter ℂ m) (positive : Bool) :
    DirichletCharacter ℂ m :=
  if positive then χ else χ⁻¹

private theorem prime_bound (hsplit : SplitShiftsSpec.statement)
    {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ZMod (p ^ 1))
    (ha : Function.Injective a) (sgn : ι → Bool)
    (χ : DirichletCharacter ℂ (p ^ 1)) (hχ : χ.IsPrimitive)
    (F : ℤ_[p] → ℂ) (hF : Integrable F (haar p)) (hb : ∀ x, ‖F x‖ ≤ 1)
    (hmodel : ∀ x, (∀ i, residue p 1 x + a i ≠ 0) →
      F x = ∏ i, signed χ (sgn i) (residue p 1 x + a i)) :
    ‖∫ x, F x ∂haar p‖ ≤ (Fintype.card ι : ℝ) / p +
      (Fintype.card ι - 1 : ℕ) / Real.sqrt (p : ℝ) := by
  classical
  have hne : χ ≠ 1 := by
    intro h
    have hc := (DirichletCharacter.eq_one_iff_conductor_eq_one.mp h).symm.trans hχ
    exact hp.out.ne_one (by simpa using hc.symm)
  let G (r : ZMod (p ^ 1)) := ∏ i, signed χ (sgn i) (r + a i)
  let E : Finset (ZMod (p ^ 1)) := Finset.univ.image (fun i => -a i)
  have hcard : E.card ≤ Fintype.card ι := Finset.card_image_le
  have hgood (r : ZMod (p ^ 1)) (hr : r ∉ E) (i : ι) : r + a i ≠ 0 := by
    intro h
    exact hr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left h).symm⟩)
  have hGzero (r : ZMod (p ^ 1)) (hr : r ∈ E) : G r = 0 := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← hi, neg_add_cancel, MulChar.map_zero]
  have hformula (r : ZMod (p ^ 1)) (hr : r ∉ E) :
      (∫ x in cylinder r, F x ∂haar p) = (p : ℝ)⁻¹ • G r := by
    calc
      _ = ∫ _ in cylinder r, G r ∂haar p := by
        apply setIntegral_congr_fun (cylinder_measurable r)
        intro x hx
        change residue p 1 x = r at hx
        rw [hmodel x (by simpa only [hx] using hgood r hr), hx]
      _ = _ := by rw [setIntegral_const]; simp [Measure.real, cylinder_mass]
  have hsumG : ‖∑ r, G r‖ ≤ (Fintype.card ι - 1 : ℕ) * Real.sqrt (p : ℝ) := by
    let e := Fintype.equivFin ι
    have hh := hsplit (p ^ 1) (Fintype.card ι) Fintype.card_pos χ hne
      (fun i => -a (e.symm i)) (fun i k h => e.symm.injective (ha (neg_injective h)))
      (sgn ∘ e.symm)
    simp only [pow_one, sub_neg_eq_add, Function.comp_apply] at hh
    convert hh using 3
    exact (e.symm.prod_comp (fun i => signed χ (sgn i) (_ + a i))).symm
  rw [integral_cylinders F hF]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun r => r ∈ E)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hreg :
      (∑ r ∈ Finset.univ.filter (fun r => r ∉ E), ∫ x in cylinder r, F x ∂haar p) =
        (p : ℝ)⁻¹ • (∑ r, G r) := by
    rw [Finset.smul_sum]
    calc
      _ = ∑ r ∈ Finset.univ.filter (fun r => r ∉ E), (p : ℝ)⁻¹ • G r :=
        Finset.sum_congr rfl (fun r hr => hformula r (Finset.mem_filter.mp hr).2)
      _ = _ := Finset.sum_subset (Finset.filter_subset _ _) (fun r _ hr => by
        rw [hGzero r (by simpa using hr), smul_zero])
  rw [hreg]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hE : ‖∑ r ∈ E, ∫ x in cylinder r, F x ∂haar p‖ ≤ (Fintype.card ι : ℝ) / p := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun r _ => norm_cylinder_integral F r hb)).trans ?_)
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right
      (show (E.card : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard) (inv_nonneg.mpr hp0.le)
  have hs : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = p :=
    Real.mul_self_sqrt hp0.le
  have hregbound : ‖(p : ℝ)⁻¹ • (∑ r, G r)‖ ≤
      (Fintype.card ι - 1 : ℕ) / Real.sqrt (p : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp0.le)]
    refine (mul_le_mul_of_nonneg_left hsumG (inv_nonneg.mpr hp0.le)).trans_eq ?_
    have hs0 := Real.sqrt_ne_zero'.mpr hp0
    field_simp
    rw [pow_two, hs, mul_comm]
  exact (norm_add_le _ _).trans (add_le_add hE hregbound)

private def sign {R : Type*} [One R] [Neg R] (b : Bool) : R :=
  if b then 1 else -1

private theorem sign_ne_zero {R : Type*} [Nontrivial R] [Ring R] (b : Bool) :
    (sign b : R) ≠ 0 := by cases b <;> simp [sign]

open Polynomial in
private def numerator {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (a : ι → K) (sgn : ι → Bool) : K[X] :=
  ∑ i, C (sign (sgn i)) * ∏ l ∈ Finset.univ.erase i, (X + C (a l))

open Polynomial in
private theorem numerator_ne_zero {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Field K] (a : ι → K) (ha : Function.Injective a) (sgn : ι → Bool) :
    numerator a sgn ≠ 0 := by
  let i : ι := Classical.choice inferInstance
  have he : (numerator a sgn).eval (-a i) ≠ 0 := by
    simp only [numerator, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
    rw [Finset.sum_eq_single i]
    · apply mul_ne_zero (sign_ne_zero _)
      apply Finset.prod_ne_zero_iff.mpr
      intro l hl
      rw [neg_add_eq_sub, sub_ne_zero]
      exact fun h => (Finset.mem_erase.mp hl).1 (ha h)
    · intro l _ hl
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_univ _⟩)
        (neg_add_cancel (a i)), mul_zero]
    · simp
  exact fun h => he (by rw [h, eval_zero])

open Polynomial in
private theorem numerator_degree {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (a : ι → K) (sgn : ι → Bool) :
    (numerator a sgn).natDegree ≤ Fintype.card ι - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  simp

open Polynomial in
private theorem numerator_eval {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (a : ι → K) (sgn : ι → Bool) (r : K) (hr : ∀ i, r + a i ≠ 0) :
    (numerator a sgn).eval r =
      (∏ i, (r + a i)) * (∑ i, sign (sgn i) * (r + a i)⁻¹) := by
  simp only [numerator, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.prod_erase_mul _ (fun l => r + a l) (Finset.mem_univ i)]
  calc
    _ = (∏ l ∈ Finset.univ.erase i, (r + a l)) * sign (sgn i) := mul_comm _ _
    _ = _ := by rw [mul_assoc, mul_left_comm (r + a i), mul_inv_cancel₀ (hr i), mul_one]

private theorem prod_one_add_square_zero {ι R : Type*} [CommRing R]
    (δ : R) (hδ : δ * δ = 0) (v : ι → R) (s : Finset ι) :
    (∏ i ∈ s, (1 + δ * v i)) = 1 + δ * ∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    linear_combination v i * (∑ i ∈ s, v i) * hδ

private theorem signed_shift {m : ℕ} (χ : DirichletCharacter ℂ m) (b : Bool)
    (u : (ZMod m)ˣ) (δ : ZMod m) (hδ : δ * δ = 0) :
    signed χ b ((u : ZMod m) + δ) =
      signed χ b u * χ (1 + δ * (sign b * ((u⁻¹ : (ZMod m)ˣ) : ZMod m))) := by
  let z := δ * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)
  have hz : z * z = 0 := by
    dsimp [z]
    linear_combination (((u⁻¹ : (ZMod m)ˣ) : ZMod m) ^ 2) * hδ
  have hmul : (u : ZMod m) + δ = u * (1 + z) := by
    simp [z, mul_add, mul_left_comm (u : ZMod m)]
  rw [hmul, map_mul]
  congr 1
  cases b
  · simp only [signed, Bool.false_eq_true, ite_false, sign, neg_one_mul, mul_neg]
    rw [MulChar.inv_apply_eq_inv']
    change (χ (1 + z))⁻¹ = χ (1 + -z)
    have he : (1 + z) * (1 + -z) = 1 := by linear_combination -hz
    have hc : χ (1 + z) * χ (1 + -z) = 1 := by rw [← map_mul, he, map_one]
    exact inv_eq_of_mul_eq_one_right hc
  · simp [signed, sign, z]

private theorem residue_prime_power_zero (k : ℕ) :
    residue p k ((p : ℤ_[p]) ^ k) = 0 := by
  rw [← Nat.cast_pow, map_natCast, ZMod.natCast_self]

private theorem padic_unit_of_good (x : ℤ_[p]) (hx : residue p 1 x ≠ 0) : IsUnit x := by
  have hn : x ≠ 0 := fun h => hx (by simp [h])
  have hv := valuation_zero_of_good x hn hx
  have hu := PadicInt.unitCoeff_spec hn
  rw [hv, pow_zero, mul_one] at hu
  rw [hu]
  exact (PadicInt.unitCoeff hn).isUnit

private theorem primitive_last_layer (k : ℕ)
    (χ : DirichletCharacter ℂ (p ^ (k + 1))) (hχ : χ.IsPrimitive) :
    ∃ y : ℤ_[p], χ (residue p (k + 1) (1 + (p : ℤ_[p]) ^ k * y)) ≠ 1 := by
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let hd : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p (Nat.le_succ k)
  have hn : ¬ χ.FactorsThrough (p ^ k) := by
    intro h
    have hl : χ.conductor ≤ p ^ k := Nat.sInf_le h
    rw [show χ.conductor = p ^ (k + 1) from hχ] at hl
    exact (not_le_of_gt (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self k))) hl
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd] at hn
  change ¬ ∀ u, u ∈ (ZMod.unitsMap hd).ker → u ∈ χ.toUnitHom.ker at hn
  push Not at hn
  obtain ⟨u, hu, hχu⟩ := hn
  have hu' : (ZMod.castHom hd (ZMod (p ^ k))) (u : ZMod (p ^ (k + 1))) = 1 := by
    exact congrArg Units.val (show ZMod.unitsMap hd u = 1 from hu)
  obtain ⟨x, hx⟩ := Compatible.Results.residueSurjective p (k + 1) u
  have hz : residue p k (x - 1) = 0 := by
    rw [map_sub, map_one, ← Compatible.Results.residueCompatible p k (k + 1) (Nat.le_succ k) x,
      hx]
    exact sub_eq_zero.mpr hu'
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp
    ((Compatible.Results.residue_zero_iff p k (x - 1)).mp hz)
  refine ⟨y, ?_⟩
  have he : 1 + (p : ℤ_[p]) ^ k * y = x := by rw [← hy]; ring
  rw [he, hx]
  exact fun h => hχu (Units.ext h)

private theorem residue_last_mul_eq (k : ℕ) {u v : ℤ_[p]}
    (h : residue p 1 u = residue p 1 v) :
    residue p (k + 1) ((p : ℤ_[p]) ^ k * u) =
      residue p (k + 1) ((p : ℤ_[p]) ^ k * v) := by
  have hz : residue p 1 (u - v) = 0 := by simp [h]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp
    ((Compatible.Results.residue_zero_iff p 1 (u - v)).mp hz)
  apply sub_eq_zero.mp
  rw [← map_sub, ← mul_sub, hw, pow_one, ← mul_assoc, ← pow_succ, map_mul,
    residue_prime_power_zero, zero_mul]

private theorem cylinder_cancellation {ι : Type} [Fintype ι] (k : ℕ) (hk : 0 < k)
    (χ : DirichletCharacter ℂ (p ^ (k + 1))) (hχ : χ.IsPrimitive)
    (A : ι → ℤ_[p]) (sgn : ι → Bool) (F : ℤ_[p] → ℂ)
    (hmodel : ∀ x, (∀ i, residue p 1 x + residue p 1 (A i) ≠ 0) →
      F x = ∏ i, signed χ (sgn i) (residue p (k + 1) (x + A i)))
    (r : ZMod (p ^ 1)) (hr : ∀ i, r + residue p 1 (A i) ≠ 0)
    (hD : (∑ i, sign (sgn i) * (r + residue p 1 (A i))⁻¹) ≠ 0) :
    (∫ x in cylinder r, F x ∂haar p) = 0 := by
  classical
  let D : ZMod (p ^ 1) := ∑ i, sign (sgn i) * (r + residue p 1 (A i))⁻¹
  obtain ⟨v, hv⟩ := Compatible.Results.residueSurjective p 1 D⁻¹
  obtain ⟨y, hy⟩ := primitive_last_layer k χ hχ
  let t : ℤ_[p] := (p : ℤ_[p]) ^ k * (y * v)
  have ht : residue p 1 t = 0 := by
    have h : residue p 1 (p : ℤ_[p]) = 0 := by simpa using residue_prime_power_zero (p := p) 1
    simp [t, h, zero_pow hk.ne']
  let M := residue p (k + 1)
  let δ := M t
  have hδ : δ * δ = 0 := by
    change M t * M t = 0
    have hpow : k + 1 + (k - 1) = k + k := by omega
    have htprod : t * t = (p : ℤ_[p]) ^ (k + 1) *
        ((p : ℤ_[p]) ^ (k - 1) * (y * v) ^ 2) := by
      calc
        t * t = (p : ℤ_[p]) ^ (k + k) * (y * v) ^ 2 := by
          rw [pow_add]
          dsimp [t]
          ring
        _ = _ := by rw [← hpow, pow_add, mul_assoc]
    rw [← map_mul, htprod, map_mul, show M ((p : ℤ_[p]) ^ (k + 1)) = 0 from
      residue_prime_power_zero (k + 1), zero_mul]
  let w := χ (M (1 + (p : ℤ_[p]) ^ k * y))
  have hshift (x : ℤ_[p]) (hx : x ∈ cylinder r) : F (t + x) = w * F x := by
    change residue p 1 x = r at hx
    have htx : residue p 1 (t + x) = r := by rw [map_add, ht, zero_add, hx]
    have hu (i : ι) : IsUnit (x + A i) := padic_unit_of_good _ (by rw [map_add, hx]; exact hr i)
    let U (i : ι) : ℤ_[p]ˣ := (hu i).unit
    let V (i : ι) : ℤ_[p] := sign (sgn i) * (↑((U i)⁻¹) : ℤ_[p])
    have hU (i : ι) : (↑(U i) : ℤ_[p]) = x + A i := (hu i).unit_spec
    have hVi (i : ι) : residue p 1 (V i) = sign (sgn i) * (r + residue p 1 (A i))⁻¹ := by
      have hi : residue p 1 (↑((U i)⁻¹) : ℤ_[p]) = (r + residue p 1 (A i))⁻¹ := by
        symm
        apply inv_eq_of_mul_eq_one_right
        rw [← hx, ← map_add, ← hU, ← map_mul, Units.mul_inv, map_one]
      rw [map_mul, hi]
      cases sgn i <;> simp [sign]
    have hV : residue p 1 (∑ i, V i) = D := by simp only [map_sum, hVi, D]
    have hphase : δ * (∑ i, M (V i)) = M ((p : ℤ_[p]) ^ k * y) := by
      rw [← map_sum, ← map_mul, show t * (∑ i, V i) =
          (p : ℤ_[p]) ^ k * ((y * v) * (∑ i, V i)) by simp [t, mul_assoc]]
      apply residue_last_mul_eq
      rw [map_mul, map_mul, hv, hV, mul_assoc, inv_mul_cancel₀ hD, mul_one]
    rw [hmodel (t + x) (by simpa only [htx] using hr), hmodel x (by simpa only [hx] using hr)]
    calc
      _ = ∏ i, (signed χ (sgn i) (M (x + A i)) * χ (1 + δ * M (V i))) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [add_assoc, map_add, add_comm (M t)]
        have hs := signed_shift χ (sgn i) ((U i).map M.toMonoidHom) δ hδ
        simpa [V, hU, sign, M, δ, apply_ite] using hs
      _ = _ := by
        rw [Finset.prod_mul_distrib, ← map_prod, prod_one_add_square_zero δ hδ,
          hphase, ← map_one M, ← map_add M, mul_comm]
  let G : ℤ_[p] → ℂ := (cylinder r).indicator F
  have hG (x : ℤ_[p]) : G (t + x) = w * G x := by
    have he : t + x ∈ cylinder r ↔ x ∈ cylinder r := by
      change residue p 1 (t + x) = r ↔ residue p 1 x = r
      rw [map_add, ht, zero_add]
    by_cases hx : x ∈ cylinder r
    · simpa [G, hx, he.mpr hx] using hshift x hx
    · have htx : t + x ∉ cylinder r := fun h => hx (he.mp h)
      simp [G, hx, htx]
  have hI : (∫ x, G x ∂haar p) = w * (∫ x, G x ∂haar p) := by
    calc
      _ = ∫ x, G (t + x) ∂haar p := (integral_add_left_eq_self G t).symm
      _ = ∫ x, w * G x ∂haar p := integral_congr_ae (ae_of_all _ hG)
      _ = _ := integral_const_mul w G
  rw [← integral_indicator (cylinder_measurable r)]
  change (∫ x, G x ∂haar p) = 0
  exact (mul_eq_zero.mp (show (w - 1) * (∫ x, G x ∂haar p) = 0 by
    rw [sub_mul, one_mul, ← hI, sub_self])).resolve_left (sub_ne_zero.mpr hy)

private theorem prime_power_bound {ι : Type} [Fintype ι] [Nonempty ι] (k : ℕ) (hk : 0 < k)
    (χ : DirichletCharacter ℂ (p ^ (k + 1))) (hχ : χ.IsPrimitive)
    (A : ι → ℤ_[p]) (ha : Function.Injective (fun i => residue p 1 (A i)))
    (sgn : ι → Bool) (F : ℤ_[p] → ℂ) (hF : Integrable F (haar p)) (hb : ∀ x, ‖F x‖ ≤ 1)
    (hmodel : ∀ x, (∀ i, residue p 1 x + residue p 1 (A i) ≠ 0) →
      F x = ∏ i, signed χ (sgn i) (residue p (k + 1) (x + A i))) :
    ‖∫ x, F x ∂haar p‖ ≤ (2 * (Fintype.card ι : ℝ)) / p := by
  classical
  let a (i : ι) := residue p 1 (A i)
  let P := numerator a sgn
  let E := (Finset.univ.image (fun i => -a i)) ∪ P.roots.toFinset
  have hcard : (E.card : ℝ) ≤ 2 * Fintype.card ι := by
    have hh : P.roots.toFinset.card ≤ Fintype.card ι :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        ((numerator_degree a sgn).trans (Nat.sub_le _ _)))
    have hE : E.card ≤ Fintype.card ι + Fintype.card ι :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le hh)
    exact_mod_cast (by simpa [two_mul] using hE : E.card ≤ 2 * Fintype.card ι)
  have hzero (r : ZMod (p ^ 1)) (hr : r ∉ E) : (∫ x in cylinder r, F x ∂haar p) = 0 := by
    have hreg (i : ι) : r + a i ≠ 0 := by
      intro h
      exact hr (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_univ _, (eq_neg_of_add_eq_zero_left h).symm⟩))
    apply cylinder_cancellation k hk χ hχ A sgn F hmodel r hreg
    intro h
    have hrP : P.eval r = 0 := by
      rw [numerator_eval a sgn r hreg, h, mul_zero]
    exact hr (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (numerator_ne_zero a ha sgn)).mpr hrP)))
  rw [integral_cylinders F hF, ← Finset.sum_subset (Finset.subset_univ E)
    (fun r _ hr => hzero r hr)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun r _ => norm_cylinder_integral F r hb)).trans ?_)
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (p : ℝ)⁻¹)

private theorem local_bound (hsplit : SplitShiftsSpec.statement)
    {ι : Type} [Fintype ι] [Nonempty ι] (e : ℕ) (he : 0 < e)
    (χ : DirichletCharacter ℂ (p ^ e)) (hχ : χ.IsPrimitive)
    (A : ι → ℤ_[p]) (ha : Function.Injective (fun i => residue p 1 (A i)))
    (sgn : ι → Bool) (F : ℤ_[p] → ℂ) (hF : Integrable F (haar p)) (hb : ∀ x, ‖F x‖ ≤ 1)
    (hmodel : ∀ x, (∀ i, residue p 1 x + residue p 1 (A i) ≠ 0) →
      F x = ∏ i, signed χ (sgn i) (residue p e (x + A i))) :
    ‖∫ x, F x ∂haar p‖ ≤ (2 * (Fintype.card ι : ℝ)) / p +
      (if e = 1 then (Fintype.card ι : ℝ) / Real.sqrt (p : ℝ) else 0) := by
  cases e with
  | zero => omega
  | succ k =>
    by_cases hk : k = 0
    · subst k
      have h := prime_bound hsplit (fun i => residue p 1 (A i)) ha sgn χ hχ F hF hb
        (fun x hx => by simpa only [map_add] using hmodel x hx)
      simp only [Nat.zero_add, ite_true] at *
      apply h.trans (add_le_add (div_le_div_of_nonneg_right
        (by have : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _; linarith) (by positivity)) ?_)
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (Fintype.card ι) 1)
        (Real.sqrt_nonneg _)
    · have hne : k + 1 ≠ 1 := by omega
      simpa only [hne, ite_false, add_zero] using
        prime_power_bound k (Nat.pos_of_ne_zero hk) χ hχ A ha sgn F hF hb hmodel

theorem large_prime_conditional (hsplit : SplitShiftsSpec.statement) :
    LargePrimeSpec.statement := by
  classical
  intro j
  obtain ⟨C₀, hC₀, hcollision⟩ := CubeData.residue_collision_bound j
  let v : ℝ := Fintype.card (CubeVertex j)
  let C : ℝ := C₀ + 2 * v
  have hv : 0 ≤ v := by positivity
  have hCv : v ≤ C := by dsimp only [C]; linarith
  refine ⟨C, by dsimp only [C]; linarith, ?_⟩
  intro N hN q _ ξ hξ f hf hfm hfn τ p hp hpq atZero hz
  let b := localFactor ξ f τ p atZero
  let e := q.factorization p
  let χ := localCharacter ξ p
  have he : 0 < e := by
    have hmem := Nat.mem_primeFactors.mpr ⟨hp.out, hpq, NeZero.ne q⟩
    simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero] using hmem
  have hχ : χ.IsPrimitive := (Padic.local_character ξ hξ p).1
  have hbm : Measurable b := Padic.local_factor_measurable ξ f τ p atZero
  have hbb : ∀ x, ‖b x‖ ≤ 1 := Padic.local_factor_bound ξ f hf τ p atZero hz
  let S := cubes j N
  let collision := residueCollisions j N p
  let B := (2 * v) / p + (if e = 1 then v / Real.sqrt (p : ℝ) else 0)
  have hB : 0 ≤ B := by
    dsimp only [B]
    split_ifs <;> positivity
  let L (c : CubeTuple j) := ‖localCubeIntegral p b c‖
  have hpoint (c : CubeTuple j) (hc : c ∈ S) : L c ≤ (if c ∈ collision then 1 else 0) + B := by
    have hdata := Padic.local_cube p b hbm hbb c
    by_cases hc' : c ∈ collision
    · simp only [hc', ite_true]
      exact hdata.2.trans (le_add_of_nonneg_right hB)
    · rw [ite_eq_right hc', zero_add]
      let A (ω : CubeVertex j) : ℤ_[p] := (CubeSpec.position c.1 c.2 ω : ℤ)
      have hinj : Function.Injective (fun i => residue p 1 (A i)) := by
        intro i l hil
        by_contra hne
        apply hc'
        refine Finset.mem_filter.mpr ⟨hc, i, l, hne, ?_⟩
        have hd : p ∣ p ^ 1 := by simp
        simpa [A, ZMod.cast_intCast hd] using
          congrArg (ZMod.castHom hd (ZMod p)) hil
      apply local_bound hsplit e he χ hχ A hinj (fun i => decide (Even i.card))
        (localCubeIntegrand p b c) hdata.1 (integrand_norm hbb c)
      intro x hx
      unfold localCubeIntegrand
      apply Finset.prod_congr rfl
      intro i _
      change CubeSpec.conjugateAt i (b (x + A i)) = _
      dsimp only [b]
      rw [localFactor_on_unit ξ f hfm hfn τ atZero (x + A i) (by simpa only [map_add] using hx i)]
      by_cases hh : Even i.card
      · simp [signed, CubeSpec.conjugateAt, hh, χ, e]
      · simpa [signed, CubeSpec.conjugateAt, hh, χ, e, conjugate]
          using (MulChar.star_apply' (localCharacter ξ p) (residue p e (x + A i)))
  have hsubset : collision ⊆ S := Finset.filter_subset _ _
  have hsum : (∑ c ∈ S, L c) ≤ (collision.card : ℝ) + (S.card : ℝ) * B := by
    refine (Finset.sum_le_sum hpoint).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [← Finset.sum_filter]
    have heq : S.filter (fun c => c ∈ collision) = collision := by
      ext c
      exact ⟨fun hc => (Finset.mem_filter.mp hc).2, fun hc => Finset.mem_filter.mpr ⟨hsubset hc, hc⟩⟩
    rw [heq]
    simp
  have hS : 0 < (S.card : ℝ) := by
    have hcount := (CubeData.cube_count j N hN).1
    have hcard : 0 < S.card := by
      by_contra! hh
      have hzero : (cubes j N).card = 0 := Nat.eq_zero_of_le_zero hh
      simp [hzero] at hcount
      exact hN.ne' hcount
    exact_mod_cast hcard
  change (∑ c ∈ S, L c) / (S.card : ℝ) ≤ _
  calc
    _ ≤ ((collision.card : ℝ) + (S.card : ℝ) * B) / (S.card : ℝ) :=
      div_le_div_of_nonneg_right hsum hS.le
    _ = (collision.card : ℝ) / (S.card : ℝ) + B := by rw [add_div, mul_div_cancel_left₀ _ hS.ne']
    _ ≤ C₀ * ((p : ℝ)⁻¹ + (N : ℝ)⁻¹) + B :=
      add_le_add (hcollision N p hN hp.out) le_rfl
    _ ≤ _ := by
      have hNn : 0 ≤ (N : ℝ)⁻¹ := by positivity
      have hde : 2 * v * (p : ℝ)⁻¹ ≤ 2 * v * ((N : ℝ)⁻¹ + (p : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hNn) (by positivity)
      have hterm : (if e = 1 then v / Real.sqrt (p : ℝ) else 0) ≤
          (if e = 1 then C / Real.sqrt (p : ℝ) else 0) := by
        split_ifs
        · exact div_le_div_of_nonneg_right hCv (Real.sqrt_nonneg _)
        · rfl
      dsimp only [B, C] at *
      rw [div_eq_mul_inv (2 * v), add_mul, add_comm ((p : ℝ)⁻¹) ((N : ℝ)⁻¹)]
      linarith

end
end LocalUniformity.LargePrime

theorem _root_.«LocalUniformity».«LargePrime».«large_prime» : _root_.«LocalUniformity».«LargePrimeSpec».«statement» :=
  @_root_.«LocalUniformity».«LargePrime».«large_prime_conditional» (@_root_.«LocalUniformity».«SplitShifts».«splitShifts»)
