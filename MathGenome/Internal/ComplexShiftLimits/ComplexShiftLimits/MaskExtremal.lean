import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BinomialPhases
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveModulus
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskExtremal
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex

open scoped BigOperators Nat
open Finset Polynomial

namespace ComplexShiftLimits

noncomputable section

abbrev primeUnitIndex := MaskExtremalSpec.primeUnitIndex
abbrev maskPrimeWeight := MaskExtremalSpec.maskPrimeWeight
abbrev maskExtremalPolynomial := MaskExtremalSpec.maskExtremalPolynomial
abbrev maskExtremalPhase := MaskExtremalSpec.maskExtremalPhase

theorem maskPrimeWeight_eq (p : Nat.Primes) (k : ℕ) :
    maskPrimeWeight p k =
      k / (p.val - 1) + (k / (p.val - 1)).factorial.factorization p.val := by
  let a := k / (p.val - 1)
  have ha : a ≤ k := Nat.div_le_self _ _
  have hlog : Nat.log p.val a < k + 1 :=
    Nat.lt_succ_of_le ((Nat.log_le_self _ _).trans ha)
  rw [Nat.factorization_factorial p.prop hlog]
  unfold maskPrimeWeight MaskExtremalSpec.maskPrimeWeight
  rw [Finset.sum_range_succ', ← Finset.sum_Ico_add' _ 0 k 1]
  simp [a, Nat.div_div_eq_div_mul, Nat.mul_comm, Nat.add_comm]

theorem factorialFactorization_le_maskPrimeWeight (p : Nat.Primes) (k : ℕ) :
    k.factorial.factorization p.val ≤ maskPrimeWeight p k := by
  rw [Nat.factorization_factorial p.prop (Nat.lt_succ_of_le (Nat.log_le_self p.val k))]
  unfold maskPrimeWeight MaskExtremalSpec.maskPrimeWeight
  rw [Finset.sum_range_succ, ← Finset.sum_Ico_add' _ 0 k 1, Nat.Ico_zero_eq_range]
  apply le_trans _ (Nat.le_add_right _ _)
  apply Finset.sum_le_sum
  intro j _
  apply Nat.div_le_div_left
  · rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  · exact Nat.mul_pos (pow_pos p.prop.pos _) (by have := p.prop.two_le; omega)

theorem primeUnitIndex_block (p : Nat.Primes) (r j : ℕ) (hr : r < p.val - 1) :
    primeUnitIndex p ((p.val - 1) * j + r) = p.val * j + r + 1 := by
  have hd : 0 < p.val - 1 := by omega
  simp [primeUnitIndex, MaskExtremalSpec.primeUnitIndex, Nat.mul_add_div hd,
    Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]

theorem primeUnitIndex_strictMono (p : Nat.Primes) : StrictMono (primeUnitIndex p) := by
  have h pidx : primeUnitIndex p pidx = pidx + pidx / (p.val - 1) + 1 := by
    unfold primeUnitIndex MaskExtremalSpec.primeUnitIndex
    have hsplit : p.val * (pidx / (p.val - 1)) =
        (p.val - 1) * (pidx / (p.val - 1)) + pidx / (p.val - 1) := by
      calc
        _ = ((p.val - 1) + 1) * (pidx / (p.val - 1)) := by
          rw [Nat.sub_add_cancel p.prop.pos]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    rw [hsplit]
    have hdiv := Nat.div_add_mod pidx (p.val - 1)
    omega
  intro i j hij
  rw [h, h]
  exact Nat.succ_lt_succ (Nat.add_lt_add_of_lt_of_le hij (Nat.div_le_div_right hij.le))

theorem mem_range_primeUnitIndex (p : Nat.Primes) (x : ℕ) :
    x ∈ Set.range (primeUnitIndex p) ↔ ¬ p.val ∣ x := by
  have hd : 0 < p.val - 1 := by have := p.prop.two_le; omega
  constructor
  · rintro ⟨i, rfl⟩ h
    have hi := Nat.mod_lt i hd
    have hmod : (i % (p.val - 1) + 1) % p.val = i % (p.val - 1) + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hz := Nat.mod_eq_zero_of_dvd h
    simp only [primeUnitIndex, MaskExtremalSpec.primeUnitIndex, Nat.add_assoc,
      Nat.mul_add_mod, hmod] at hz
    omega
  · intro hx
    have hxne : x % p.val ≠ 0 := fun h => hx (Nat.dvd_of_mod_eq_zero h)
    have hlt := Nat.mod_lt x p.prop.pos
    refine ⟨(p.val - 1) * (x / p.val) + (x % p.val - 1), ?_⟩
    rw [primeUnitIndex_block _ _ _ (by omega), Nat.add_assoc,
      Nat.sub_add_cancel (show 1 ≤ x % p.val by omega), Nat.div_add_mod]

theorem maskPrimeWeight_term_eq_zero (p : Nat.Primes) {k j : ℕ} (hj : k < j) :
    k / (p.val ^ j * (p.val - 1)) = 0 := by
  have hd : 1 ≤ p.val - 1 := by have := p.prop.two_le; omega
  exact Nat.div_eq_of_lt (hj.trans ((Nat.lt_pow_self p.prop.one_lt).trans_le
    (Nat.le_mul_of_pos_right _ hd)))

private theorem mask_product_dvd (p : Nat.Primes) (k : ℕ) (x : ℤ)
    (hx : ¬ (p.val : ℤ) ∣ x) :
    (p.val : ℤ) ^ maskPrimeWeight p k ∣
      ∏ i ∈ range k, (x - (primeUnitIndex p i : ℤ)) := by
  let a := k / (p.val - 1)
  let r := (x % (p.val : ℤ) - 1).toNat
  let t := x / (p.val : ℤ)
  have hp : 0 < (p.val : ℤ) := by exact_mod_cast p.prop.pos
  have hrnonneg := Int.emod_nonneg x hp.ne'
  have hrlt := Int.emod_lt_of_pos x hp
  have hrne : x % (p.val : ℤ) ≠ 0 := fun hz => hx (Int.dvd_of_emod_eq_zero hz)
  have hrInt : (r : ℤ) = x % (p.val : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
  have hr : r < p.val - 1 := by omega
  have hxEq : x = (p.val : ℤ) * t + r + 1 := by
    dsimp [t]
    rw [hrInt]
    linarith [Int.emod_add_mul_ediv x (p.val : ℤ)]
  -- One index with the residue of x from each complete block of p - 1 units.
  let f := fun j : ℕ => (p.val - 1) * j + r
  have hinj : Function.Injective f := by
    intro j l hj
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p.val - 1 by omega)
    exact Nat.add_right_cancel hj
  have hsubset : (range a).image f ⊆ range k := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢
    have hb : (p.val - 1) * a ≤ k := Nat.mul_div_le _ _
    calc
      f j < (p.val - 1) * (j + 1) := by
        dsimp [f]
        rw [Nat.mul_succ]
        exact Nat.add_lt_add_left hr _
      _ ≤ (p.val - 1) * a := Nat.mul_le_mul_left _ (by omega)
      _ ≤ k := hb
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _
    (fun i => x - (primeUnitIndex p i : ℤ)) hsubset)
  rw [Finset.prod_image (fun i _ j _ hij => hinj hij)]
  have hprod : (∏ j ∈ range a, (x - (primeUnitIndex p (f j) : ℤ))) =
      (p.val : ℤ) ^ a * (descPochhammer ℤ a).eval t := by
    rw [descPochhammer_eval_eq_prod_range, Finset.pow_eq_prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    dsimp [f]
    rw [primeUnitIndex_block p r j hr, hxEq]
    push_cast
    ring
  -- The selected factors give p^a times a signed falling factorial.
  rw [hprod, ← signedBinomialFactorial, maskPrimeWeight_eq, pow_add]
  exact mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_left
    (by
      exact_mod_cast (p.prop.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero a)).2 le_rfl)
    _)

theorem maskExtremalIntegral (p : Nat.Primes) (k : ℕ) (x : ℤ)
    (hx : ¬ (p.val : ℤ) ∣ x) :
    ∃ z : ℤ, (maskExtremalPolynomial p k).eval (x : ℝ) = (z : ℝ) := by
  obtain ⟨z, hz⟩ := mask_product_dvd p k x hx
  refine ⟨z, ?_⟩
  have hcast := congrArg (fun n : ℤ => (n : ℝ)) hz
  push_cast at hcast
  simp only [maskExtremalPolynomial, MaskExtremalSpec.maskExtremalPolynomial,
    eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [hcast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)),
    one_mul]

private theorem orderOf_circle_exp_fraction (c d : ℕ) (hd : d ≠ 0)
    (hcd : c.Coprime d) :
    orderOf (Circle.exp (2 * Real.pi * ((c : ℝ) / d))) = d := by
  rw [← orderOf_injective Circle.coeHom (fun _ _ h => Subtype.ext h)]
  have h := Complex.isPrimitiveRoot_exp_of_coprime c d hd hcd
  have he : (Circle.exp (2 * Real.pi * ((c : ℝ) / d)) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((c : ℂ) / d)) := by
    simp only [Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    ring_nf
  exact (congrArg orderOf he).trans h.eq_orderOf.symm

theorem maskExtremalOrder (p : Nat.Primes) (k : ℕ) :
    (maskExtremalPolynomial p k).natDegree = k ∧
    IsPhasePolynomial k (maskExtremalPhase p k) ∧
    orderOf (leadingDifference k (maskExtremalPhase p k)) =
      p.val ^ (maskPrimeWeight p k - k.factorial.factorization p.val) := by
  let m := k.factorial.factorization p.val
  let e := maskPrimeWeight p k - m
  let c := ordCompl[p.val] k.factorial
  let F : ℝ[X] := ∏ i ∈ range k, (X - C (primeUnitIndex p i : ℝ))
  have hF : F.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hFk : F.natDegree = k := by
    dsimp [F]
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  have hFc : F.coeff k = 1 := by rw [← hFk]; exact hF
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hR : (maskExtremalPolynomial p k).natDegree = k := by
    change (C _ * F).natDegree = k
    rw [natDegree_C_mul (inv_ne_zero (pow_ne_zero _ hp)), hFk]
  let P := C (2 * Real.pi) * maskExtremalPolynomial p k
  have hP : P.natDegree ≤ k := (natDegree_C_mul_le _ _).trans hR.le
  obtain ⟨_, hphase, htop⟩ := realPolynomialPhase k P hP
  have heval : (fun x : ℤ => Circle.exp (P.eval (x : ℝ))) = maskExtremalPhase p k := by
    funext x
    simp [P, maskExtremalPhase, MaskExtremalSpec.maskExtremalPhase]
  rw [heval] at hphase htop
  refine ⟨hR, hphase, ?_⟩
  have hc : (p.val : ℝ) ^ m * (c : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self k.factorial p.val
  have he : m + e = maskPrimeWeight p k := Nat.add_sub_of_le
    (factorialFactorization_le_maskPrimeWeight p k)
  rw [htop, show P.coeff k = (2 * Real.pi) * ((p.val : ℝ) ^ maskPrimeWeight p k)⁻¹ by
    change (C _ * (C _ * F)).coeff k = _
    rw [coeff_C_mul, coeff_C_mul, hFc, mul_one]]
  rw [← hc, ← he, pow_add]
  convert orderOf_circle_exp_fraction c (p.val ^ e) (pow_ne_zero _ p.prop.ne_zero)
    (Nat.coprime_ordCompl p.prop (Nat.factorial_ne_zero k) |>.symm.pow_right e) using 3
  push_cast
  field_simp

theorem maskExtremalLive (B : Set Nat.Primes) (k : ℕ) (q : ℕ+) (p : Nat.Primes)
    (hp : p.val ∣ (liveModulus B k q : ℕ)) (x : ℤ)
    (hx : (x : ZMod (liveModulus B k q : ℕ)) ∈
      liveResidues B k q) :
    maskExtremalPhase p k x = 1 := by
  let : Fact p.val.Prime := ⟨p.prop⟩
  have hu : IsUnit (x : ZMod p.val) := by
    simpa using (show IsUnit (x : ZMod (liveModulus B k q : ℕ)) from hx).map
      (ZMod.castHom hp (ZMod p.val))
  have hnd : ¬ (p.val : ℤ) ∣ x := fun hd =>
    hu.ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd)
  obtain ⟨z, hz⟩ := maskExtremalIntegral p k x hnd
  change Circle.exp (2 * Real.pi * (maskExtremalPolynomial p k).eval (x : ℝ)) = 1
  rw [hz, Circle.exp_eq_one]
  exact ⟨z, mul_comm _ _⟩

end

end ComplexShiftLimits
