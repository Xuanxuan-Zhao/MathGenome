import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinAction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.DiagonalSigns
import Mathlib.Tactic.FinCases

/-! # Diagonal sign lifts in the Euclidean spin group -/

noncomputable section

open scoped BigOperators InnerProductSpace

open private wordUnit wordUnit_val from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinAction

open private vector_injective from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Arithmetic.RealDefiniteSpin

namespace Geo0702.Spin

open DiagonalSignsSpec

abbrev diagonalSignMonomial : MonomialType := @monomial

private abbrev basisVector {n : ℕ} (i : Fin n) : V n :=
  EuclideanSpace.basisFun (Fin n) ℝ i

private abbrev generator {n : ℕ} (i : Fin n) : Cl n := ι n (basisVector i)

private theorem basis_norm {n : ℕ} (i : Fin n) : ‖basisVector i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one i

private theorem generator_square {n : ℕ} (i : Fin n) :
    generator i * generator i = -1 := by
  rw [ι_square, real_inner_self_eq_norm_sq, basis_norm]
  simp

private theorem generator_swap {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    generator i * generator j = -(generator j * generator i) := by
  apply eq_neg_of_add_eq_zero_left
  rw [ι_anticommutator, (orthonormal_iff_ite.mp
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j, ite_eq_right h, mul_zero, map_zero]

private def bitSign (a : ZMod 2) : ℝ := (-1) ^ a.val

private theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

@[simp] private theorem bitSign_zero : bitSign 0 = 1 := by simp [bitSign]

@[simp] private theorem bitSign_one : bitSign 1 = -1 := by
  simp [bitSign, ZMod.val_one]

private theorem bitSign_add (a b : ZMod 2) :
    bitSign (a + b) = bitSign a * bitSign b := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp [h]

section OrderedWord

variable {A : Type*} [Ring A] [Algebra ℝ A]

private def orderedWord {m : ℕ} (g : Fin m → A) (a : SignVector m) : A :=
  ((List.finRange m).map fun i => g i ^ (a i).val).prod

omit [Algebra ℝ A] in
private theorem orderedWord_succ {m : ℕ} (g : Fin (m + 1) → A) (a : SignVector (m + 1)) :
    orderedWord g a =
      g 0 ^ (a 0).val * orderedWord (fun i => g i.succ) (fun i => a i.succ) := by
  simp only [orderedWord, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
    Function.comp_def]

private theorem orderedWord_slide {m : ℕ} (g : Fin m → A) (a c : SignVector m) (x : A)
    (h : ∀ i, g i * x = bitSign (c i) • (x * g i)) :
    orderedWord g a * x = bitSign (∑ i, a i * c i) • (x * orderedWord g a) := by
  induction m with
  | zero => simp [orderedWord]
  | succ m ih =>
    rw [orderedWord_succ, mul_assoc, ih _ _ _ (fun i => h i.succ), Fin.sum_univ_succ]
    rw [Algebra.mul_smul_comm, bitSign_add, ← smul_smul, ← mul_assoc]
    rcases bit_cases (a 0) with ha | ha
    · simp [ha]
    · simp only [ha, ZMod.val_one, pow_one, one_mul]
      rw [h 0, Algebra.smul_mul_assoc, mul_assoc, smul_smul, mul_comm, smul_smul]

private theorem bit_power_mul (x : A) (hx : x * x = -1) (a b : ZMod 2) :
    x ^ a.val * x ^ b.val = bitSign (a * b) • x ^ (a + b).val := by
  rcases bit_cases a with rfl | rfl
  · simp
  rcases bit_cases b with rfl | rfl
  · simp [ZMod.val_one]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  simp [ZMod.val_one, h, hx]

private def lowerExponent {m : ℕ} (a b : SignVector m) : ZMod 2 :=
  ∑ i, ∑ j, if j ≤ i then a i * b j else 0

private theorem lowerExponent_succ {m : ℕ} (a b : SignVector (m + 1)) :
    lowerExponent a b =
      a 0 * b 0 + ((∑ i : Fin m, a i.succ) * b 0 +
        lowerExponent (fun i => a i.succ) (fun i => b i.succ)) := by
  unfold lowerExponent
  rw [Fin.sum_univ_succ]
  have head : (∑ j : Fin (m + 1), if j ≤ 0 then a 0 * b j else 0) = a 0 * b 0 := by
    rw [Fin.sum_univ_succ]
    simp
  have row (i : Fin m) :
      (∑ j : Fin (m + 1), if j ≤ i.succ then a i.succ * b j else 0) =
        a i.succ * b 0 + ∑ j : Fin m, if j ≤ i then a i.succ * b j.succ else 0 := by
    rw [Fin.sum_univ_succ]
    simp
  simp_rw [head, row, Finset.sum_add_distrib, Finset.sum_mul]

private theorem orderedWord_mul {m : ℕ} (g : Fin m → A)
    (hs : ∀ i, g i * g i = -1) (hc : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (a b : SignVector m) :
    orderedWord g a * orderedWord g b =
      bitSign (lowerExponent a b) • orderedWord g (a + b) := by
  induction m with
  | zero => simp [orderedWord, lowerExponent]
  | succ m ih =>
    let tail (a : SignVector (m + 1)) : SignVector m := fun i => a i.succ
    let G (i : Fin m) := g i.succ
    have hslide :
        orderedWord G (tail a) * g 0 ^ (b 0).val =
          bitSign ((∑ i : Fin m, a i.succ) * b 0) • (g 0 ^ (b 0).val * orderedWord G (tail a)) := by
      rw [Finset.sum_mul]
      apply orderedWord_slide G (tail a) (fun _ => b 0)
      intro i
      rcases bit_cases (b 0) with hb | hb
      · simp [hb]
      · simpa [hb, ZMod.val_one] using hc i.succ 0 (Fin.succ_ne_zero i)
    have htail := ih G (fun i => hs i.succ)
      (fun i j hij => hc _ _ (fun h => hij (Fin.succ_injective _ h))) (tail a) (tail b)
    simp only [orderedWord_succ, lowerExponent_succ, Pi.add_apply]
    change
      (g 0 ^ (a 0).val * orderedWord G (tail a)) *
        (g 0 ^ (b 0).val * orderedWord G (tail b)) =
      bitSign (a 0 * b 0 + ((∑ i : Fin m, a i.succ) * b 0 + lowerExponent (tail a) (tail b))) •
        (g 0 ^ (a 0 + b 0).val * orderedWord G (tail a + tail b))
    rw [← mul_assoc _ (g 0 ^ (b 0).val), mul_assoc (g 0 ^ (a 0).val), hslide,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← mul_assoc (g 0 ^ (a 0).val),
      bit_power_mul _ (hs 0), Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      mul_assoc _ (orderedWord G (tail a)), htail, Algebra.mul_smul_comm]
    simp only [smul_smul, bitSign_add]
    congr 1
    ring

end OrderedWord

private theorem length_selected {m : ℕ} (a : SignVector m) :
    (((List.finRange m).filter fun i => decide (a i = 1)).length : ZMod 2) = ∑ i, a i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, Fin.sum_univ_succ]
    have h := ih (fun i => a i.succ)
    rcases bit_cases (a 0) with ha | ha <;>
      simp [List.filter_map, Function.comp_def, ha, h, add_comm]

private theorem selected_product {n : ℕ} (a : SignVector n) (indices : List (Fin n)) :
    ((indices.filter fun i => decide (a i = 1)).map generator).prod =
      (indices.map fun i => generator i ^ (a i).val).prod := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    rcases bit_cases (a i) with hi | hi <;> simp [hi, ZMod.val_one, ih]

theorem diagonalSignMonomial_mem_spin : MonomialMemSpin := by
  intro n _ a ha
  let l : List {u : V n // ‖u‖ = 1} := ((List.finRange n).filter fun i => decide (a i = 1)).map
    fun i => ⟨basisVector i, basis_norm i⟩
  have he : Even l.length := ZMod.natCast_eq_zero_iff_even.mp (by
    simpa only [l, List.length_map, length_selected, EvenWeight] using ha)
  let u := wordUnit l
  have hu : (u : Cl n) = SpinActionSpec.wordValue l := wordUnit_val l
  refine ⟨⟨u, (mem_spin_iff_even_word n u).mpr ⟨l, he, hu⟩⟩, ?_⟩
  refine hu.trans ?_
  simpa only [SpinActionSpec.wordValue, l, List.map_map, Function.comp_def, monomial]
    using selected_product a (List.finRange n)

private theorem offDiagonalSum {n : ℕ} (a : SignVector n) (ha : EvenWeight a) (i : Fin n) :
    (∑ j, a j * (if j = i then 0 else 1)) = a i := by
  have hsplit :
      (∑ j, a j * (if j = i then 0 else 1)) + (∑ j, if j = i then a j else 0) = ∑ j, a j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [h]
  have hdiag : (∑ j, if j = i then a j else 0) = a i := by simp
  rw [hdiag, ha] at hsplit
  rw [← ZMod.neg_eq_self_mod_two (a i)]
  exact eq_neg_of_add_eq_zero_left hsplit

theorem diagonalSignMonomial_action : MonomialDiagonalAction := by
  intro n hn a ha s hs i
  let e := basisVector i
  let x := generator i
  have hslide := orderedWord_slide generator a (fun j => if j = i then 0 else 1) x
    (by
      intro j
      by_cases h : j = i
      · simp [h, x]
      · simpa [h] using generator_swap h)
  rw [offDiagonalSum a ha i] at hslide
  have hact := q_conjugation n hn s e
  change ι n ((q n hn s).1 e) = (s.1 : Cl n) * x * ↑s.1⁻¹ at hact
  have hval : (s.1 : Cl n) = orderedWord generator a := hs
  rw [hval, hslide, ← hval, Algebra.smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one] at hact
  apply vector_injective (quadraticForm n)
  change ι n ((q n hn s).1 e) = ι n (bitSign (a i) • e)
  rw [map_smul]
  exact hact

private theorem lower_eq_upper {n : ℕ} (a b : SignVector n) (ha : EvenWeight a) :
    lowerExponent a b = ∑ i, ∑ j, if i < j then a i * b j else 0 := by
  let upper := ∑ i, ∑ j, if i < j then a i * b j else 0
  have hsplit : lowerExponent a b + upper = (∑ i, a i) * (∑ j, b j) := by
    unfold lowerExponent upper
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j <;> simp [h, not_le.mpr, le_of_not_gt]
  rw [ha, zero_mul] at hsplit
  exact (eq_neg_of_add_eq_zero_left hsplit).trans (ZMod.neg_eq_self_mod_two _)

theorem diagonalSignMonomial_mul : MonomialMul := by
  intro n _ a b ha _
  change orderedWord generator a * orderedWord generator b =
    bitSign (∑ i, ∑ j, if i < j then a i * b j else 0) • orderedWord generator (a + b)
  rw [orderedWord_mul generator generator_square (fun _ _ => generator_swap), lower_eq_upper a b ha]

end Geo0702.Spin
