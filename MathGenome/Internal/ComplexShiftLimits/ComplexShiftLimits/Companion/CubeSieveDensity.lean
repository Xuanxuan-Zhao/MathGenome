import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeSieveDensity
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SieveWeights
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open Finset
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position)
open LocalUniformity.SieveWeightSpec

namespace ComplexShiftLimits.Companion.CubeSieveDensity

open CubeSieveDensitySpec

open private residueProduct residueDensity_eq rowLinear rowLinear_add
  row_surjective row_pair_surjective uniform_fiber bonferroni
  residue_expect_error box_expect_error from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SieveWeights

noncomputable section

def vertexProduct : productType := productValue
def residueProbability : residueType := residueValue
def density : densityType := densityValue
def cutoff : cutoffType := cutoffValue
def moduli : moduliType := moduliValue
def truncatedSum : truncatedType := truncatedValue
def boxCount : boxCountType := boxCountValue

private theorem row_position {R : Type*} [Ring R] (s : ℕ)
    (i : Fin (Fintype.card (CubeVertex s))) (z : Fin (s + 1) → R) :
    (∑ j, (rows s i j : R) * z j) =
      position (z 0) (Fin.tail z) ((Fintype.equivFin (CubeVertex s)).symm i) := by
  rw [Fin.sum_univ_succ]
  simp only [rows, Fin.cases_zero, Fin.cases_succ, Int.cast_one, one_mul, apply_ite Int.cast,
    Int.cast_zero, ite_mul, zero_mul, position, Fin.tail]
  rw [← Finset.sum_filter]
  simp

private theorem residueProduct_eq (s a : ℕ) (z : Fin (s + 1) → ZMod a) :
    residueProduct (rows s) 0 a z =
      ∏ ω : CubeVertex s, position (z 0) (Fin.tail z) ω := by
  unfold residueProduct
  refine Fintype.prod_equiv (Fintype.equivFin (CubeVertex s)).symm _ _ fun i => ?_
  simpa using row_position s i z

theorem residue_formula : residueFormulaStatement := by
  classical
  intro s a ha
  unfold residueValue
  rw [residueDensity_eq]
  apply Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => ZMod a)).symm
  intro z
  rw [residueProduct_eq]
  rfl

theorem prime_bounds : primeBoundsStatement := by
  classical
  intro s q hq
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let L (i : Fin (Fintype.card (CubeVertex s))) := rowLinear (rows s) q i
  let event (i : Fin (Fintype.card (CubeVertex s))) (z : Fin (s + 1) → ZMod q) := L i z = 0
  have hsingle (i : Fin (Fintype.card (CubeVertex s))) :
      (𝔼 z, (if event i z then (1 : ℝ) else 0)) = (q : ℝ)⁻¹ := by
    have hsurj := row_surjective (rows s) i (0 : Fin (s + 1)) (q := q) (by simp [rows])
    simpa [event, L, ZMod.card] using
      uniform_fiber (L i) (L i) hsurj (rowLinear_add (rows s) q i) 0
  have hpair (i k : Fin (Fintype.card (CubeVertex s))) (hik : i ≠ k) :
      (𝔼 z, (if event i z ∧ event k z then (1 : ℝ) else 0)) = ((q : ℝ)^2)⁻¹ := by
    let e := (Fintype.equivFin (CubeVertex s)).symm
    have hdiff : ∃ l : Fin s, ¬ (l ∈ e i ↔ l ∈ e k) := by
      by_contra! h
      exact hik (e.injective (Finset.ext h))
    obtain ⟨l, hl⟩ := hdiff
    have hminor :
        (rows s i 0 : ZMod q) * rows s k l.succ -
          (rows s i l.succ : ZMod q) * rows s k 0 ≠ 0 := by
      change ¬ _ = 0
      simp only [rows, Fin.cases_zero, Fin.cases_succ, Int.cast_one, one_mul, mul_one]
      change (↑(if l ∈ e k then (1 : ℤ) else 0) -
          ↑(if l ∈ e i then (1 : ℤ) else 0) : ZMod q) ≠ 0
      split_ifs <;> simp_all
    have hsurj := row_pair_surjective (rows s) i k 0 l.succ hminor
    have hu := uniform_fiber (fun z => (L i z, L k z)) _ hsurj
      (fun z w => Prod.ext (rowLinear_add (rows s) q i z w)
        (rowLinear_add (rows s) q k z w)) (0, 0)
    simpa [event, Prod.mk.injEq, Fintype.card_prod, ZMod.card, pow_two] using hu
  let (z : Fin (s + 1) → ZMod q) : Decidable (∃ i, event i z) :=
    Fintype.decidableExistsFintype
  have hr : residueValue s q = 𝔼 z, (if ∃ i, event i z then (1 : ℝ) else 0) := by
    unfold residueValue
    rw [residueDensity_eq]
    apply Finset.expect_congr rfl
    intro z _
    simp [residueProduct, Finset.prod_eq_zero_iff, event, L, rowLinear]
  rw [hr]
  simpa [Fintype.card_fin, CubeVertex, Fintype.card_finset, div_eq_mul_inv] using
    bonferroni event _ _ hsingle hpair

theorem squarefree_density : squarefreeStatement := by
  intro s a ha
  unfold residueValue densityValue
  rw [LocalUniformity.SieveWeights.squarefreeDensity _ _ _ _ a ha]
  exact ArithmeticFunction.prodPrimeFactors_apply ha.ne_zero

theorem mem_moduli : moduliStatement := by
  intro s P a
  exact LocalUniformity.SieveWeights.mem_sieveDivisors_iff

private theorem shifted_residue_expect_error {S a : ℕ} (hS : 0 < S) (ha : 0 < a)
    [NeZero a] (b : ZMod a) (f : ZMod a → ℝ)
    (hlo : ∀ x, 0 ≤ f x) (hhi : ∀ x, f x ≤ 1) :
    |(𝔼 n : Fin S, f (b + (n.val : ZMod a))) - (𝔼 x : ZMod a, f x)| ≤ (a : ℝ) / S := by
  have he : (𝔼 x : ZMod a, f (b + x)) = (𝔼 x : ZMod a, f x) :=
    Fintype.expect_equiv (Equiv.addLeft b) _ _ (fun _ => rfl)
  simpa only [he] using
    residue_expect_error hS ha (fun x => f (b + x)) (fun _ => hlo _) (fun _ => hhi _)

private theorem rectangle_expect_error {P a : ℕ} (hP : 0 < P) (ha : 0 < a) [NeZero a]
    (s : ℕ) (b t : ZMod a) (f : ZMod a → (Fin s → ZMod a) → ℝ)
    (hlo : ∀ x h, 0 ≤ f x h) (hhi : ∀ x h, f x h ≤ 1) :
    |(𝔼 i : Fin P, 𝔼 h : Fin s → Fin (2 * P + 1),
      f (b + i.val) (fun j => t + (h j).val)) -
      (𝔼 x : ZMod a, 𝔼 h : Fin s → ZMod a, f x h)| ≤
        (a : ℝ) / P + (s : ℝ) * ((a : ℝ) / (2 * P + 1 : ℕ)) := by
  classical
  let step (h : Fin s → Fin (2 * P + 1)) (j : Fin s) : ZMod a := t + (h j).val
  let middle : ℝ := 𝔼 x : ZMod a, 𝔼 h, f x (step h)
  refine (abs_sub_le _ middle _).trans (add_le_add ?_ ?_)
  · change |(𝔼 i : Fin P, 𝔼 h, f (b + i.val) (step h)) - middle| ≤ _
    unfold middle
    rw [Finset.expect_comm (s := (Finset.univ : Finset (Fin P))),
      Finset.expect_comm (s := (Finset.univ : Finset (ZMod a))), ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans ?_
    rw [← Fintype.expect_const (ι := Fin s → Fin (2 * P + 1)) ((a : ℝ) / P)]
    exact Finset.expect_le_expect fun h _ =>
      shifted_residue_expect_error hP ha b (fun x => f x (step h))
        (fun _ => hlo _ _) (fun _ => hhi _ _)
  · unfold middle
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans ?_
    rw [← Fintype.expect_const (ι := ZMod a) ((s : ℝ) * ((a : ℝ) / (2 * P + 1 : ℕ)))]
    apply Finset.expect_le_expect
    intro x _
    have he : (𝔼 h : Fin s → ZMod a, f x (fun j => t + h j)) =
        𝔼 h : Fin s → ZMod a, f x h :=
      Fintype.expect_equiv (Equiv.piCongrRight fun _ : Fin s => Equiv.addLeft t) _ _
        (fun _ => rfl)
    simpa only [he, step] using box_expect_error (S := 2 * P + 1) (by omega) ha s
      (fun h => f x (fun j => t + h j)) (fun _ => hlo _ _) (fun _ => hhi _ _)

private theorem normalized_box {s P a : ℕ} (hP : 0 < P) (ha : 0 < a) :
    |(boxCountValue s P a : ℝ) / ((P : ℝ) * (2 * (P : ℝ) + 1)^s) -
      residueValue s a| ≤ ((s : ℝ) + 1) * ((a : ℝ) / P) := by
  classical
  let : NeZero a := ⟨ha.ne'⟩
  let f (x : ZMod a) (h : Fin s → ZMod a) : ℝ :=
    if (∏ ω : CubeVertex s, position x h ω) = 0 then 1 else 0
  have hres : residueValue s a = 𝔼 x : ZMod a, 𝔼 h : Fin s → ZMod a, f x h := by
    rw [residue_formula s a]
    change (𝔼 c : ZMod a × (Fin s → ZMod a), f c.1 c.2) = _
    simpa only [Finset.univ_product_univ] using
      Finset.expect_product' (Finset.univ : Finset (ZMod a))
        (Finset.univ : Finset (Fin s → ZMod a)) f
  have hcount :
      (boxCountValue s P a : ℝ) / ((P : ℝ) * (2 * (P : ℝ) + 1)^s) =
      𝔼 i : Fin P, 𝔼 h : Fin s → Fin (2 * P + 1),
        f ((P : ZMod a) + 1 + i.val) (fun j => -(P : ZMod a) + (h j).val) := by
    rw [← Finset.expect_product', Finset.univ_product_univ]
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fun, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    congr 1
    unfold boxCountValue
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    rintro ⟨i, h⟩ _
    simp only [f]
    have hd : ((productValue s ((P : ℤ) + 1 + i.val)
        (fun j => ((h j).val : ℤ) - (P : ℤ)) : ℤ) : ZMod a) =
        ∏ ω : CubeVertex s, position ((P : ZMod a) + 1 + i.val)
          (fun j => -(P : ZMod a) + (h j).val) ω := by
      simp only [productValue, Int.cast_prod, position, Int.cast_add, Int.cast_sum,
        Int.cast_neg, Int.cast_one, Int.cast_natCast, sub_eq_add_neg, add_comm]
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, hd, Nat.cast_one]
  rw [hres, hcount]
  refine (rectangle_expect_error hP ha s ((P : ZMod a) + 1) (-(P : ZMod a)) f
    (fun _ _ => by unfold f; split_ifs <;> norm_num)
    (fun _ _ => by unfold f; split_ifs <;> norm_num)).trans ?_
  rw [add_mul, one_mul, add_comm]
  apply add_le_add_left
  gcongr
  exact_mod_cast (show P ≤ 2 * P + 1 by omega)

theorem box_estimate : boxEstimateStatement := by
  intro s
  refine ⟨((s : ℝ) + 1) * 3^s, by positivity, ?_⟩
  intro P a hP ha
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  let V : ℝ := (P : ℝ) * (2 * (P : ℝ) + 1)^s
  have hV : 0 < V := by dsimp [V]; positivity
  have herr := normalized_box (s := s) hP (Nat.pos_of_ne_zero ha.ne_zero)
  rw [← squarefree_density s a ha]
  change |(boxCountValue s P a : ℝ) - V * residueValue s a| ≤ _
  have hfactor : (boxCountValue s P a : ℝ) - V * residueValue s a =
      V * ((boxCountValue s P a : ℝ) / V - residueValue s a) := by
    rw [mul_sub, mul_div_cancel₀ _ hV.ne']
  rw [hfactor, abs_mul, abs_of_pos hV]
  calc
    V * |(boxCountValue s P a : ℝ) / V - residueValue s a| ≤
        V * (((s : ℝ) + 1) * ((a : ℝ) / P)) := mul_le_mul_of_nonneg_left herr hV.le
    _ = ((s : ℝ) + 1) * (2 * (P : ℝ) + 1)^s * a := by
      dsimp [V]
      field_simp
    _ ≤ ((s : ℝ) + 1) * (3 * (P : ℝ))^s * a := by
      have hp1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
      gcongr
      linarith
    _ = ((s : ℝ) + 1) * 3^s * (P : ℝ)^s * a := by rw [mul_pow]; ring

end

end ComplexShiftLimits.Companion.CubeSieveDensity
