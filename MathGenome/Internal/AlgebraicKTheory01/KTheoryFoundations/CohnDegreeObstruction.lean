import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ElementaryGroups
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.CohnDegreeObstruction
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The degree obstruction for the first row of the Cohn matrix. -/

noncomputable section

namespace KTheoryFoundations

open MvPolynomial

universe u

namespace CohnDegreeObstruction

variable {k : Type u} [Field k]

local notation "P" => MvPolynomial (Fin 2) k

/-- Rows built from constant rows by upper shears that create a new dominating
degree, with arbitrary constant linear combinations allowed after each shear. -/
private inductive ReducedRow : P → P → Prop
  | constant (a b : k) : ReducedRow (C a) (C b)
  | grow {p q : P} (row : ReducedRow p q) (f : P)
      (growth : p.totalDegree < (q + f * p).totalDegree) (a b c d : k) :
      ReducedRow (C a * p + C c * (q + f * p)) (C b * p + C d * (q + f * p))

private theorem ReducedRow.mix {p q : P} (h : ReducedRow p q) (a b c d : k) :
    ReducedRow (C a * p + C c * q) (C b * p + C d * q) := by
  cases h with
  | constant x y =>
    simpa only [map_add, map_mul] using ReducedRow.constant (a * x + c * y) (b * x + d * y)
  | @grow p q row f growth x y z w =>
    convert ReducedRow.grow row f growth (a * x + c * y) (b * x + d * y)
      (a * z + c * w) (b * z + d * w) using 1 <;>
      simp only [map_add, map_mul] <;> ring

private theorem degree_C_mul_le (a : k) (p : P) :
    (C a * p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_mul (C a) p

private theorem degree_C_mul_eq {a : k} (ha : a ≠ 0) (p : P) :
    (C a * p).totalDegree = p.totalDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [totalDegree_mul_of_isDomain (fun h => ha (C_eq_zero.mp h)) hp, totalDegree_C, zero_add]

private theorem degree_mix_le {p q : P} (h : p.totalDegree ≤ q.totalDegree) (a c : k) :
    (C a * p + C c * q).totalDegree ≤ q.totalDegree :=
  (totalDegree_add _ _).trans
    (max_le ((degree_C_mul_le a p).trans h) (degree_C_mul_le c q))

private theorem degree_mix_eq {p q : P} (h : p.totalDegree < q.totalDegree)
    (a : k) {c : k} (hc : c ≠ 0) :
    (C a * p + C c * q).totalDegree = q.totalDegree := by
  rw [totalDegree_add_eq_right_of_totalDegree_lt, degree_C_mul_eq hc]
  rw [degree_C_mul_eq hc]
  exact (degree_C_mul_le a p).trans_lt h

private theorem ReducedRow.shear_of_degree_le {p q f : P} (row : ReducedRow p q)
    (hp : p ≠ 0) (hf : 0 < f.totalDegree) (hle : q.totalDegree ≤ p.totalDegree) :
    ReducedRow p (q + f * p) := by
  have hf0 : f ≠ 0 := fun h => by simp [h] at hf
  have hmul : p.totalDegree < (f * p).totalDegree := by
    rw [totalDegree_mul_of_isDomain hf0 hp]
    omega
  have hgrowth : p.totalDegree < (q + f * p).totalDegree := by
    rwa [totalDegree_add_eq_right_of_totalDegree_lt (hle.trans_lt hmul)]
  simpa using ReducedRow.grow row f hgrowth 1 0 0 1

private theorem ReducedRow.upper {p q : P} (row : ReducedRow p q) (g : P) :
    ReducedRow p (q + g * p) := by
  by_cases hgc : g.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C.mp hgc]
    simpa [add_comm] using row.mix 1 (g.coeff 0) 0 1
  have hg : 0 < g.totalDegree := Nat.pos_of_ne_zero hgc
  clear hgc
  induction row generalizing g with
  | constant a b =>
    by_cases ha : a = 0
    · subst a
      simpa using ReducedRow.constant (k := k) 0 b
    · exact (ReducedRow.constant a b).shear_of_degree_le
        (fun h => ha (C_eq_zero.mp h)) hg (by simp)
  | @grow p q row f growth a b c d ih =>
    by_cases hc : c = 0
    · subst c
      by_cases hd : d = 0
      · subst d
        by_cases hp : C a * p = 0
        · simp [hp]
          simpa [hp] using ReducedRow.grow row f growth a b 0 0
        · have ha : a ≠ 0 := fun h => hp (by simp [h])
          have hle : (C b * p).totalDegree ≤ (C a * p).totalDegree := by
            rw [degree_C_mul_eq ha]
            exact degree_C_mul_le b p
          have newRow : ReducedRow (C a * p) (C b * p) := by
            simpa using ReducedRow.grow row f growth a b 0 0
          simpa using newRow.shear_of_degree_le hp hg hle
      · -- Absorb the new shear across the upper triangular constant matrix.
        let f' := f + C (a / d) * g
        have hca : C d * (C (a / d) : P) = C a := by
          rw [← map_mul, div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hd, mul_one]
        have newRow : ReducedRow p (q + f' * p) := by
          by_cases hf' : f'.totalDegree = 0
          · rw [totalDegree_eq_zero_iff_eq_C.mp hf']
            simpa [add_comm] using row.mix 1 (f'.coeff 0) 0 1
          · exact ih f' (Nat.pos_of_ne_zero hf')
        convert newRow.mix a b 0 d using 1 <;> simp only [map_zero, zero_mul, add_zero]
        dsimp [f']
        linear_combination -(g * p) * hca
    · have hdegree := degree_mix_eq growth a hc
      have hp : C a * p + C c * (q + f * p) ≠ 0 := by
        intro hp
        rw [hp, totalDegree_zero] at hdegree
        omega
      apply (ReducedRow.grow row f growth a b c d).shear_of_degree_le hp hg
      rw [hdegree]
      exact degree_mix_le growth.le b d

private theorem ReducedRow.swap {p q : P} (row : ReducedRow p q) : ReducedRow q p := by
  simpa using row.mix 0 1 1 0

private theorem reducedRow_mul_transvection (A : FiniteGL P 2)
    (row : ReducedRow (A.val 0 0) (A.val 0 1)) (i j : Fin 2) (hij : i ≠ j) (f : P) :
    ReducedRow ((A * finiteTransvection i j hij f).val 0 0)
      ((A * finiteTransvection i j hij f).val 0 1) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, add_comm, mul_comm] using row.upper f
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, add_comm, mul_comm] using (row.swap.upper f).swap
  · exact (hij rfl).elim

private theorem reducedRow_of_elementary (A : FiniteGL P 2)
    (hA : A ∈ FiniteElementarySubgroup P 2) : ReducedRow (A.val 0 0) (A.val 0 1) := by
  change A ∈ Subgroup.closure
    {B | ∃ (i j : Fin 2) (hij : i ≠ j) (f : P), finiteTransvection i j hij f = B} at hA
  refine Subgroup.closure_induction_right
    (p := fun B _ => ReducedRow (B.val 0 0) (B.val 0 1)) ?_ ?_ ?_ hA
  · simpa [Matrix.one_apply] using ReducedRow.constant (k := k) 1 0
  · rintro B _ _ ⟨i, j, hij, f, rfl⟩ row
    exact reducedRow_mul_transvection B row i j hij f
  · rintro B _ _ ⟨i, j, hij, f, rfl⟩ row
    rw [finiteTransvection_inv]
    exact reducedRow_mul_transvection B row i j hij (-f)

private theorem top_component_ne_zero {p : P} (h : 0 < p.totalDegree) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  have hp : p ≠ 0 := fun hp => by simp [hp] at h
  obtain ⟨m, hm, hdegree⟩ :=
    p.support.exists_mem_eq_sup (by simpa using hp) (fun m => m.degree)
  change p.totalDegree = m.degree at hdegree
  intro hz
  have hcoeff : (homogeneousComponent p.totalDegree p).coeff m = (0 : P).coeff m :=
    congrArg (fun w : P => w.coeff m) hz
  simp [coeff_homogeneousComponent, hdegree.symm] at hcoeff
  exact (mem_support_iff.mp hm) hcoeff

private theorem proportional_of_eq_C_mul {p q s : P} {a b : k} (hp : p ≠ 0) (hq : q ≠ 0)
    (ha : p = C a * s) (hb : q = C b * s) :
    ∃ c : k, c ≠ 0 ∧ p = C c * q := by
  have ha0 : a ≠ 0 := fun h => hp (by simp [ha, h])
  have hb0 : b ≠ 0 := fun h => hq (by simp [hb, h])
  refine ⟨a / b, div_ne_zero ha0 hb0, ?_⟩
  rw [ha, hb, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hb0]

private theorem ReducedRow.proportional {p q : P} (row : ReducedRow p q)
    (heq : p.totalDegree = q.totalDegree) (hpos : 0 < p.totalDegree) :
    ∃ c : k, c ≠ 0 ∧ homogeneousComponent p.totalDegree p =
      C c * homogeneousComponent p.totalDegree q := by
  have hp := top_component_ne_zero hpos
  have hq : homogeneousComponent p.totalDegree q ≠ 0 :=
    heq ▸ top_component_ne_zero (heq ▸ hpos)
  cases row with
  | constant a b => simp at hpos
  | @grow p q row f growth a b c d =>
    by_cases hc : c = 0
    · have hd : d = 0 := by
        by_contra hd
        have hright := degree_mix_eq growth b hd
        rw [hright, hc, map_zero, zero_mul, add_zero] at heq
        exact (not_le_of_gt growth) (heq ▸ degree_C_mul_le a p)
      simp only [hc, hd, map_zero, zero_mul, add_zero] at hp hq ⊢
      exact proportional_of_eq_C_mul hp hq
        (homogeneousComponent_C_mul _ _ _)
        (homogeneousComponent_C_mul _ _ _)
    · have hdegree := degree_mix_eq growth a hc
      rw [hdegree] at hp hq ⊢
      refine proportional_of_eq_C_mul hp hq (a := c) (b := d)
        (s := homogeneousComponent (q + f * p).totalDegree (q + f * p)) ?_ ?_
      · rw [map_add, homogeneousComponent_C_mul, homogeneousComponent_C_mul,
          homogeneousComponent_eq_zero _ _ growth, mul_zero, zero_add]
      · rw [map_add, homogeneousComponent_C_mul, homogeneousComponent_C_mul,
          homogeneousComponent_eq_zero _ _ growth, mul_zero, zero_add]

end CohnDegreeObstruction

open CohnDegreeObstruction

/-- The top parts of an elementary first row are proportional at equal positive degree. -/
theorem elementary_firstRow_leadingParts :
    Specs.CohnDegreeObstruction.ElementaryFirstRowLeadingParts.{u} := by
  intro k _ A hA heq hpos
  dsimp
  exact ⟨top_component_ne_zero hpos, by rw [heq]; exact top_component_ne_zero (heq ▸ hpos),
    (reducedRow_of_elementary A hA).proportional heq hpos⟩

/-- No element of the size-two elementary group has the Cohn first row. -/
theorem cohn_firstRow_not_elementary :
    Specs.CohnDegreeObstruction.CohnFirstRowNotElementary.{u} := by
  intro k _ h
  obtain ⟨A, hA, h₀, h₁⟩ := h
  let x : MvPolynomial (Fin 2) k := X 0
  let y : MvPolynomial (Fin 2) k := X 1
  have hxy : (x * y).totalDegree = 2 := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _)]
    simp
  have hsum : (1 + x * y).totalDegree = 2 := by
    rw [totalDegree_add_eq_right_of_totalDegree_lt, hxy]
    simp [hxy]
  have hpow : (x ^ 2).totalDegree = 2 := totalDegree_X_pow _ _
  have h₀deg : (A.val 0 0).totalDegree = 2 := h₀ ▸ hsum
  have h₁deg : (A.val 0 1).totalDegree = 2 := h₁ ▸ hpow
  obtain ⟨_, _, c, hc, hparts⟩ :=
    elementary_firstRow_leadingParts A hA (h₀deg.trans h₁deg.symm) (by simp [h₀deg])
  rw [h₀deg, h₀, h₁] at hparts
  change homogeneousComponent 2 (1 + x * y) = C c * homogeneousComponent 2 (x ^ 2) at hparts
  have hxy_hom : (x * y).IsHomogeneous 2 :=
    (isHomogeneous_X k (0 : Fin 2)).mul (isHomogeneous_X k 1)
  have hpow_hom : (x ^ 2).IsHomogeneous 2 := isHomogeneous_X_pow _ _
  rw [map_add, homogeneousComponent_eq_zero 2 (1 : MvPolynomial (Fin 2) k) (by simp), zero_add,
    homogeneousComponent_eq_self hxy_hom, homogeneousComponent_eq_self hpow_hom] at hparts
  let ev : MvPolynomial (Fin 2) k →+* k := eval (fun i => if i = 0 then 1 else 0)
  have hvalue := congrArg ev hparts
  exact hc (by simpa [ev, x, y] using hvalue.symm)

end KTheoryFoundations
