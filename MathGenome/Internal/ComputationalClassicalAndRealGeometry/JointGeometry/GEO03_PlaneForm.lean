import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PlaneForm
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PlaneCount
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_D01_03
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace JointGeometry.ProjectivePlane

open scoped BigOperators Matrix
open QuadraticMap

private abbrev diagonal (ι : Type*) [Fintype ι] (a : ℚ) :
    QuadraticForm ℚ (ι → ℚ) :=
  weightedSumSquares ℚ (fun _ : ι => a)

private abbrev square (a : ℚ) : QuadraticForm ℚ ℚ :=
  a • QuadraticMap.sq (R := ℚ) (A := ℚ)

private abbrev hyperbolic (a : ℚ) : QuadraticForm ℚ (ℚ × ℚ) :=
  (square a).prod (square (-a))

private theorem diagonal_apply {ι : Type*} [Fintype ι] (a : ℚ) (x : ι → ℚ) :
    diagonal ι a x = a * ∑ i, x i * x i := by
  simp [weightedSumSquares_apply, Finset.mul_sum, smul_eq_mul]

private theorem square_apply (a x : ℚ) : square a x = a * (x * x) := by
  simp [QuadraticMap.sq, smul_eq_mul]

private def diagonalReindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (a : ℚ) :
    (diagonal ι a).IsometryEquiv (diagonal κ a) where
  __ := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  map_app' x := by
    simp only [diagonal_apply]
    congr 1
    exact e.symm.sum_comp (fun i => x i * x i)

private def subtractSum {ι : Type*} [Fintype ι] : ((ι → ℚ) × ℚ) ≃ₗ[ℚ] ((ι → ℚ) × ℚ) where
  toFun z := (z.1, z.2 - ∑ i, z.1 i)
  invFun z := (z.1, z.2 + ∑ i, z.1 i)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp [Finset.sum_add_distrib, sub_add_sub_comm]
  map_smul' a x := by simp [smul_eq_mul, Finset.mul_sum, mul_sub]

private def shiftAndScale {ι : Type*} (q c : ℚ) (hc : c ≠ 0) :
    ((ι → ℚ) × ℚ) ≃ₗ[ℚ] ((ι → ℚ) × ℚ) where
  toFun z := (fun i => z.1 i + z.2 / q, c * z.2)
  invFun z := (fun i => z.1 i - (z.2 / c) / q, z.2 / c)
  left_inv z := by simp [mul_div_cancel_left₀, hc]
  right_inv z := by simp [mul_div_cancel₀, hc]
  map_add' x y := by
    apply Prod.ext
    · funext i
      simp [add_div, add_add_add_comm]
    · simp [mul_add]
  map_smul' a x := by
    apply Prod.ext
    · funext i
      simp [smul_eq_mul, mul_add, mul_div_assoc]
    · simp [smul_eq_mul, mul_left_comm]

private theorem completed_forms {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ℚ) (hq : 0 < q) (hv : q + Fintype.card ι = (q + 1)^2)
    (e : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ))
    (he : ∀ x, diagonal κ 1 (e x) = diagonal ι q x + (∑ i, x i)^2) :
    ((diagonal κ 1).prod (square (-1))).Equivalent
      ((diagonal ι q).prod (square (-q))) := by
  let l := (subtractSum (ι := ι)).trans (e.prodCongr (LinearEquiv.refl ℚ ℚ))
  let r := shiftAndScale (ι := ι) q ((q + 1) / q) <|
    div_ne_zero (by linarith) hq.ne'
  refine ⟨{ __ := l.symm.trans r, map_app' := ?_ }⟩
  intro z
  let w := l.symm z
  change ((diagonal ι q).prod (square (-q))) (r w) =
    ((diagonal κ 1).prod (square (-1))) z
  rw [← l.apply_symm_apply z]
  change ((diagonal ι q).prod (square (-q))) (r w) =
    ((diagonal κ 1).prod (square (-1))) (l w)
  simp only [prod_apply, square_apply, diagonal_apply (ι := ι)]
  change q * (∑ i, (w.1 i + w.2 / q) * (w.1 i + w.2 / q)) +
    -q * (((q + 1) / q * w.2) * ((q + 1) / q * w.2)) =
    diagonal κ 1 (e w.1) + -1 * ((w.2 - ∑ i, w.1 i) * (w.2 - ∑ i, w.1 i))
  rw [he, diagonal_apply]
  have hsum : ∀ (x : ι → ℚ) (t : ℚ),
      (∑ i, (x i + t) * (x i + t)) =
      (∑ i, x i * x i) + (∑ i, x i) * t + t * (∑ i, x i) +
        (Fintype.card ι : ℚ) * (t * t) := by
    intro x t
    simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  have hcard : (Fintype.card ι : ℚ) = (q + 1)^2 - q := by linarith only [hv]
  rw [hcard]
  field_simp [hq.ne']
  ring

private theorem diagonal_nondegenerate {ι : Type*} [Fintype ι] (a : ℚ) (ha : a ≠ 0) :
    (diagonal ι a).Nondegenerate := by
  classical
  rw [nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
  ext x
  simp [Pi.mem_spanSubset_iff, ha, funext_iff]

private theorem hyperbolic_nondegenerate : (hyperbolic 1).Nondegenerate := by
  rw [nondegenerate_iff_radical_eq_bot]
  ext x
  rw [mem_radical_iff', Submodule.mem_bot]
  constructor
  · rintro ⟨hx, h⟩
    have h₁ := h (1, 0)
    have h₂ := h (0, 1)
    simp only [prod_apply, square_apply, Prod.fst_add, Prod.snd_add] at hx h₁ h₂
    exact Prod.ext (by change x.1 = 0; linarith only [hx, h₁])
      (by change x.2 = 0; linarith only [hx, h₂])
  · rintro rfl
    simp

private def hyperbolicScale (q : ℚ) (hq : q ≠ 0) :
    (hyperbolic q).IsometryEquiv (hyperbolic 1) where
  toFun z := ((q * (z.1 + z.2) + (z.1 - z.2)) / 2,
              (q * (z.1 + z.2) - (z.1 - z.2)) / 2)
  invFun z := (((z.1 + z.2) / q + (z.1 - z.2)) / 2,
               ((z.1 + z.2) / q - (z.1 - z.2)) / 2)
  left_inv z := by apply Prod.ext <;> dsimp <;> field_simp [hq] <;> ring
  right_inv z := by apply Prod.ext <;> dsimp <;> field_simp [hq] <;> ring
  map_add' x y := by apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' a x := by
    apply Prod.ext <;> simp [smul_eq_mul] <;> ring
  map_app' z := by simp only [prod_apply, square_apply]; ring

private def splitFirst (n : ℕ) (a : ℚ) :
    ((diagonal (Fin (n + 1)) a).prod (square (-a))).IsometryEquiv
      ((diagonal (Fin n) a).prod (hyperbolic a)) where
  toFun z := (fun i => z.1 i.succ, (z.1 0, z.2))
  invFun z := (Fin.cons z.2.1 z.1, z.2.2)
  left_inv z := by
    apply Prod.ext
    · funext i
      exact Fin.cases rfl (fun _ => rfl) i
    · rfl
  right_inv z := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_app' z := by
    simp only [prod_apply, square_apply, diagonal_apply, Fin.sum_univ_succ]
    ring

private theorem incidence_norm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix ι κ ℚ) (q : ℚ)
    (h : A * A.transpose = q • (1 : Matrix ι ι ℚ) + Matrix.of (fun _ _ => 1))
    (x : ι → ℚ) :
    diagonal κ 1 (A.transpose *ᵥ x) = diagonal ι q x + (∑ i, x i)^2 := by
  have hconst : (Matrix.of (fun _ _ => (1 : ℚ)) : Matrix ι ι ℚ) *ᵥ x =
      fun _ => ∑ i, x i := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  have hdot : (A.transpose *ᵥ x) ⬝ᵥ (A.transpose *ᵥ x) =
      x ⬝ᵥ ((A * A.transpose) *ᵥ x) := by
    rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]
  simp only [h, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hconst,
    dotProduct_add, dotProduct_smul] at hdot
  simp only [diagonal_apply, one_mul]
  change (A.transpose *ᵥ x) ⬝ᵥ (A.transpose *ᵥ x) = _
  rw [hdot]
  simp [dotProduct, ← Finset.sum_mul, pow_two, smul_eq_mul]

/-- Removing the common hyperbolic plane from the two completed forms
gives a rational equivalence between the identity and the order-scaled form. -/
theorem reduced_incidence_form (P : ProjectivePlane) [Finite P.Point] [Finite P.Line]
    (q : ℕ) (h : P.HasOrder q) :
    (QuadraticMap.weightedSumSquares ℚ (fun _ : Fin (q ^ 2 + q) => (1 : ℚ))).Equivalent
      (QuadraticMap.weightedSumSquares ℚ (fun _ : Fin (q ^ 2 + q) => (q : ℚ))) := by
  classical
  let : Fintype P.Point := Fintype.ofFinite P.Point
  let : Fintype P.Line := Fintype.ofFinite P.Line
  let n := q ^ 2 + q
  obtain ⟨hpoint, hline⟩ := P.card_points_and_lines q h
  have hp : Fintype.card P.Point = n + 1 := by rwa [← Nat.card_eq_fintype_card]
  have hl : Fintype.card P.Line = n + 1 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨q', hq', ho⟩ := P.exists_order
  obtain ⟨_, _, _, _, hquad⟩ := P.exists_quadrangle
  let l := P.join hquad.1.1
  have horders := (h l).symm.trans (ho l)
  have hq : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hv : (q : ℚ) + Fintype.card P.Line = ((q : ℚ) + 1)^2 := by
    rw [hl]
    push_cast [n]
    ring
  let A := P.rationalIncidenceMatrix
  have hnorm := incidence_norm A (q : ℚ) (P.rationalIncidenceMatrix_mul_transpose q h)
  have hinj : Function.Injective A.transpose.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hnorm' := hnorm x
    change A.transpose *ᵥ x = 0 at hx
    rw [hx] at hnorm'
    simp only [map_zero, diagonal_apply] at hnorm'
    have hs : 0 ≤ ∑ i, x i * x i :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
    have hs0 : (∑ i, x i * x i) = 0 := by
      by_contra hne
      have hpos := mul_pos hq (lt_of_le_of_ne hs (Ne.symm hne))
      linarith only [hnorm', hpos, sq_nonneg (∑ i, x i)]
    funext i
    exact ((Finset.sum_mul_self_eq_zero_iff Finset.univ x).mp hs0) i (Finset.mem_univ i)
  have hrank : Module.finrank ℚ (P.Line → ℚ) = Module.finrank ℚ (P.Point → ℚ) := by
    simp only [Module.finrank_fintype_fun_eq_card, hp, hl]
  let e := LinearEquiv.ofInjectiveOfFinrankEq A.transpose.mulVecLin hinj hrank
  have he (x : P.Line → ℚ) :
      diagonal P.Point 1 (e x) = diagonal P.Line (q : ℚ) x + (∑ i, x i)^2 := by
    have hh := LinearEquiv.coe_ofInjectiveOfFinrankEq A.transpose.mulVecLin hinj hrank
    exact (congrArg (fun f : (P.Line → ℚ) →ₗ[ℚ] (P.Point → ℚ) =>
      diagonal P.Point 1 (f x)) hh).trans (hnorm x)
  obtain ⟨f⟩ := completed_forms (q : ℚ) hq hv e he
  let ep := diagonalReindex (Fintype.equivFinOfCardEq hp) 1
  let el := diagonalReindex (Fintype.equivFinOfCardEq hl) (q : ℚ)
  let f₁ := ep.prod (IsometryEquiv.refl (square (-1)))
  let f₂ := el.prod (IsometryEquiv.refl (square (-(q : ℚ))))
  let g := (splitFirst n 1).symm.trans (f₁.symm.trans (f.trans (f₂.trans (splitFirst n q))))
  let g' := g.trans ((IsometryEquiv.refl (diagonal (Fin n) (q : ℚ))).prod
    (hyperbolicScale q hq.ne'))
  exact GEO03.cancel_orthogonal_summand _ _ _
    (diagonal_nondegenerate 1 one_ne_zero) (diagonal_nondegenerate q hq.ne')
    hyperbolic_nondegenerate ⟨g'⟩

end JointGeometry.ProjectivePlane
