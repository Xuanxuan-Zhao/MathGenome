import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeK
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Basic

open scoped BigOperators
open Finset

namespace LocalUniformity.CubeK

noncomputable section

abbrev faceProduct := @CubeKSpec.faceProduct

private theorem faceProduct_cons {G : Type*} [AddCommGroup G] {r : ℕ}
    (f : G → ℂ) (x d : G) (h : Fin r → G) :
    faceProduct f (Fin.cons d h) x =
      faceProduct f h x * conjugate (faceProduct f h (x + d)) := by
  classical
  let e := Fin.succEmb r
  let s : Finset (Fin (r + 1)) := univ.map e
  have hzero (v : CubeVertex r) : 0 ∉ v.map e := by
    simp [e, Finset.mem_map]
  have hz : 0 ∉ s := hzero univ
  have hu : (univ : Finset (Fin (r + 1))) = insert 0 s := by
    rw [Fin.univ_succ, Finset.cons_eq_insert]
    rfl
  have hp : s.powerset = (univ : Finset (CubeVertex r)).map (Finset.mapEmbedding e).toEmbedding := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ w))
    · simp [s, Finset.card_powerset]
  simp only [faceProduct, CubeKSpec.faceProduct, CubeSpec.cornerProduct]
  rw [← Finset.powerset_univ, hu, Finset.prod_powerset_insert hz, hp,
    Finset.prod_map, Finset.prod_map]
  unfold conjugate
  rw [star_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    simp [CubeSpec.position, CubeSpec.conjugateAt, e, Finset.sum_map]
  · apply Finset.prod_congr rfl
    intro v _
    have hpos : CubeSpec.position x (Fin.cons d h) (insert 0 (v.map e)) =
        CubeSpec.position (x + d) h v := by
      simp [CubeSpec.position, Finset.sum_insert (hzero v), e, Finset.sum_map, add_assoc]
    change CubeSpec.conjugateAt (insert 0 (v.map e))
        (f (CubeSpec.position x (Fin.cons d h) (insert 0 (v.map e)))) =
      star (CubeSpec.conjugateAt v (f (CubeSpec.position (x + d) h v)))
    rw [hpos]
    by_cases hv : Even v.card <;>
      simp [CubeSpec.conjugateAt, Finset.card_insert_of_notMem (hzero v),
        Nat.even_add_one, hv, conjugate]

/-- The shift joining the two bases is their difference. -/
private def parallelBases (G : Type*) [AddCommGroup G] (r : ℕ) :
    ((Fin r → G) × (G × G)) ≃ (G × (Fin (r + 1) → G)) where
  toFun p := (p.2.1, Fin.cons (p.2.2 - p.2.1) p.1)
  invFun p := (Fin.tail p.2, (p.1, p.1 + p.2 0))
  left_inv := by
    rintro ⟨h, x, y⟩
    simp
  right_inv := by
    rintro ⟨x, h⟩
    simp

private theorem expect_prod {A B E : Type*} [Fintype A] [Fintype B]
    [AddCommMonoid E] [Module ℚ≥0 E] (f : A × B → E) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

private theorem ofReal_expect {A : Type*} [Fintype A] (f : A → ℝ) :
    (↑(𝔼 a, f a) : ℂ) = 𝔼 a, (f a : ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]

private theorem expect_mul_conjugate {A : Type*} [Fintype A] (f : A → ℂ) :
    (𝔼 x, 𝔼 y, f x * conjugate (f y)) = (↑(‖𝔼 x, f x‖ ^ 2) : ℂ) := by
  have hc : (𝔼 y, conjugate (f y)) = conjugate (𝔼 y, f y) := by
    simp only [Fintype.expect_eq_sum_div_card, conjugate,
      star_div₀, star_sum, star_natCast]
  rw [← Finset.expect_mul_expect, hc]
  simpa only [conjugate, Complex.star_def, Complex.ofReal_pow] using
    Complex.mul_conj' (𝔼 x, f x)

theorem parallelFaceMean : CubeKSpec.parallelFaceMeanStatement := by
  intro G _ _ r f
  change (𝔼 p : G × (Fin (r + 1) → G), faceProduct f p.2 p.1) =
    (↑(𝔼 h : Fin r → G, ‖𝔼 x, faceProduct f h x‖ ^ 2) : ℂ)
  calc
    _ = 𝔼 p : (Fin r → G) × (G × G),
        faceProduct f p.1 p.2.1 * conjugate (faceProduct f p.1 p.2.2) := by
      symm
      apply Fintype.expect_equiv (parallelBases G r)
      rintro ⟨h, x, y⟩
      change _ = faceProduct f (Fin.cons (y - x) h) x
      rw [faceProduct_cons, show x + (y - x) = y by abel]
    _ = _ := by
      rw [ofReal_expect, expect_prod]
      simp_rw [expect_prod, expect_mul_conjugate]

theorem parallelFaceSquare : CubeKSpec.parallelFaceSquareStatement := by
  intro G _ _ r _ f
  have hm := congrArg Complex.re (@parallelFaceMean G _ _ r f)
  rw [Complex.ofReal_re] at hm
  rw [← hm]
  change _ = ((_ : ℝ) ^ ((2 ^ (r + 1) : ℝ)⁻¹)) ^ (2 ^ (r + 1) : ℕ)
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow]
  symm
  apply Real.rpow_inv_natCast_pow
  · rw [hm]
    exact Finset.expect_nonneg fun _ _ => sq_nonneg _
  · positivity

private theorem faceProduct_zero {G : Type*} [AddCommGroup G] (f : G → ℂ)
    (h : Fin 0 → G) (x : G) : faceProduct f h x = f x := by
  have hu : (univ : Finset (CubeVertex 0)) = {∅} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_singleton, show v = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun i => Fin.elim0 i]
  simp only [faceProduct, CubeKSpec.faceProduct, CubeSpec.cornerProduct]
  rw [hu]
  simp [CubeSpec.conjugateAt, CubeSpec.position]

theorem gowersOne : CubeKSpec.gowersOneStatement := by
  intro G _ _ f
  have hm := congrArg Complex.re (@parallelFaceMean G _ _ 0 f)
  simp only [Complex.ofReal_re, faceProduct_zero, finiteAverage, Fintype.expect_const] at hm
  change (CubeSpec.groupCubeMean (j := 1) (fun _ => f)).re ^ ((2 ^ 1 : ℝ)⁻¹) = _
  rw [hm, pow_one]
  exact Real.pow_rpow_inv_natCast (norm_nonneg (finiteAverage Finset.univ f))
    (by decide : (2 : ℕ) ≠ 0)

end
end LocalUniformity.CubeK
