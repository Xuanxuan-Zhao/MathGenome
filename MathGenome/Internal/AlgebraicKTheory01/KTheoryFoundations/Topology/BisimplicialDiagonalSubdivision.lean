import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialDiagonalSubdivision
import Mathlib.Algebra.Group.Basic

/-! Subdivision of diagonal edges into a bottom edge followed by a right edge. -/

open CategoryTheory SimplexCategory
open scoped Simplicial

universe u v

namespace KTheoryFoundations.BisimplicialDiagonalSubdivision

open BisimplicialDiagonalSubdivisionSpec
  (Restriction RespectsIdentity RespectsComposition horizontalFace verticalFace
    horizontalDegeneracy verticalDegeneracy HorizontalDegeneracies VerticalDegeneracies
    HorizontalTriangles VerticalTriangles Squares)

variable {B : ℕ → ℕ → Type u}

/-- The bottom edge traversed first and the right edge traversed second. -/
def word (R : Restriction B) {G : Type v} [Mul G]
    (h : B 1 0 → G) (v : B 0 1 → G) (x : B 1 1) : G :=
  BisimplicialDiagonalSubdivisionSpec.word R h v x

private theorem word_apply (R : Restriction B) {G : Type v} [Mul G]
    (h : B 1 0 → G) (v : B 0 1 → G) (x : B 1 1) :
    word R h v x = v (horizontalFace R 0 x) * h (verticalFace R 1 x) := rfl

private theorem source_comp_degeneracy : δ (n := 0) 1 ≫ σ 0 = 𝟙 ⦋0⦌ :=
  δ_comp_σ_succ (i := 0)

private theorem target_comp_degeneracy : δ (n := 0) 0 ≫ σ 0 = 𝟙 ⦋0⦌ :=
  δ_comp_σ_self (i := 0)

private theorem vertex_comp_face (i : Fin 2) (j : Fin 3) :
    δ i ≫ δ j = const ⦋0⦌ ⦋2⦌ ((δ j).toOrderHom ((δ i).toOrderHom 0)) :=
  SimplexCategory.Hom.ext_zero_left _ _

/-- A simultaneous degeneracy subdivides into two degenerate axis edges. -/
theorem word_diagonalDegeneracy (R : Restriction B) (comp : RespectsComposition R)
    {G : Type v} [Group G] (h : B 1 0 → G) (v : B 0 1 → G)
    (hdeg : HorizontalDegeneracies R h) (vdeg : VerticalDegeneracies R v)
    (x : B 0 0) :
    word R h v (R (σ 0) (σ 0) x) = 1 := by
  unfold RespectsComposition at comp
  simp only [word_apply, horizontalFace, verticalFace, comp, Category.id_comp,
    source_comp_degeneracy, target_comp_degeneracy]
  change v (verticalDegeneracy R 0 x) * h (horizontalDegeneracy R 0 x) = 1
  rw [vdeg x, hdeg x, mul_one]

/-- The square and axis triangle relations give the diagonal triangle relation. -/
theorem word_diagonalTriangle (R : Restriction B) (comp : RespectsComposition R)
    {G : Type v} [Group G] (h : B 1 0 → G) (v : B 0 1 → G)
    (htriangle : HorizontalTriangles R h) (vtriangle : VerticalTriangles R v)
    (square : Squares R h v) (z : B 2 2) :
    word R h v (R (δ 0) (δ 0) z) * word R h v (R (δ 2) (δ 2) z) =
      word R h v (R (δ 1) (δ 1) z) := by
  unfold RespectsComposition at comp
  -- The first index of H is the omitted column, and the second is the row.
  -- The first index of V is the column, and the second is the omitted row.
  let H (i j : Fin 3) := h (R (δ i) (const ⦋0⦌ ⦋2⦌ j) z)
  let V (i j : Fin 3) := v (R (const ⦋0⦌ ⦋2⦌ i) (δ j) z)
  have bottom : H 0 0 * H 2 0 = H 1 0 := by
    simpa only [H, horizontalFace, comp, Category.comp_id, Category.id_comp] using
      htriangle (R (𝟙 ⦋2⦌) (const ⦋0⦌ ⦋2⦌ 0) z)
  have right : V 2 0 * V 2 2 = V 2 1 := by
    simpa only [V, verticalFace, comp, Category.comp_id, Category.id_comp] using
      vtriangle (R (const ⦋0⦌ ⦋2⦌ 2) (𝟙 ⦋2⦌) z)
  -- The square has columns 1 and 2 and rows 0 and 1.
  have middle : V 2 2 * H 0 0 = H 0 1 * V 1 2 := by
    simpa only [H, V, horizontalFace, verticalFace, comp, Category.id_comp,
      vertex_comp_face] using! square (R (δ 0) (δ 2) z)
  calc
    _ = (V 2 0 * H 0 1) * (V 1 2 * H 2 0) := by
      simp only [word_apply, H, V, horizontalFace, verticalFace, comp,
        Category.id_comp, vertex_comp_face]
      rfl
    _ = V 2 0 * ((H 0 1 * V 1 2) * H 2 0) := by simp only [mul_assoc]
    _ = V 2 0 * ((V 2 2 * H 0 0) * H 2 0) := by rw [middle]
    _ = (V 2 0 * V 2 2) * (H 0 0 * H 2 0) := by simp only [mul_assoc]
    _ = V 2 1 * H 1 0 := by rw [bottom, right]
    _ = _ := by
      simp only [word_apply, H, V, horizontalFace, verticalFace, comp,
        Category.id_comp, vertex_comp_face]
      rfl

/-- On a horizontal axis edge the right edge is degenerate. -/
theorem word_horizontalAxis (R : Restriction B) (identity : RespectsIdentity R)
    (comp : RespectsComposition R) {G : Type v} [Group G] (h : B 1 0 → G) (v : B 0 1 → G)
    (vdeg : VerticalDegeneracies R v) (a : B 1 0) :
    word R h v (verticalDegeneracy R 0 a) = h a := by
  unfold RespectsIdentity at identity
  unfold RespectsComposition at comp
  have right : v (R (δ 0) (σ 0) a) = 1 := by
    simpa only [verticalDegeneracy, comp, Category.id_comp, Category.comp_id] using
      vdeg (R (δ 0) (𝟙 ⦋0⦌) a)
  simp only [word_apply, verticalDegeneracy, horizontalFace, verticalFace, comp,
    Category.comp_id, Category.id_comp, source_comp_degeneracy, identity, right, one_mul]

/-- On a vertical axis edge the bottom edge is degenerate. -/
theorem word_verticalAxis (R : Restriction B) (identity : RespectsIdentity R)
    (comp : RespectsComposition R) {G : Type v} [Group G] (h : B 1 0 → G) (v : B 0 1 → G)
    (hdeg : HorizontalDegeneracies R h) (b : B 0 1) :
    word R h v (horizontalDegeneracy R 0 b) = v b := by
  unfold RespectsIdentity at identity
  unfold RespectsComposition at comp
  have bottom : h (R (σ 0) (δ 1) b) = 1 := by
    simpa only [horizontalDegeneracy, comp, Category.id_comp, Category.comp_id] using
      hdeg (R (𝟙 ⦋0⦌) (δ 1) b)
  simp only [word_apply, horizontalDegeneracy, horizontalFace, verticalFace, comp,
    Category.comp_id, Category.id_comp, target_comp_degeneracy, identity, bottom, mul_one]

end KTheoryFoundations.BisimplicialDiagonalSubdivision
