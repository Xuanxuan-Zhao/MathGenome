import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PascalDet
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_01
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace JointGeometry.Pascal

open Matrix
open scoped Matrix

variable {F : Type*} [Field F]

private theorem plane_finrank : Module.finrank F (Fin 3 → F) = 3 := by
  simp

theorem collinear_iff_det_zero (a : Matrix (Fin 3) (Fin 3) F) :
    Collinear a ↔ a.det = 0 := by
  constructor
  · rintro ⟨L, hL, ha⟩
    apply Matrix.det_eq_zero_of_not_linearIndependent_rows
    intro hind
    have hs : Submodule.span F (Set.range a.row) ≤ L :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr ha)
    have hr := Submodule.finrank_mono hs
    change Module.finrank F L = 2 at hL
    change Module.finrank F (Submodule.span F (Set.range fun i => a i)) ≤ _ at hr
    rw [finrank_span_eq_card hind, Fintype.card_fin, hL] at hr
    omega
  · intro hd
    obtain ⟨c, hc, hac⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    let f : (Fin 3 → F) →ₗ[F] F := dotProductBilin F F c
    have hf : f ≠ 0 := by
      intro hz
      apply hc
      funext i
      have he := DFunLike.congr_fun hz (Pi.single i 1)
      simpa [f, dotProductBilin_apply_apply] using he
    have hdim := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hf), finrank_top,
      Module.finrank_self, plane_finrank] at hdim
    refine ⟨f.ker, ?_, ?_⟩
    · change Module.finrank F f.ker = 2
      omega
    · intro i
      rw [LinearMap.mem_ker]
      change c ⬝ᵥ a i = 0
      rw [dotProduct_comm]
      exact congrFun hac i

theorem opposite_side_rows_det (u v x y z : F) :
    (oppositeSideRows u v x y z).det = u * v * (v - 1) * (x * z - y ^ 2) := by
  simp [oppositeSideRows, Matrix.det_fin_three]
  ring

theorem opposite_side_rows_collinear_iff (u v x y z : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hv1 : v ≠ 1) :
    Collinear (oppositeSideRows u v x y z) ↔ x * z = y ^ 2 := by
  rw [collinear_iff_det_zero, opposite_side_rows_det,
    mul_eq_zero, or_iff_right (mul_ne_zero (mul_ne_zero hu hv) (sub_ne_zero.mpr hv1)),
    sub_eq_zero]

private theorem mem_join_of_combination {a b r : Fin 3 → F} (s t : F)
    (h : s • a + t • b = r) : r ∈ join a b := by
  rw [← h]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self a)))
    (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)))

private theorem join_isLine {a : Fin 6 → Fin 3 → F} (h : InGeneralPosition a)
    {i j : Fin 6} (hij : i ≠ j) : Projective.IsLine (join (a i) (a j)) := by
  let p := Projectivization.mk F (a i) (h.1 i)
  let q := Projectivization.mk F (a j) (h.1 j)
  have hpq : p ≠ q := by
    intro he
    apply hij
    apply h.2.1
    simpa [p, q, Projectivization.submodule_mk] using congrArg Projectivization.submodule he
  simpa [p, q, Projectivization.submodule_mk, join] using
    (Projective.line_through_points p q hpq).1

private theorem span_eq_join_inf_join {a : Fin 6 → Fin 3 → F} (h : InGeneralPosition a)
    {i j k l : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hkl : k ≠ l)
    {r : Fin 3 → F} (hr : r ≠ 0) (hrij : r ∈ join (a i) (a j)) (hrkl : r ∈ join (a k) (a l)) :
    Submodule.span F {r} = join (a i) (a j) ⊓ join (a k) (a l) := by
  let L := join (a i) (a j)
  let M := join (a k) (a l)
  have hleft (a b : Fin 3 → F) : a ∈ join a b := Submodule.mem_sup_left (Submodule.mem_span_singleton_self a)
  have hright (a b : Fin 3 → F) : b ∈ join a b := Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)
  have hL := join_isLine h hij
  have hM := join_isLine h hkl
  have hne : L ≠ M := by
    intro he
    apply h.2.2 i j k hij hik hjk
    refine ⟨L, hL, ?_⟩
    intro t
    fin_cases t
    · exact hleft _ _
    · exact hright _ _
    · exact he ▸ hleft (a k) (a l)
  change Module.finrank F L = 2 at hL
  change Module.finrank F M = 2 at hM
  have hlt : L < L ⊔ M := by
    refine lt_of_le_of_ne le_sup_left (fun he => hne ?_)
    have hm : M ≤ L := he ▸ le_sup_right
    exact (Submodule.eq_of_le_of_finrank_le hm (by rw [hL, hM])).symm
  have hsup := Submodule.finrank_lt_finrank_of_lt hlt
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq L M
  have hle : Submodule.span F {r} ≤ L ⊓ M :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hrij, hrkl⟩
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [finrank_span_singleton hr]
  omega

theorem opposite_side_rows_represent_meets (u v x y z : F)
    (_hu : u ≠ 0) (hu1 : u ≠ 1) (_hv : v ≠ 0) (_hv1 : v ≠ 1) (huv : u ≠ v)
    (h : InGeneralPosition (vertices u v x y z)) (i : Fin 3) :
    oppositeSideRows u v x y z i ≠ 0 ∧
      Submodule.span F {oppositeSideRows u v x y z i} =
        oppositeSideMeets (vertices u v x y z) i := by
  let a := vertices u v x y z
  let r := oppositeSideRows u v x y z
  change r i ≠ 0 ∧ Submodule.span F {r i} = oppositeSideMeets a i
  fin_cases i
  · have hr : r 0 ≠ 0 := by
      intro hz
      have he := congrFun hz 0
      exact one_ne_zero he
    refine ⟨hr, span_eq_join_inf_join (i := 0) (j := 1) (k := 3) (l := 4)
      h (by decide) (by decide) (by decide) (by decide) hr ?_ ?_⟩
    · apply mem_join_of_combination (-u * v) 1
      ext t
      fin_cases t <;> simp [r, vertices, oppositeSideRows]
    · apply mem_join_of_combination (v / (v - u)) (-u / (v - u))
      ext t
      fin_cases t <;> simp [r, vertices, oppositeSideRows] <;>
        field_simp [sub_ne_zero.mpr huv.symm] <;> ring
  · let m := z - y - v * (v - 1) * x
    let ℓ := v * z - v ^ 2 * y
    have hℓ : ℓ ≠ 0 := by
      intro hz
      apply h.2.2 1 4 5 (by decide) (by decide) (by decide)
      apply (collinear_iff_det_zero _).2
      change (!![1, 0, 0; 1, v, v ^ 2; x, y, z]).det = 0
      simpa [ℓ, Matrix.det_fin_three] using hz
    have hr : r 1 ≠ 0 := fun hz => hℓ (congrFun hz 1)
    refine ⟨hr, span_eq_join_inf_join (i := 1) (j := 2) (k := 4) (l := 5)
      h (by decide) (by decide) (by decide) (by decide) hr ?_ ?_⟩
    · apply mem_join_of_combination (m - ℓ) ℓ
      ext t
      fin_cases t <;> simp [r, m, ℓ, vertices, oppositeSideRows]
    · apply mem_join_of_combination (z - y) (-v * (v - 1))
      ext t
      fin_cases t <;> simp [r, vertices, oppositeSideRows] <;> ring
  · have hy : y ≠ 0 := by
      intro hz
      apply h.2.2 0 1 5 (by decide) (by decide) (by decide)
      apply (collinear_iff_det_zero _).2
      change (!![0, 0, 1; 1, 0, 0; x, y, z]).det = 0
      simpa [Matrix.det_fin_three] using hz
    have hr : r 2 ≠ 0 := fun hz => hy (congrFun hz 1)
    refine ⟨hr, span_eq_join_inf_join (i := 2) (j := 3) (k := 5) (l := 0)
      h (by decide) (by decide) (by decide) (by decide) hr ?_ ?_⟩
    · let b := (y - x) / (u - 1)
      apply mem_join_of_combination (x - b) b
      ext t
      fin_cases t <;> simp [r, b, vertices, oppositeSideRows] <;>
        field_simp [sub_ne_zero.mpr hu1] <;> ring
    · apply mem_join_of_combination 1 (-u * x + (u + 1) * y - z)
      ext t
      fin_cases t <;> simp [r, vertices, oppositeSideRows]

/-- The geometric opposite-side meets lie on one projective line exactly when
the sixth vertex satisfies the normalized conic equation. -/
theorem opposite_side_meets_collinear_iff (u v x y z : F)
    (hu : u ≠ 0) (hu1 : u ≠ 1) (hv : v ≠ 0) (hv1 : v ≠ 1) (huv : u ≠ v)
    (h : InGeneralPosition (vertices u v x y z)) :
    (∃ L : Submodule F (Fin 3 → F), Projective.IsLine L ∧
      ∀ i, Projective.pointSet (oppositeSideMeets (vertices u v x y z) i) ⊆
        Projective.pointSet L) ↔ x * z = y ^ 2 := by
  rw [← opposite_side_rows_collinear_iff u v x y z hu hv hv1]
  simp only [Collinear, Projective.pointSet_subset_iff]
  simp only [← fun i => (opposite_side_rows_represent_meets u v x y z hu hu1 hv hv1 huv h i).2,
    Submodule.span_singleton_le_iff_mem]

end JointGeometry.Pascal
