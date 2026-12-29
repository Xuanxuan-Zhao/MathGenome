import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C01_03
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.SupportProperSeparation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

open scoped RealInnerProductSpace
open InnerProductSpace
universe u
namespace A056.Geometry

theorem properSeparation : C01_03Spec.properSeparation.{u} := by
  intro V _ _ _ C D hC hD cC cD
  rw [Set.disjoint_iff_inter_eq_empty]
  have sep := VariationalNotes.ConvexGeometry.proper_separation C D hC hD cC cD
  constructor
  · rintro ⟨v, h, c, hc, d, hd, hlt⟩
    apply sep.mpr
    refine ⟨-(toDual ℝ V v).toLinearMap, ?_, c, hc, d, hd, ?_⟩
    · intro x hx y hy
      exact neg_le_neg (h x hx y hy)
    · exact neg_lt_neg hlt
  · intro hdj
    obtain ⟨l, h, c, hc, d, hd, hlt⟩ := sep.mp hdj
    refine ⟨-(toDual ℝ V).symm l.toContinuousLinearMap, ?_, c, hc, d, hd, ?_⟩
    · intro x hx y hy
      rw [inner_neg_left, inner_neg_left, toDual_symm_apply, toDual_symm_apply]
      exact neg_le_neg (h x hx y hy)
    · rw [inner_neg_left, inner_neg_left, toDual_symm_apply, toDual_symm_apply]
      exact neg_lt_neg hlt

theorem uniformGap : C01_03Spec.uniformGap.{u} := by
  intro V _ _ _ C D _ _ cC cD hdj hC hD
  obtain ⟨f, a, b, ha, hab, hb⟩ :=
    geometric_hahn_banach_compact_closed cC hC cD hD hdj
  refine ⟨-(toDual ℝ V).symm f, b - a, sub_pos.mpr hab, ?_⟩
  intro c hc d hd
  rw [inner_neg_left, inner_neg_left, toDual_symm_apply, toDual_symm_apply, neg_sub_neg]
  exact sub_le_sub (hb d hd).le (ha c hc).le

theorem halfspaceIntersection : C01_03Spec.halfspaceIntersection.{u} := by
  intro V _ _ _ S hS
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hx
    by_contra hout
    obtain ⟨f, a, hf, hax⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ S).closure isClosed_closure hout
    let v := (toDual ℝ V).symm f
    have hv (y : V) : ⟪v, y⟫ = f y := toDual_symm_apply
    have hs : S ⊆ {y | ⟪v, y⟫ ≤ a} := by
      intro y hy
      exact (hv y).trans_le (hf y (subset_closure (subset_convexHull ℝ S hy))).le
    have hne : v ≠ 0 := by
      obtain ⟨y, hy⟩ := hS
      have h : ⟪v, y⟫ ≤ a := hs hy
      rw [← hv x] at hax
      intro he
      simp only [he, inner_zero_left] at h hax
      exact hax.not_ge h
    exact hax.not_ge ((hv x).symm.trans_le (hx v hne a hs))
  · intro hx v _ a hs
    have cv : Convex ℝ {y | ⟪v, y⟫ ≤ a} :=
      convex_halfSpace_le (toDual ℝ V v).toLinearMap.isLinear a
    exact closure_minimal (convexHull_min hs cv)
      (isClosed_le (continuous_const.inner continuous_id) continuous_const) hx

end A056.Geometry
