import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.EffectiveSymmetricAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricDualAlgebra
import Batteries.Tactic.OpenPrivate

open Specs.GeoEleven.EffectiveSymmetricAlgebra

namespace GeoEleven.SymmetricDualAlgebra

open private algebraModel from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.EffectiveSymmetricAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V} {g : V → V → ℝ}

private theorem curvatureSpan_neg : curvatureSpan (-R) = curvatureSpan R := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change (-R) x y ∈ curvatureSpan R
    simpa only [LinearMap.neg_apply] using
      (curvatureSpan R).neg_mem (Submodule.subset_span ⟨(x, y), rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change R x y ∈ curvatureSpan (-R)
    have h : (-R) x y ∈ curvatureSpan (-R) :=
      Submodule.subset_span ⟨(x, y), rfl⟩
    simpa only [LinearMap.neg_apply, neg_neg] using (curvatureSpan (-R)).neg_mem h

private theorem curvature_alternating (D : Model R g) (x : V) : R x x = 0 := by
  have h := congrArg (fun u : D.isotropy × V ↦ u.1.val) (D.alternating (0, x))
  simpa [D.bracket_first] using h

private theorem curvature_bianchi (D : Model R g) (x y z : V) :
    R x y z + R y z x + R z x y = 0 := by
  let _ := D.lieRing
  have h := congrArg (Prod.snd : D.isotropy × V → V)
    (lie_jacobi ((0, x) : D.isotropy × V) (0, y) (0, z))
  change (D.bracket (0, x) (D.bracket (0, y) (0, z))).2 +
    (D.bracket (0, y) (D.bracket (0, z) (0, x))).2 +
    (D.bracket (0, z) (D.bracket (0, x) (0, y))).2 = 0 at h
  simpa [D.bracket_second, D.bracket_first, add_comm, add_left_comm, add_assoc] using h

/-- Negating the tangent-tangent bracket yields the effective symmetric
Lie algebra for the negated curvature, with the original isotropy subalgebra. -/
theorem construction : Specs.GeoEleven.SymmetricDualAlgebra.constructionType := by
  intro V _ _ R g D
  have skew (A : Module.End ℝ V) (hA : A ∈ curvatureSpan (-R)) (x y : V) :
      g (A x) y = -g x (A y) := by
    rw [curvatureSpan_neg, ← D.span_eq] at hA
    exact D.skewAdjoint ⟨A, hA⟩ x y
  have derives (a b x y : V) :
      ⁅(-R) a b, (-R) x y⁆ = (-R) ((-R) a b x) y + (-R) x ((-R) a b y) := by
    have hmem : R a b ∈ D.isotropy := by
      change R a b ∈ D.isotropy.toSubmodule
      rw [D.span_eq]
      exact Submodule.subset_span ⟨(a, b), rfl⟩
    simpa only [LinearMap.neg_apply, neg_lie, lie_neg, map_neg, neg_neg] using
      D.derivesCurvature ⟨R a b, hmem⟩ x y
  let dual := algebraModel (-R) g skew derives
    (fun x ↦ by simp [curvature_alternating D x])
    (fun x y z ↦ by
      simpa only [LinearMap.neg_apply, ← neg_add, neg_eq_zero] using curvature_bianchi D x y z)
  refine ⟨dual, LieSubalgebra.toSubmodule_injective ?_⟩
  exact dual.span_eq.trans (curvatureSpan_neg.trans D.span_eq.symm)

end GeoEleven.SymmetricDualAlgebra
