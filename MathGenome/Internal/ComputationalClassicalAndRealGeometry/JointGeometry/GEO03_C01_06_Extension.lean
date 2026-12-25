import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C01_06_Extension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace JointGeometry.GEO03

open scoped RealInnerProductSpace BigOperators

section

variable {V W P Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A linear map preserving the Gram data of a finite basis preserves the inner product. -/
private theorem inner_map_of_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (f : V →ₗ[ℝ] W)
    (h : ∀ i j, ⟪f (b i), f (b j)⟫ = ⟪b i, b j⟫) (x y : V) :
    ⟪f x, f y⟫ = ⟪x, y⟫ := by
  calc
    ⟪f x, f y⟫ =
        ⟪f (∑ i, b.repr x i • b i), f (∑ i, b.repr y i • b i)⟫ := by
      rw [b.sum_repr, b.sum_repr]
    _ = ⟪∑ i, b.repr x i • b i, ∑ i, b.repr y i • b i⟫ := by
      simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, h]
    _ = ⟪x, y⟫ := by rw [b.sum_repr, b.sum_repr]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
variable [MetricSpace P] [NormedAddTorsor V P]
  [MetricSpace Q] [NormedAddTorsor W Q]

/-- Equal edge lengths give an ambient affine isometric equivalence, even when the
simplices do not span their ambient spaces. -/
theorem exists_affineIsometryEquiv_of_simplex_dist_eq
    {n : ℕ} (p : Affine.Simplex ℝ P n) (q : Affine.Simplex ℝ Q n)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W)
    (hd : ∀ i j, dist (p.points i) (p.points j) = dist (q.points i) (q.points j)) :
    ∃ e : P ≃ᵃⁱ[ℝ] Q, ∀ i, e (p.points i) = q.points i := by
  classical
  let zero : Fin (n + 1) := 0
  let I := {i : Fin (n + 1) // i ≠ zero}
  let v (i : I) : V := p.points i -ᵥ p.points zero
  let w (i : I) : W := q.points i -ᵥ q.points zero
  let S := Submodule.span ℝ (Set.range v)
  let T := Submodule.span ℝ (Set.range w)
  have hv : LinearIndependent ℝ v :=
    (affineIndependent_iff_linearIndependent_vsub ℝ p.points zero).mp p.independent
  have hw : LinearIndependent ℝ w :=
    (affineIndependent_iff_linearIndependent_vsub ℝ q.points zero).mp q.independent
  let b : Module.Basis I ℝ S := Module.Basis.span hv
  let c : Module.Basis I ℝ T := Module.Basis.span hw
  have hb (i : I) : (b i : V) = v i := Module.Basis.coe_span_apply hv i
  have hc (i : I) : (c i : W) = w i := Module.Basis.coe_span_apply hw i
  let f : S →ₗ[ℝ] W := T.subtype.comp (b.equiv c (Equiv.refl I)).toLinearMap
  have hf (i : I) : f (b i) = w i := by
    change (↑(b.equiv c (Equiv.refl I) (b i)) : W) = w i
    rw [Module.Basis.equiv_apply]
    exact hc i
  have gram (i j : I) : ⟪f (b i), f (b j)⟫ = ⟪b i, b j⟫ := by
    rw [hf, hf]
    change ⟪w i, w j⟫ = ⟪(b i : V), (b j : V)⟫
    rw [hb, hb]
    simp only [v, w, real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub, hd]
  let L := f.isometryOfInner (inner_map_of_basis b f gram)
  let u : V ≃ₗᵢ[ℝ] W :=
    (stdOrthonormalBasis ℝ V).repr.trans
      ((stdOrthonormalBasis ℝ W).reindex (finCongr hdim.symm)).repr.symm
  let L' := u.symm.toLinearIsometry.comp L
  let F := u.toLinearIsometry.comp L'.extend
  have hF (i : I) : F (v i) = w i := by
    rw [← hb i]
    change u (L'.extend (b i : V)) = w i
    rw [L'.extend_apply]
    change u (u.symm (f (b i))) = w i
    rw [u.apply_symm_apply, hf]
  have hsurj : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp F.injective
  let E := LinearIsometryEquiv.ofSurjective F hsurj
  let e := ((AffineIsometryEquiv.vaddConst ℝ (p.points zero)).symm.trans
    E.toAffineIsometryEquiv).trans (AffineIsometryEquiv.vaddConst ℝ (q.points zero))
  refine ⟨e, fun i => ?_⟩
  change E (p.points i -ᵥ p.points zero) +ᵥ q.points zero = q.points i
  by_cases hi : i = zero
  · subst i
    simp
  · change F (v ⟨i, hi⟩) +ᵥ q.points zero = q.points i
    rw [hF]
    exact vsub_vadd _ _

end

end JointGeometry.GEO03
