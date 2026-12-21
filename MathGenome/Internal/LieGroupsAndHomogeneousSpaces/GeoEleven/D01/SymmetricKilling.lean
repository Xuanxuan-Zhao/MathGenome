import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricKilling
import Mathlib.Analysis.InnerProductSpace.PiL2

open LinearMap
open scoped ContDiff Manifold BigOperators
open Specs.GeoEleven.EffectiveSymmetricAlgebra Specs.GeoEleven.SymmetricKilling
open Specs.GeoEleven.CurvatureDefs

namespace GeoEleven.SymmetricKilling

noncomputable section

@[instance_reducible] private def metricCore {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : V → V → ℝ) (hs : ∀ x y, b x y = b y x)
    (ha : ∀ x y z, b (x + y) z = b x z + b y z)
    (hm : ∀ (r : ℝ) x y, b (r • x) y = r * b x y)
    (hp : ∀ x, x ≠ 0 → 0 < b x x) : InnerProductSpace.Core ℝ V where
  inner := b
  conj_inner_symm x y := by simpa using hs y x
  re_inner_nonneg x := by
    change 0 ≤ b x x
    by_cases hx : x = 0
    · subst x
      have h := hm 0 0 0
      simpa using h.ge
    · exact (hp x hx).le
  add_left := ha
  smul_left x y r := by simpa using hm r x y
  definite x hx := by
    by_contra hn
    exact (hp x hn).ne' hx

private theorem trace_as_inner_sum {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (f : Module.End ℝ V) :
    trace ℝ V f = ∑ i, inner ℝ (stdOrthonormalBasis ℝ V i) (f (stdOrthonormalBasis ℝ V i)) := by
  let b := stdOrthonormalBasis ℝ V
  rw [trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, toMatrix_apply, ← OrthonormalBasis.repr_apply_apply]
  rfl

private theorem trace_skew_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (f : Module.End ℝ V)
    (hf : ∀ x y, inner ℝ (f x) y = -inner ℝ x (f y)) :
    trace ℝ V f = 0 := by
  rw [trace_as_inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  have h := hf (stdOrthonormalBasis ℝ V i) (stdOrthonormalBasis ℝ V i)
  rw [real_inner_comm] at h
  linarith

private theorem trace_skew_square_neg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (f : Module.End ℝ V)
    (hf : ∀ x y, inner ℝ (f x) y = -inner ℝ x (f y)) (hn : f ≠ 0) :
    trace ℝ V (f * f) < 0 := by
  classical
  let b := stdOrthonormalBasis ℝ V
  have he : ∃ i, f (b i) ≠ 0 := by
    by_contra! h
    apply hn
    apply b.toBasis.ext
    intro i
    simpa using h i
  obtain ⟨i, hi⟩ := he
  rw [trace_as_inner_sum]
  change ∑ j, inner ℝ (b j) (f (f (b j))) < 0
  have eq : (∑ j, inner ℝ (b j) (f (f (b j)))) =
      ∑ j, -inner ℝ (f (b j)) (f (b j)) := by
    apply Finset.sum_congr rfl
    intro j _
    exact (neg_eq_iff_eq_neg.mpr (hf (b j) (f (b j)))).symm
  rw [eq]
  rw [Finset.sum_neg_distrib, neg_lt_zero]
  exact Finset.sum_pos' (fun j _ ↦ real_inner_self_nonneg) ⟨i, Finset.mem_univ i,
    real_inner_self_pos.mpr hi⟩

private theorem trace_skew_square_nonpos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (f : Module.End ℝ V)
    (hf : ∀ x y, inner ℝ (f x) y = -inner ℝ x (f y)) :
    trace ℝ V (f * f) ≤ 0 := by
  by_cases h : f = 0
  · simp [h]
  · exact (trace_skew_square_neg f hf h).le

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V} {g : V → V → ℝ} (D : Model R g)

omit [FiniteDimensional ℝ V] in
private theorem killing_trace (u v : D.isotropy × V) :
    killingForm D u v = trace ℝ _ ((D.bracket u).comp (D.bracket v)) := rfl

theorem orthogonal : orthogonalType := by
  intro V _ _ _ R g D A X
  let := D.lieRing
  let := D.lieAlgebra
  have h := LieAlgebra.killingForm_of_equiv_apply D.involution (A, (0 : V)) (0, X)
  change killingForm D (A, -(0 : V)) (0, -X) = killingForm D (A, 0) (0, X) at h
  rw [neg_zero, show ((0 : D.isotropy), -X) = -(0, X) by simp, map_neg] at h
  linarith

private def isotropyAd (A : D.isotropy) : Module.End ℝ D.isotropy :=
  (fst ℝ D.isotropy V).comp ((D.bracket (A, 0)).comp (inl ℝ D.isotropy V))

omit [FiniteDimensional ℝ V] in
private theorem isotropyAd_val (A C : D.isotropy) :
    (isotropyAd D A C).val = ⁅A.val, C.val⁆ := by
  change (D.bracket (A, 0) (C, 0)).1.val = _
  rw [D.bracket_first]
  simp

omit [FiniteDimensional ℝ V] in
private theorem isotropy_blocks (A : D.isotropy) :
    D.bracket (A, 0) = (isotropyAd D A).prodMap A.val := by
  apply LinearMap.ext
  intro u
  apply Prod.ext
  · apply Subtype.ext
    change (D.bracket (A, 0) u).1.val = (isotropyAd D A u.1).val
    rw [D.bracket_first, isotropyAd_val]
    simp
  · change (D.bracket (A, 0) u).2 = A.val u.2
    rw [D.bracket_second]
    simp

private theorem isotropy_trace (A : D.isotropy) :
    killingForm D (A, 0) (A, 0) =
      trace ℝ _ (isotropyAd D A * isotropyAd D A) + trace ℝ V (A.val * A.val) := by
  rw [killing_trace, isotropy_blocks]
  have h : ((isotropyAd D A).prodMap A.val).comp ((isotropyAd D A).prodMap A.val) =
      (isotropyAd D A * isotropyAd D A).prodMap (A.val * A.val) := by
    apply LinearMap.ext
    intro u
    rfl
  rw [h, trace_prodMap']

private def tangentToIsotropy (x : V) : V →ₗ[ℝ] D.isotropy :=
  (fst ℝ D.isotropy V).comp ((D.bracket (0, x)).comp (inr ℝ D.isotropy V))

private def isotropyToTangent (x : V) : D.isotropy →ₗ[ℝ] V :=
  (snd ℝ D.isotropy V).comp ((D.bracket (0, x)).comp (inl ℝ D.isotropy V))

omit [FiniteDimensional ℝ V] in
private theorem tangentToIsotropy_val (x z : V) :
    (tangentToIsotropy D x z).val = -R x z := by
  change (D.bracket (0, x) (0, z)).1.val = _
  rw [D.bracket_first]
  simp

omit [FiniteDimensional ℝ V] in
private theorem isotropyToTangent_apply (x : V) (A : D.isotropy) :
    isotropyToTangent D x A = -A.val x := by
  change (D.bracket (0, x) (A, 0)).2 = _
  rw [D.bracket_second]
  simp

omit [FiniteDimensional ℝ V] in
private theorem tangent_blocks (x : V) (u : D.isotropy × V) :
    D.bracket (0, x) u = (tangentToIsotropy D x u.2, isotropyToTangent D x u.1) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [D.bracket_first, tangentToIsotropy_val]
    simp
  · rw [D.bracket_second, isotropyToTangent_apply]
    simp

private def tangentProduct (x y : V) : Module.End ℝ V :=
  (isotropyToTangent D x).comp (tangentToIsotropy D y)

omit [FiniteDimensional ℝ V] in
private theorem tangentProduct_apply (x y z : V) : tangentProduct D x y z = R y z x := by
  simp [tangentProduct, isotropyToTangent_apply, tangentToIsotropy_val]

private theorem tangent_trace (x y : V) :
    killingForm D (0, x) (0, y) =
      trace ℝ V (tangentProduct D x y) + trace ℝ V (tangentProduct D y x) := by
  rw [killing_trace]
  have h : (D.bracket (0, x)).comp (D.bracket (0, y)) =
      ((tangentToIsotropy D x).comp (isotropyToTangent D y)).prodMap
        (tangentProduct D x y) := by
    apply LinearMap.ext
    intro u
    simp only [comp_apply, tangent_blocks, prodMap_apply, tangentProduct]
  rw [h, trace_prodMap', trace_comp_comm']
  exact add_comm _ _

include D in
omit [FiniteDimensional ℝ V] in
private theorem curvature_antisymm (x y : V) : R x y = -R y x := by
  let := D.lieRing
  have h : D.bracket (0, x) (0, y) = -D.bracket (0, y) (0, x) :=
    (lie_skew ((0, x) : D.isotropy × V) (0, y)).symm
  have hv := congrArg (fun u : D.isotropy × V ↦ u.1.val) h
  simp [D.bracket_first] at hv
  exact neg_eq_iff_eq_neg.mp hv

omit [FiniteDimensional ℝ V] in
private theorem tangentProduct_sub (x y : V) :
    tangentProduct D x y - tangentProduct D y x = (D.bracket (0, x) (0, y)).1.val := by
  apply LinearMap.ext
  intro z
  have h := congrArg Prod.snd (D.jacobi (0, x) (0, y) (0, z))
  rw [tangent_blocks D y, tangent_blocks D x, Prod.snd_add,
    D.bracket_second, tangent_blocks D x, tangent_blocks D y] at h
  change tangentProduct D x y z =
    (D.bracket (0, x) (0, y)).1.val z - (0 : D.isotropy).val (D.bracket (0, x) (0, y)).2 +
    tangentProduct D y x z at h
  rw [show (0 : D.isotropy).val (D.bracket (0, x) (0, y)).2 = 0 from rfl, sub_zero] at h
  exact sub_eq_of_eq_add h

end Algebra

section Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

@[instance_reducible] private def tangentCore (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (p : M) :
    InnerProductSpace.Core ℝ (TangentSpace 𝓘(ℝ, E) p) :=
  metricCore (g.inner p · ·) (g.symm p)
    (fun x y z ↦ by simp) (fun r x y ↦ by simp) (g.pos p)

theorem negative : negativeType := by
  intro E M _ _ _ _ _ _ _ _ g R p D A hA
  let V := TangentSpace 𝓘(ℝ, E) p
  let cv : InnerProductSpace.Core ℝ V := tangentCore g p
  let : NormedAddCommGroup V := cv.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := .ofCore inferInstance
  have hskew (C : D.isotropy) (x y : V) :
      inner ℝ (C.val x) y = -inner ℝ x (C.val y) := D.skewAdjoint C x y
  -- The negative operator trace gives the isotropy algebra its own inner product.
  let b (C F : D.isotropy) : ℝ := -trace ℝ V (C.val * F.val)
  have hs (C F) : b C F = b F C := congrArg Neg.neg (trace_mul_comm ℝ C.val F.val)
  have ha (C F H) : b (C + F) H = b C H + b F H := by
    simp [b, add_mul, add_comm]
  have hm (r : ℝ) (C F) : b (r • C) F = r * b C F := by
    simp [b]
  have hp (C : D.isotropy) (hC : C ≠ 0) : 0 < b C C := by
    apply neg_pos.mpr
    exact trace_skew_square_neg C.val (hskew C) (fun h ↦ hC (Subtype.ext h))
  let ck : InnerProductSpace.Core ℝ D.isotropy := metricCore b hs ha hm hp
  let : NormedAddCommGroup D.isotropy := ck.toNormedAddCommGroup
  let : InnerProductSpace ℝ D.isotropy := .ofCore inferInstance
  have hk (C F : D.isotropy) :
      inner ℝ (isotropyAd D A C) F = -inner ℝ C (isotropyAd D A F) := by
    change -trace ℝ V ((isotropyAd D A C).val * F.val) =
      -(-trace ℝ V (C.val * (isotropyAd D A F).val))
    simp only [isotropyAd_val, Ring.lie_def, sub_mul, mul_sub, map_sub]
    have hc : trace ℝ V (A.val * C.val * F.val) = trace ℝ V (C.val * (F.val * A.val)) := by
      rw [mul_assoc, trace_mul_comm ℝ A.val (C.val * F.val), mul_assoc]
    rw [hc, mul_assoc C.val A.val F.val]
    ring
  rw [isotropy_trace]
  exact add_neg_of_nonpos_of_neg (trace_skew_square_nonpos _ hk)
    (trace_skew_square_neg A.val (hskew A) (fun h ↦ hA (Subtype.ext h)))

theorem ricci : Specs.GeoEleven.SymmetricKilling.ricciType := by
  intro E M _ _ _ _ _ _ _ _ g R p D X Y
  let V := TangentSpace 𝓘(ℝ, E) p
  let cv : InnerProductSpace.Core ℝ V := tangentCore g p
  let : NormedAddCommGroup V := cv.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := .ofCore inferInstance
  let A := (D.bracket (0, X) (0, Y)).1
  have hskew (x y : V) : inner ℝ (A.val x) y = -inner ℝ x (A.val y) :=
    D.skewAdjoint A x y
  -- The difference of the two tangent blocks is a skew curvature operator.
  have hEq := congrArg (trace ℝ V) (tangentProduct_sub D X Y)
  change trace ℝ V (tangentProduct D X Y - tangentProduct D Y X) = trace ℝ V A.val at hEq
  rw [map_sub, trace_skew_zero A.val hskew, sub_eq_zero] at hEq
  have hRic : tangentProduct D Y X = -(((R.val p).flip X).flip Y) := by
    apply LinearMap.ext
    intro z
    rw [tangentProduct_apply, curvature_antisymm D X z]
    rfl
  rw [tangent_trace, hEq, hRic, map_neg]
  change -trace ℝ V (((R.val p).flip X).flip Y) +
    -trace ℝ V (((R.val p).flip X).flip Y) = -2 * trace ℝ V (((R.val p).flip X).flip Y)
  ring

end Geometry
end
end GeoEleven.SymmetricKilling
