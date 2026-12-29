import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GraphTrace
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneData
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith

noncomputable section
open scoped InnerProductSpace
open LinearMap
namespace A056.GraphTrace
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

lemma symmetric (A : V →ₗ[ℝ] W) : (gram A).IsSymmetric :=
  IsSymmetric.id.add (isSymmetric_adjoint_comp_self A)

lemma inverse_exists (A : V →ₗ[ℝ] W) :
    ∃ B : Module.End ℝ V, B.comp (gram A) = LinearMap.id ∧
      (gram A).comp B = LinearMap.id := by
  have hi : Function.Injective (gram A) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h := congrArg (fun y => ⟪x, y⟫_ℝ) hx
    simp only [gram, LinearMap.add_apply, id_apply, comp_apply, inner_add_right,
      adjoint_inner_right, real_inner_self_eq_norm_sq, inner_zero_right] at h
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A x‖, norm_nonneg x])
  let e := LinearEquiv.ofInjectiveEndo (gram A) hi
  exact ⟨e.symm.toLinearMap, LinearMap.ext e.symm_apply_apply, LinearMap.ext e.apply_symm_apply⟩

lemma adj_inv {A : V →ₗ[ℝ] W} {B : Module.End ℝ V}
    (h : B.comp (gram A) = LinearMap.id) : adjoint B = B := by
  have h' := congrArg (adjoint (E := V) (F := V)) h
  rw [adjoint_comp, (symmetric A).adjoint_eq, adjoint_id] at h'
  calc
    _ = (B.comp (gram A)).comp (adjoint B) := by rw [h, id_comp]
    _ = _ := by rw [comp_assoc, h', comp_id]

variable {N m : ℕ} {U : Submodule ℝ (E N)}
lemma lift_gram (A : U →ₗ[ℝ] Uᗮ) :
    (adjoint (lift U A)).comp (lift U A) = gram A := by
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  simp only [comp_apply, adjoint_inner_right, lift, gram, LinearMap.add_apply, id_apply,
    Submodule.subtype_apply, inner_add_left, inner_add_right]
  rw [(A x).property y y.property, real_inner_comm x.val (A y).val,
    (A y).property x x.property, zero_add, add_zero]
  rfl

lemma lift_normal (A : U →ₗ[ℝ] Uᗮ) :
    (adjoint (lift U A)).comp Uᗮ.subtype = adjoint A := by
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  simp only [comp_apply, adjoint_inner_right, lift, LinearMap.add_apply, Submodule.subtype_apply,
    inner_add_left, x.property y y.property, zero_add]
  rfl

lemma proj_formula {S : G N m} {A : U →ₗ[ℝ] Uᗮ} {B : Module.End ℝ U}
    (h : B.comp (gram A) = LinearMap.id) (hS : planeSubspace S = range (lift U A)) :
    S.val.toLinearMap = (lift U A).comp (B.comp (adjoint (lift U A))) := by
  apply LinearMap.ext
  intro x
  change S.val x = lift U A (B (adjoint (lift U A) x))
  have hs : S.val x ∈ planeSubspace S := ⟨x, rfl⟩
  rw [hS] at hs
  obtain ⟨y, hy⟩ := hs
  have he : adjoint (lift U A) x = gram A y := by
    rw [← lift_gram, comp_apply, hy]
    apply ext_inner_right ℝ
    intro z
    rw [adjoint_inner_left, adjoint_inner_left, ← sub_eq_zero, ← inner_sub_left,
      plane_projection S]
    apply Submodule.starProjection_inner_eq_zero
    rw [hS]
    exact ⟨z, rfl⟩
  rw [he, ← comp_apply B (gram A), h, id_apply, hy]

lemma trace_vertical {S : G N m} {A : U →ₗ[ℝ] Uᗮ} {B : Module.End ℝ U}
    (h : B.comp (gram A) = LinearMap.id) (hS : planeSubspace S = range (lift U A))
    (D : U →ₗ[ℝ] Uᗮ) (T : Module.End ℝ (E N))
    (ht : T.comp (lift U A) = Uᗮ.subtype.comp D) :
    trace ℝ (E N) (S.val.toLinearMap.comp T) = pair (A.comp B) D := by
  rw [proj_formula h hS, comp_assoc, trace_comp_comm', comp_assoc, comp_assoc, ht,
    ← comp_assoc D, lift_normal, pair, adjoint_comp, adj_inv h, comp_assoc]

theorem prove_variation : variation := by
  intro N m P S f φ X x hf hp hx he A hS B hB
  let U := planeSubspace P
  have hg : HasFDerivAt (graph U f) (U.subtypeL + Uᗮ.subtypeL.comp (fderiv ℝ f x)) x :=
    (U.subtypeL.hasFDerivAt).add (Uᗮ.subtypeL.hasFDerivAt.comp x hf.hasFDerivAt)
  have ht : (fderiv ℝ X (graph U f x)).toLinearMap.comp (lift U A) =
      Uᗮ.subtype.comp (fderiv ℝ φ x).toLinearMap := by
    exact congrArg ContinuousLinearMap.toLinearMap ((hx.hasFDerivAt.comp x hg).unique
      ((Uᗮ.subtypeL.hasFDerivAt.comp x hp.hasFDerivAt).congr_of_eventuallyEq he))
  have hj : columnJacobianAt (graph U f) x = Real.sqrt (gram A).det := by
    rw [columnJacobianAt, ite_eq_left hg.differentiableAt, columnJacobian, hg.fderiv]
    exact congrArg (fun T : Module.End ℝ U => Real.sqrt T.det) (lift_gram A)
  refine ⟨hj, ?_⟩
  rw [hj, tangentialDiv, ContinuousLinearMap.toLinearMap_comp, trace_vertical hB hS _ _ ht]
  simp [pair, smul_comp]

lemma pair_sum {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (A D : V →ₗ[ℝ] W) :
    pair A D = ∑ i, ⟪A (b i), D (b i)⟫_ℝ := by
  simp only [pair, trace_eq_sum_inner _ b, comp_apply, adjoint_inner_right]

lemma plane_props (P : G N m) :
    adjoint P.val.toLinearMap = P.val.toLinearMap ∧
    P.val.toLinearMap.comp P.val.toLinearMap = P.val.toLinearMap ∧
    trace ℝ (E N) P.val.toLinearMap = m := by
  have hp : IsProj (planeSubspace P) P.val.toLinearMap := by
    rw [plane_projection P]
    exact ⟨(planeSubspace P).starProjection_apply_mem, fun x hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  have hs : P.val.toLinearMap.IsSymmetric := by
    rw [plane_projection P]
    exact (planeSubspace P).inner_starProjection_left_eq_right
  exact ⟨hs.adjoint_eq, hp.isIdempotentElem.eq, hp.trace.trans (by rw [show
    Module.finrank ℝ (planeSubspace P) = m from P.property.2])⟩

lemma gap (S P : G N m) : projectionGapSq S P / 2 =
    trace ℝ (E N) (S.val.toLinearMap.comp (LinearMap.id - P.val.toLinearMap)) := by
  have h : projectionGapSq S P =
      pair (S.val.toLinearMap - P.val.toLinearMap) (S.val.toLinearMap - P.val.toLinearMap) := by
    rw [pair_sum (EuclideanSpace.basisFun (Fin N) ℝ)]
    simp only [real_inner_self_eq_norm_sq]
    rfl
  obtain ⟨sa, si, st⟩ := plane_props S
  obtain ⟨pa, pi, pt⟩ := plane_props P
  rw [h, pair, map_sub, sa, pa, sub_comp, comp_sub, comp_sub, comp_sub, si, pi, comp_id,
    map_sub, map_sub, map_sub, st, pt, trace_comp_comm' S.val.toLinearMap P.val.toLinearMap]
  ring

-- Apply the vertical trace calculation to the normal projection itself.
lemma gap_graph (P S : G N m) {A : planeSubspace P →ₗ[ℝ] (planeSubspace P)ᗮ}
    {B : Module.End ℝ (planeSubspace P)} (h : B.comp (gram A) = LinearMap.id)
    (hS : planeSubspace S = range (lift (planeSubspace P) A)) :
    projectionGapSq S P / 2 = pair (A.comp B) A := by
  rw [gap]
  apply trace_vertical h hS
  apply LinearMap.ext
  intro x
  change (x.val + (A x).val) - P.val (x.val + (A x).val) = (A x).val
  rw [map_add, plane_projection P, Submodule.starProjection_eq_self_iff.mpr x.property,
    ((planeSubspace P).starProjection_apply_eq_zero_iff).mpr (A x).property, add_zero, add_sub_cancel_left]

private def bound (m : ℕ) (L : ℝ) : ℝ :=
  1 + L^2 + ∑ i ∈ Finset.range m, (1 + L^2)^i

private lemma bound_ge (m : ℕ) (L : ℝ) : 1 + L^2 ≤ bound m L := by
  unfold bound
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

-- Bound the determinant by (1 + min L² s)^m and factor the difference of powers.
-- Here s is the squared Hilbert–Schmidt norm.
private lemma scalar {L s : ℝ} (hs : 0 ≤ s) (d : Fin m → ℝ)
    (hd : ∀ i, 1 ≤ d i) (hl : ∀ i, d i ≤ 1 + L^2) (ht : ∀ i, d i ≤ 1+s)
    (i : Fin m) :
    |Real.sqrt (∏ j, d j) * (d i)⁻¹ - 1| ≤ bound m L * s := by
  let t := min (L^2) s
  have ht0 : 0 ≤ t := le_min (sq_nonneg _) hs
  have h1 : 1 ≤ ∏ j, d j := Finset.one_le_prod₀ fun j _ => hd j
  have h2 : (∏ j, d j) ≤ (1+t)^m := by
    calc
      _ ≤ ∏ _j : Fin m, (1+t) := Finset.prod_le_prod₀
        (fun j _ => by linarith [hd j]) (fun j _ => by
          unfold t
          rw [← min_add_add_left]
          exact le_min (hl j) (ht j))
      _ = _ := by simp
  have h3 : (1+t)^m - 1 ≤ bound m L * s := by
    rw [← geom_sum_mul, add_sub_cancel_left]
    apply mul_le_mul _ (min_le_right _ _) ht0 (by linarith [bound_ge m L, sq_nonneg L])
    unfold bound
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity)
      (add_le_add_right (min_le_left _ _) _) _
  have hu : 1 ≤ Real.sqrt (∏ j, d j) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    simpa
  have hv : Real.sqrt (∏ j, d j) ≤ (∏ j, d j) :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hi := hd i
  have hp : 0 < d i := by linarith
  have hc : s ≤ bound m L * s := le_mul_of_one_le_left hs (by linarith [bound_ge m L, sq_nonneg L])
  rw [← div_eq_mul_inv, div_sub_one hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  apply le_trans _ (le_mul_of_one_le_right (hs.trans hc) hi)
  rw [abs_le]
  constructor <;> linarith [ht i]

lemma hs_sq {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (A : V →ₗ[ℝ] W) :
    hs A ^ 2 = ∑ i, ‖A (b i)‖ ^ 2 := by
  unfold hs
  simp only [pair_sum b, real_inner_self_eq_norm_sq]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma diagonal (A : V →ₗ[ℝ] W) (hm : Module.finrank ℝ V = m) :
    ∃ b : OrthonormalBasis (Fin m) ℝ V, ∃ d : Fin m → ℝ,
      (gram A).det = ∏ i, d i ∧ (∀ i, gram A (b i) = d i • b i) ∧
      ∀ i, d i = 1 + ‖A (b i)‖ ^ 2 := by
  let b := (symmetric A).eigenvectorBasis hm
  let d := (symmetric A).eigenvalues hm
  have he : ∀ i, gram A (b i) = d i • b i := by
    intro i
    simpa [b,d] using (symmetric A).apply_eigenvectorBasis hm i
  refine ⟨b,d, ?_, he, ?_⟩
  · simpa [d] using (symmetric A).det_eq_prod_eigenvalues hm
  intro i
  have h := congrArg (fun y => ⟪b i,y⟫_ℝ) (he i)
  simp only [gram, LinearMap.add_apply, id_apply, comp_apply, inner_add_right,
    adjoint_inner_right, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one,
    one_pow, mul_one] at h
  exact h.symm

private lemma quantitative (A : V →ₗ[ℝ] W) (hm : Module.finrank ℝ V = m)
    {B : Module.End ℝ V} (hB : B.comp (gram A) = LinearMap.id)
    {L : ℝ} (hL : ‖A.toContinuousLinearMap‖ ≤ L) :
    hs A ^ 2 ≤ bound m L * pair (A.comp B) A ∧
    hs (Real.sqrt (gram A).det • A.comp B - A) ≤ bound m L * hs A ^ 3 := by
  obtain ⟨b,d,hdet,he,hd⟩ := diagonal A hm
  have h1 (i) : 1 ≤ d i := by rw [hd]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hl (i) : d i ≤ 1 + L^2 := by
    have h : ‖A (b i)‖ ≤ L := by
      have h0 := (A.toContinuousLinearMap.le_opNorm (b i)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
      rw [b.norm_eq_one, mul_one] at h0
      exact h0
    rw [hd]
    gcongr
  have ht (i) : d i ≤ 1 + hs A ^ 2 := by
    rw [hd, hs_sq b]
    exact add_le_add_right (Finset.single_le_sum (f := fun j => ‖A (b j)‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)) _
  have hb (i) : B (b i) = (d i)⁻¹ • b i := by
    have hi : d i ≠ 0 := by linarith [h1 i]
    have hh := LinearMap.congr_fun hB (b i)
    rw [comp_apply, he, map_smul, id_apply] at hh
    exact (inv_smul_smul₀ hi (B (b i))).symm.trans (by rw [hh])
  have hc : 0 < bound m L := by linarith [bound_ge m L, sq_nonneg L]
  constructor
  · rw [hs_sq b, pair_sum b, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [comp_apply, hb, map_smul, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← mul_assoc, ← div_eq_mul_inv]
    exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_div (by linarith [h1 i] : 0 < d i)).mpr
      ((hl i).trans (bound_ge m L)))
  · have ha : 0 ≤ hs A := Real.sqrt_nonneg _
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs_sq b, hdet]
    calc
      _ ≤ ∑ i, (bound m L * hs A ^ 2)^2 * ‖A (b i)‖^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [LinearMap.sub_apply, LinearMap.smul_apply, comp_apply, hb, map_smul, smul_smul,
          show ∀ r : ℝ, r • A (b i) - A (b i) = (r - 1) • A (b i) by
            intro r; rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (scalar (sq_nonneg _) d h1 hl ht i) 2) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, ← hs_sq b]; ring

theorem prove_estimates : estimates := by
  intro m L
  have hc : 0 < bound m L := by linarith [bound_ge m L, sq_nonneg L]
  refine ⟨bound m L, hc, ?_⟩
  intro N P A
  obtain ⟨B,h,h'⟩ := inverse_exists A
  have hm : Module.finrank ℝ (planeSubspace P) = m := P.property.2
  refine ⟨B,h,h',?_, fun hL => (quantitative A hm h hL).2⟩
  intro S hS
  have hg := gap_graph P S h hS
  constructor
  · rw [hg, pair, adjoint_comp, adj_inv h, comp_assoc, trace_comp_comm' (adjoint A),
      ← comp_assoc B, trace_comp_comm' B]
  · intro hL
    have hh := (quantitative A hm h hL).1
    rw [← hg] at hh
    linarith [sq_nonneg (hs A)]

end A056.GraphTrace
