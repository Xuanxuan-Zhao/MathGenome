import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GContactSeparation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C03_01
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex

noncomputable section
open scoped RealInnerProductSpace
open InnerProductSpace Set
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section
variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private theorem compactHull {T : Set W} (hT : IsCompact T) :
    IsCompact (convexHull ℝ T) := by
  rcases T.eq_empty_or_nonempty with rfl | ht
  · simp
  let F (m : ℕ) := (fun p : (Fin m → ℝ) × (Fin m → W) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin m) ×ˢ {z : Fin m → W | ∀ i, z i ∈ T})
  have he : convexHull ℝ T = ⋃ m ∈ Iic (affineDim T + 1), F m := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, hi, z, w, hz, _, hb, hw, hs, he⟩ := caratheodoryAffineDim ht hx
      let e := (Fintype.equivFin ι).symm
      refine mem_iUnion₂.mpr ⟨Fintype.card ι, hb, (w ∘ e, z ∘ e), ?_, ?_⟩
      · exact ⟨⟨fun i => (hw _).le, (e.sum_comp w).trans hs⟩, fun i => hz ⟨e i, rfl⟩⟩
      · exact (e.sum_comp (fun i => w i • z i)).trans he
    · intro hx
      obtain ⟨m, _, ⟨w,z⟩, ⟨⟨hw, hs⟩,hz⟩, rfl⟩ := mem_iUnion₂.mp hx
      exact (convex_convexHull ℝ T).sum_mem (fun i _ => hw i) hs
        (fun i _ => subset_convexHull ℝ T (hz i))
  rw [he]
  apply (finite_Iic _).isCompact_biUnion
  intro m _
  exact ((isCompact_stdSimplex ℝ (Fin m)).prod
    (isCompact_pi_infinite (fun _ : Fin m => hT))).image (by fun_prop)

private theorem closedHull {T : Set W} (hT : IsCompact T) (l : W →ₗ[ℝ] ℝ)
    (hl : ∀ x ∈ T, l x = 1) : IsClosed (PointedCone.hull ℝ T : Set W) := by
  let K := convexHull ℝ T
  have : CompactSpace K := isCompact_iff_compactSpace.mp (compactHull hT)
  let D := {p : W × K | 0 ≤ l p.1 ∧ l p.1 • (p.2 : W) = p.1}
  have hc := l.continuous_of_finiteDimensional
  have hd : IsClosed D := (isClosed_le continuous_const (hc.comp continuous_fst)).inter
    (isClosed_eq ((hc.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)) continuous_fst)
  suffices (PointedCone.hull ℝ T : Set W) = {0} ∪ Prod.fst '' D by
    rw [this]
    exact isClosed_singleton.union (isClosedMap_fst_of_compactSpace D hd)
  ext x
  constructor
  · intro hx
    obtain ⟨c, hs, hn, rfl⟩ := PointedCone.mem_hull_set.mp hx
    unfold Finsupp.sum
    by_cases h : c.support.Nonempty
    · have hp := Finset.sum_pos (s := c.support) (f := fun i => c i)
        (fun i hi => lt_of_le_of_ne (hn i) (Finsupp.mem_support_iff.mp hi).symm) h
      have hm : c.support.centerMass c id ∈ K :=
        Finset.centerMass_mem_convexHull _ (fun i _ => hn i) hp (fun i hi => hs hi)
      have he : l (∑ i ∈ c.support, c i • i) = ∑ i ∈ c.support, c i := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i hi => by simp [hl i (hs hi)]
      refine Or.inr ⟨(∑ i ∈ c.support, c i • i, ⟨_, hm⟩), ?_, rfl⟩
      change 0 ≤ l (∑ i ∈ c.support, c i • i) ∧ l (∑ i ∈ c.support, c i • i) • c.support.centerMass c id = ∑ i ∈ c.support, c i • i
      rw [he, Finset.centerMass, smul_inv_smul₀ hp.ne']
      exact ⟨hp.le, rfl⟩
    · left
      simp [Finset.not_nonempty_iff_eq_empty.mp h]
  · rintro (rfl | ⟨⟨y,z⟩, ⟨hn, he⟩, rfl⟩)
    · exact Submodule.zero_mem _
    · have hz : (z : W) ∈ PointedCone.hull ℝ T :=
        convexHull_min PointedCone.subset_hull (PointedCone.hull ℝ T).convex z.2
      exact he ▸ (PointedCone.hull ℝ T).smul_mem hn hz
end

theorem contactCone_closed (S : Set V) (hc : IsCompact S) (hu : ∀ x ∈ S, ‖x‖ = 1) :
    IsClosed (PointedCone.hull ℝ ((fun x : V => (rankOne ℝ x x, x)) '' S) :
      Set ((V →L[ℝ] V) × V)) := by
  let l : ((V →L[ℝ] V) × V) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ V).comp
    ((ContinuousLinearMap.coeLM ℝ).comp (LinearMap.fst ℝ _ _))
  have hcont : Continuous (fun x : V => (rankOne ℝ x x, x)) :=
    ((rankOne ℝ (E := V) (F := V)).continuous.clm_apply continuous_id).prodMk continuous_id
  apply closedHull (hc.image hcont) l
  rintro _ ⟨x,hx,rfl⟩
  change LinearMap.trace ℝ V (rankOne ℝ x x).toLinearMap = 1
  rw [trace_rankOne, real_inner_self_eq_norm_sq, hu x hx, one_pow]

private theorem moment_of_mem (S : Set V)
    (hx : (ContinuousLinearMap.id ℝ V, (0 : V)) ∈
      PointedCone.hull ℝ ((fun x : V => (rankOne ℝ x x, x)) '' S)) :
    HasMomentDecomposition S := by
  classical
  obtain ⟨c, hs, hn, he⟩ := PointedCone.mem_hull_set.mp hx
  let e := (Fintype.equivFin ↥c.support).symm
  let z := fun i => (e i).val
  have hz (i) : (z i).2 ∈ S ∧ (z i).1 = rankOne ℝ (z i).2 (z i).2 := by
    have h : z i ∈ (fun x : V => (rankOne ℝ x x, x)) '' S := hs (e i).property
    obtain ⟨x, h, heq⟩ := h
    rw [← heq]
    exact ⟨h,rfl⟩
  have eq : ∑ i, c (z i) • z i = (ContinuousLinearMap.id ℝ V, (0 : V)) := by
    rw [← he, Finsupp.sum, Finset.sum_subtype c.support (fun _ => Iff.rfl)]
    exact e.sum_comp (fun i => c i.val • i.val)
  refine ⟨_, fun i => (z i).2, fun i => c (z i), fun i => ⟨(hz i).1,
    lt_of_le_of_ne (hn _) (Finsupp.mem_support_iff.mp (e i).property).symm⟩, ?_, ?_⟩
  · simpa [Prod.snd_sum] using congrArg Prod.snd eq
  · intro x
    have h := congrArg (fun p : (V →L[ℝ] V) × V => p.1 x) eq
    simpa [Prod.fst_sum, sum_apply, fun i => (hz i).2, smul_smul] using h

private theorem representFunctional (f : ((V →L[ℝ] V) × V) →L[ℝ] ℝ) :
    ∃ (A : V →ₗ[ℝ] V) (v : V), A.IsSymmetric ∧
      LinearMap.trace ℝ V A = f (ContinuousLinearMap.id ℝ V, 0) ∧
      ∀ x : V, ⟪x, A x⟫ + ⟪v,x⟫ = f (rankOne ℝ x x, x) := by
  let g := f.comp (ContinuousLinearMap.inl ℝ (V →L[ℝ] V) V)
  let v := (toDual ℝ V).symm (f.comp (ContinuousLinearMap.inr ℝ (V →L[ℝ] V) V))
  let b := fun x : V => (toDual ℝ V).symm (g.comp ((rankOne ℝ).flip x))
  have hb (x y : V) : ⟪b x,y⟫ = g (rankOne ℝ y x) := by
    unfold b
    rw [toDual_symm_apply]
    rfl
  let B : V →ₗ[ℝ] V :=
    { toFun := b
      map_add' := by
        intro x y
        apply ext_inner_right ℝ
        intro z
        simp only [inner_add_left, hb, map_add]
      map_smul' := by
        intro r x
        apply ext_inner_right ℝ
        intro z
        simp [real_inner_smul_left, hb] }
  let A := (2 : ℝ)⁻¹ • (B + LinearMap.adjoint B)
  have ha (x : V) : ⟪x, A x⟫ = g (rankOne ℝ x x) := by
    rw [← hb, show b x = B x from rfl]
    simp only [A, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_right,
      inner_add_right, LinearMap.adjoint_inner_right, real_inner_comm x (B x)]
    ring
  refine ⟨A,v,?_,?_,?_⟩
  · intro x y
    simp only [A, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, inner_add_right, LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right, add_comm]
  · let e := stdOrthonormalBasis ℝ V
    rw [LinearMap.trace_eq_sum_inner A e]
    simp_rw [ha]
    rw [← map_sum, e.sum_rankOne_eq_id]
    rfl
  · intro x
    rw [ha]
    change f (rankOne ℝ x x, 0) + ⟪(toDual ℝ V).symm _,x⟫ = _
    rw [toDual_symm_apply]
    change f (rankOne ℝ x x, 0) + f (0,x) = _
    rw [← map_add]
    simp

theorem contactSeparation (S : Set V) (hc : IsCompact S) (hu : ∀ x ∈ S, ‖x‖ = 1)
    (hm : ¬ HasMomentDecomposition S) :
    ∃ (A : V →ₗ[ℝ] V) (v : V), A.IsSymmetric ∧ 0 < LinearMap.trace ℝ V A ∧
      ∀ x ∈ S, ⟪x, A x⟫ + ⟪v, x⟫ < 0 := by
  let C := PointedCone.hull ℝ ((fun x : V => (rankOne ℝ x x, x)) '' S)
  have h : (ContinuousLinearMap.id ℝ V, (0 : V)) ∉ (C : Set _) :=
    fun hx => hm (moment_of_mem S hx)
  obtain ⟨f,t,ht,hf⟩ := geometric_hahn_banach_closed_point C.convex
    (contactCone_closed S hc hu) h
  change ((V →L[ℝ] V) × V) →L[ℝ] ℝ at f
  have ht0 : 0 < t := (map_zero f) ▸ ht 0 C.zero_mem
  obtain ⟨A,v,ha,htr,he⟩ := representFunctional f
  let n : ℝ := Module.finrank ℝ V
  have hn : 0 ≤ n := Nat.cast_nonneg _
  -- Test the strict separator on generators scaled by n+1. This lets us
  -- subtract t times the identity after rescaling, without dividing by n.
  refine ⟨(n+1) • A - t • LinearMap.id, (n+1) • v, ?_, ?_, ?_⟩
  · exact (ha.smul (c := n+1) rfl).sub
      (LinearMap.IsSymmetric.smul (c := t) rfl (fun _ _ => rfl))
  · rw [map_sub, map_smul, map_smul, LinearMap.trace_id, htr, smul_eq_mul, smul_eq_mul]
    change 0 < (n+1) * f (ContinuousLinearMap.id ℝ V, 0) - t * n
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hf.le)]
  · intro x hx
    have hxC : (rankOne ℝ x x,x) ∈ C := PointedCone.subset_hull ⟨x,hx,rfl⟩
    have hs := ht _ (C.smul_mem (show 0 ≤ n+1 by positivity) hxC)
    rw [map_smul, smul_eq_mul, ← he] at hs
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu x hx]
    linarith

end A056.Geometry
