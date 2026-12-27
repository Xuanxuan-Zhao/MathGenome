import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Attainment
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_BM_METRIC
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace JointAnalysis.AN08.BM
universe u v w x y

theorem attained : Spec.attainmentType.{u,v,w} := @attainment
theorem coverage : Spec.coordinatesType.{u,v} := @coordinates

variable {K : Type u} [RCLike K]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace K E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace K F]
    {G : Type x} [NormedAddCommGroup G] [NormedSpace K G]
    {H : Type y} [NormedAddCommGroup H] [NormedSpace K H]

theorem distance_le (T : E ≃L[K] F) :
    distance K E F ≤ ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ := by
  unfold distance
  refine csInf_le ?_ ⟨T, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨U, rfl⟩
  exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

section
variable [FiniteDimensional K E] [Nontrivial E]
    [FiniteDimensional K F] [Nontrivial F]
    [FiniteDimensional K G] [Nontrivial G]
    [FiniteDimensional K H] [Nontrivial H]

theorem distance_pos (h : Module.finrank K E = Module.finrank K F) :
    0 < distance K E F := zero_lt_one.trans_le (attainment h).1

private theorem reverse_le (h : Module.finrank K E = Module.finrank K F) :
    distance K F E ≤ distance K E F := by
  obtain ⟨T, a, b⟩ := (attainment h).2
  simpa only [ContinuousLinearEquiv.symm_symm, a, b, mul_one] using distance_le T.symm

theorem distance_comm (h : Module.finrank K E = Module.finrank K F) :
    distance K E F = distance K F E := le_antisymm (reverse_le h.symm) (reverse_le h)

theorem distance_triangle (h : Module.finrank K E = Module.finrank K F)
    (k : Module.finrank K F = Module.finrank K G) :
    distance K E G ≤ distance K E F * distance K F G := by
  obtain ⟨T, a, b⟩ := (attainment h).2
  obtain ⟨U, c, d⟩ := (attainment k).2
  apply (distance_le (T.trans U)).trans
  have f := U.toContinuousLinearMap.opNorm_comp_le T.toContinuousLinearMap
  have g := T.symm.toContinuousLinearMap.opNorm_comp_le U.symm.toContinuousLinearMap
  rw [a, c, one_mul] at f
  rw [b, d] at g
  exact (mul_le_mul f g (norm_nonneg _) zero_le_one).trans (one_mul _).le

theorem distance_isometry (e : E ≃ₗᵢ[K] F) : distance K E F = 1 := by
  refine le_antisymm ((distance_le e.toContinuousLinearEquiv).trans ?_)
    (attainment e.toLinearEquiv.finrank_eq).1
  exact (mul_le_mul e.norm_toContinuousLinearMap.le e.symm.norm_toContinuousLinearMap.le
    (norm_nonneg _) zero_le_one).trans (one_mul _).le

private theorem transport_le (h : Module.finrank K E = Module.finrank K F)
    (e : E ≃ₗᵢ[K] G) (f : F ≃ₗᵢ[K] H) : distance K E F ≤ distance K G H := by
  have a := e.toLinearEquiv.finrank_eq
  have b := f.toLinearEquiv.finrank_eq
  have t := distance_triangle a (a.symm.trans h)
  have s := distance_triangle (a.symm.trans (h.trans b)) b.symm
  rw [distance_isometry e, one_mul] at t
  rw [distance_isometry f.symm, mul_one] at s
  exact t.trans s

theorem distance_congr (h : Module.finrank K E = Module.finrank K F)
    (e : E ≃ₗᵢ[K] G) (f : F ≃ₗᵢ[K] H) : distance K E F = distance K G H :=
  le_antisymm (transport_le h e f) (transport_le
    (e.toLinearEquiv.finrank_eq.symm.trans (h.trans f.toLinearEquiv.finrank_eq)) e.symm f.symm)

theorem coordinate_distance {n : ℕ} [NeZero n] (p q : CoordinateNorm K n)
    (e : p.Space ≃ₗᵢ[K] E) (f : q.Space ≃ₗᵢ[K] F) :
    distance K p.Space q.Space = distance K E F :=
  distance_congr (p.finrank_space.trans q.finrank_space.symm) e f

theorem isometry_of_log_zero (h : Module.finrank K E = Module.finrank K F)
    (hz : Real.log (distance K E F) = 0) : Nonempty (E ≃ₗᵢ[K] F) := by
  have hd := Real.exp_log (distance_pos h)
  rw [hz, Real.exp_zero] at hd
  obtain ⟨T, a, b⟩ := (attainment h).2
  rw [← hd] at b
  refine ⟨{ toLinearEquiv := T.toLinearEquiv, norm_map' := ?_ }⟩
  intro z
  obtain ⟨l, r⟩ := bounds T a.le b.le z
  rw [one_mul] at r
  exact le_antisymm l r
end

theorem invariant : Spec.invariantType.{u,v,w} := by
  intro K _ E _ _ _ _ F _ _ _ _ n _ p q e f
  exact coordinate_distance p q e f

theorem metric : Spec.metricType.{u} := by
  intro K _ n _
  let s := CoordinateNorm.isometrySetoid K n
  let D : Quotient s → Quotient s → ℝ :=
    Quotient.lift₂ (fun p q : CoordinateNorm K n => Real.log (distance K p.Space q.Space))
      (by
        intro p q r t hp hq
        obtain ⟨e⟩ := (show Nonempty (p.Space ≃ₗᵢ[K] r.Space) from hp)
        obtain ⟨f⟩ := (show Nonempty (q.Space ≃ₗᵢ[K] t.Space) from hq)
        exact congrArg Real.log (coordinate_distance p q e f))
  have dim (p q : CoordinateNorm K n) : Module.finrank K p.Space = Module.finrank K q.Space :=
    p.finrank_space.trans q.finrank_space.symm
  let m : MetricSpace (Quotient s) := {
    dist := D
    dist_self := by
      intro a
      refine Quotient.inductionOn a fun p => ?_
      change Real.log (distance K p.Space p.Space) = 0
      rw [distance_isometry (LinearIsometryEquiv.refl K p.Space), Real.log_one]
    dist_comm := by
      intro a b
      refine Quotient.inductionOn₂ a b fun p q => ?_
      exact congrArg Real.log (distance_comm (dim p q))
    dist_triangle := by
      intro a b c
      refine Quotient.inductionOn₃ a b c fun p q r => ?_
      have h := Real.log_le_log (distance_pos (dim p r))
        (distance_triangle (dim p q) (dim q r))
      rw [Real.log_mul (distance_pos (dim p q)).ne' (distance_pos (dim q r)).ne'] at h
      exact h
    eq_of_dist_eq_zero := by
      intro a b
      refine Quotient.inductionOn₂ a b fun p q h => ?_
      exact Quotient.sound (isometry_of_log_zero (dim p q) h) }
  exact ⟨m, fun _ _ => rfl⟩

theorem dual_finrank (K : Type u) [RCLike K] (E : Type v)
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] :
    Module.finrank K (E →L[K] K) = Module.finrank K E :=
  (LinearMap.toContinuousLinearMap (𝕜 := K) (E := E) (F' := K)).finrank_eq.symm.trans
    Subspace.dual_finrank_eq

def bidualEquiv (K : Type u) [RCLike K] (E : Type v)
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] :
    E ≃ₗᵢ[K] ((E →L[K] K) →L[K] K) := by
  let i : E →ₗᵢ[K] ((E →L[K] K) →L[K] K) := NormedSpace.inclusionInDoubleDualLi K
  exact LinearIsometryEquiv.ofSurjective i
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := i.toLinearMap)
      ((dual_finrank K (E →L[K] K)).trans (dual_finrank K E)).symm).mp i.injective)

private theorem adjoint_bound (T : E ≃L[K] F) :
    ‖(T.arrowCongr (ContinuousLinearEquiv.refl K K)).toContinuousLinearMap‖ ≤
      ‖T.symm.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  rw [mul_comm]
  exact f.opNorm_comp_le T.symm.toContinuousLinearMap

theorem dual_le [FiniteDimensional K E] [Nontrivial E] [FiniteDimensional K F] [Nontrivial F]
    (h : Module.finrank K E = Module.finrank K F) :
    distance K (E →L[K] K) (F →L[K] K) ≤ distance K E F := by
  obtain ⟨T, a, b⟩ := (attainment h).2
  apply (distance_le (T.arrowCongr (ContinuousLinearEquiv.refl K K))).trans
  have t := mul_le_mul (adjoint_bound T) (adjoint_bound T.symm)
    (norm_nonneg (T.symm.arrowCongr (ContinuousLinearEquiv.refl K K)).toContinuousLinearMap) (norm_nonneg T.symm.toContinuousLinearMap)
  rw [ContinuousLinearEquiv.symm_symm, a, b, mul_one] at t
  exact t

private theorem dual_nontrivial (K : Type u) [RCLike K] (E : Type v)
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] [Nontrivial E] :
    Nontrivial (E →L[K] K) := by
  apply (Module.finrank_pos_iff (R := K)).mp
  rw [dual_finrank]
  exact Module.finrank_pos_iff.mpr inferInstance

theorem dual {K : Type u} [RCLike K]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] [Nontrivial E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F] [Nontrivial F]
    (h : Module.finrank K E = Module.finrank K F) :
    distance K (E →L[K] K) (F →L[K] K) = distance K E F := by
  have := dual_nontrivial K E
  have := dual_nontrivial K F
  have := dual_nontrivial K (E →L[K] K)
  have := dual_nontrivial K (F →L[K] K)
  refine le_antisymm (dual_le h) ?_
  exact (distance_congr h (bidualEquiv K E) (bidualEquiv K F)).le.trans
    (dual_le ((dual_finrank K E).trans (h.trans (dual_finrank K F).symm)))

end JointAnalysis.AN08.BM
