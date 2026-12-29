import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ConvexSeparation
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Topology

namespace JointExpansions.AN16.ConvexSeparation
open JointExpansions.AN19 (E dot)
variable {n : ℕ} {K : Set (E n)}

private theorem maximum (h : IsSupportSet K) (w : E n) :
    IsGreatest ((fun p => dot p w) '' K) (supportFunction K w) := by
  have hc : Continuous (fun p => dot p w) := continuous_id.inner continuous_const
  exact (h.2.1.image hc).isGreatest_sSup (h.1.image _)

theorem projectionImage (h : IsSupportSet K) (w : E n) :
    (fun p => dot p w) '' K = supportInterval K w := by
  have hc : Continuous (fun p => dot p w) := continuous_id.inner continuous_const
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    refine ⟨neg_le.mp ?_, (maximum h w).2 ⟨p,hp,rfl⟩⟩
    simpa [dot] using (show dot p (-w) ≤ supportFunction K (-w) from
      (maximum h (-w)).2 ⟨p,hp,rfl⟩)
  · apply (h.2.2.isPreconnected.image _ hc.continuousOn).Icc_subset _ (maximum h w).1
    obtain ⟨p,hp,he⟩ := (maximum h (-w)).1
    exact ⟨p,hp,by rw [← he]; simp [dot]⟩

theorem continuousSupport (h : IsSupportSet K) : Continuous (supportFunction K) := by
  obtain ⟨C,hC⟩ := h.2.1.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨q,hq⟩ := h.1
  let L : NNReal := ⟨C, (norm_nonneg q).trans (hC q hq)⟩
  have bound (u v : E n) : supportFunction K u - supportFunction K v ≤ C * dist u v := by
    obtain ⟨p,hp,he⟩ := (maximum h u).1
    have hv : dot p v ≤ supportFunction K v := (maximum h v).2 ⟨p,hp,rfl⟩
    rw [← he, dist_eq_norm]
    apply (sub_le_sub_left hv _).trans
    unfold dot
    rw [← inner_sub_right]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC p hp) (norm_nonneg _))
  apply LipschitzWith.continuous (K := L)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨bound u v, by rw [dist_comm]; exact bound v u⟩

theorem nearestSeparation (h : IsSupportSet K) (y : E n) (hy : y ∉ K) :
    ∃ x ∈ K, (∀ p ∈ K, ‖y - x‖ ≤ ‖y - p‖) ∧
      let e := ‖y - x‖⁻¹ • (y - x)
      ‖e‖ = 1 ∧ supportFunction K e = dot x e ∧ supportFunction K e < dot y e := by
  obtain ⟨x,hx,hm⟩ := exists_norm_eq_iInf_of_complete_convex h.1 h.2.1.isComplete h.2.2 y
  have hd : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; contradiction))
  let e := ‖y - x‖⁻¹ • (y - x)
  have upper (p : E n) (hp : p ∈ K) : dot p e ≤ dot x e := by
    rw [← sub_nonpos, dot, dot, ← inner_sub_left, real_inner_comm, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      ((norm_eq_iInf_iff_real_inner_le_zero h.2.2 hx).mp hm p hp)
  have he : supportFunction K e = dot x e := by
    obtain ⟨p,hp,hp'⟩ := (maximum h e).1
    exact le_antisymm (hp' ▸ upper p hp) ((maximum h e).2 ⟨x,hx,rfl⟩)
  refine ⟨x,hx,?_,?_,he,?_⟩
  · intro p hp
    rw [hm]
    exact ciInf_le ⟨0, by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩ (⟨p,hp⟩ : K)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hd.ne']
  · change supportFunction K e < dot y e
    rw [he, ← sub_pos, dot, dot, ← inner_sub_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    positivity

theorem separatingBall (h : IsSupportSet K) (y : E n) (hy : y ∉ K) :
    ∃ x ∈ K, (∀ p ∈ K, ‖y - x‖ ≤ ‖y - p‖) ∧
      ∃ M : ℝ, IsGreatest ((fun p => ‖p - x‖ ^ 2) '' K) M ∧
        ∃ t : ℝ, 0 < t ∧
          let e := ‖y - x‖⁻¹ • (y - x)
          let B := Metric.closedBall (x - t • e) (Real.sqrt (t ^ 2 + M))
          K ⊆ B ∧ y ∉ B := by
  obtain ⟨x,hx,hm,hu,he,hs⟩ := nearestSeparation h y hy
  let e := ‖y - x‖⁻¹ • (y - x)
  have gap : 0 < dot y e - dot x e := sub_pos.mpr (he ▸ hs)
  have hc : Continuous (fun p : E n => ‖p - x‖ ^ 2) := by fun_prop
  let M := sSup ((fun p => ‖p - x‖ ^ 2) '' K)
  have hM : IsGreatest ((fun p => ‖p - x‖ ^ 2) '' K) M :=
    (h.2.1.image hc).isGreatest_sSup (h.1.image _)
  have h0 : 0 ≤ M := (sq_nonneg ‖x - x‖).trans (hM.2 ⟨x,hx,rfl⟩)
  let t := (M + 1) / (dot y e - dot x e)
  have ht : 0 < t := div_pos (by positivity) gap
  have ht' : t * (dot y e - dot x e) = M + 1 := div_mul_cancel₀ _ gap.ne'
  have expansion (p : E n) :
      dist p (x - t • e) ^ 2 = ‖p - x‖ ^ 2 + 2 * (t * (dot p e - dot x e)) + t ^ 2 := by
    change ‖e‖ = 1 at hu
    rw [dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm, norm_add_sq_real,
      real_inner_smul_right, inner_sub_left, norm_smul, hu, Real.norm_of_nonneg ht.le, mul_one]
    rfl
  refine ⟨x,hx,hm,M,hM,t,ht,?_,?_⟩
  · intro p hp
    have hp' : dot p e ≤ supportFunction K e := (maximum h e).2 ⟨p,hp,rfl⟩
    have hneg := mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (hp'.trans he.le))
    have hb : ‖p - x‖ ^ 2 ≤ M := hM.2 ⟨p,hp,rfl⟩
    apply Metric.mem_closedBall.mpr
    apply Real.le_sqrt_of_sq_le
    rw [expansion]
    linarith
  · rw [Metric.mem_closedBall, not_le, Real.sqrt_lt (by positivity) dist_nonneg, expansion, ht']
    linarith [sq_nonneg ‖y - x‖]

theorem closedBallIntersection (h : IsSupportSet K) :
    K = ⋂₀ {B | ∃ (c : E n) (r : ℝ), B = Metric.closedBall c r ∧ K ⊆ B} := by
  apply Set.Subset.antisymm
  · rintro y hy
    apply Set.mem_sInter.mpr
    rintro B ⟨c,r,_,hb⟩
    exact hb hy
  · intro y hy
    by_contra hn
    obtain ⟨x,_,_,M,_,t,_,hb,ho⟩ := separatingBall h y hn
    exact ho (Set.mem_sInter.mp hy _ ⟨_,_,rfl,hb⟩)

end JointExpansions.AN16.ConvexSeparation
