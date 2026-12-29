import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodyPolar
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GNearest

open scoped RealInnerProductSpace
open Metric
universe u
namespace A056.Geometry
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {K L : Set V}

theorem diamondPolar_antitone (h : K ⊆ L) : diamondPolar L ⊆ diamondPolar K :=
  fun _ hy x hx => hy x (h hx)

private lemma radial_point {r : ℝ} (hr : 0 < r) {y : V} (hy : 0 < ‖y‖) :
    ∃ x ∈ closedBall (0 : V) r, ⟪y, x⟫ = ‖y‖ * r := by
  refine ⟨(r / ‖y‖) • y, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hy), div_mul_cancel₀ _ hy.ne']
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      div_mul_cancel₀ _ hy.ne', mul_comm]

theorem diamondPolar_bounds {r R : ℝ} (hr : 0 < r) (hle : r ≤ R)
    (hi : closedBall 0 r ⊆ K) (ho : K ⊆ closedBall 0 R) :
    closedBall 0 R⁻¹ ⊆ diamondPolar K ∧ diamondPolar K ⊆ closedBall 0 r⁻¹ := by
  have hR := hr.trans_le hle
  constructor
  · intro y hy x hx
    have h := ho hx
    rw [mem_closedBall, dist_zero_right] at hy h
    exact (real_inner_le_norm y x).trans ((mul_le_mul hy h (norm_nonneg _) (inv_pos.mpr hR).le).trans
      (inv_mul_cancel₀ hR.ne').le)
  · intro y hy
    rw [mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ hr]
    rcases (norm_nonneg y).eq_or_lt with h | h
    · simp [← h]
    obtain ⟨x, hx, he⟩ := radial_point hr h
    exact he ▸ hy x (hi hx)

theorem isClosed_diamondPolar (K : Set V) : IsClosed (diamondPolar K) := by
  have eq : diamondPolar K = ⋂ x ∈ K, {y : V | ⟪y, x⟫ ≤ 1} := by
    ext y
    simp [diamondPolar]
  rw [eq]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem convex_diamondPolar (K : Set V) : Convex ℝ (diamondPolar K) := by
  intro y hy z hz a b ha hb hab x hx
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simpa [hab] using add_le_add (mul_le_mul_of_nonneg_left (hy x hx) ha)
    (mul_le_mul_of_nonneg_left (hz x hx) hb)

variable [FiniteDimensional ℝ V]

theorem diamondPolar_image (T : V ≃ₗ[ℝ] V) (K : Set V) :
    diamondPolar (T '' K) = (LinearMap.adjoint T.symm.toLinearMap) '' diamondPolar K := by
  ext y
  constructor
  · intro hy
    refine ⟨LinearMap.adjoint T.toLinearMap y, ?_, ?_⟩
    · intro x hx
      rw [LinearMap.adjoint_inner_left]
      exact hy _ ⟨x, hx, rfl⟩
    · apply ext_inner_right ℝ
      intro x
      simp only [LinearMap.adjoint_inner_left, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  · rintro ⟨z, hz, rfl⟩ _ ⟨x, hx, rfl⟩
    rw [LinearMap.adjoint_inner_left, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact hz x hx

theorem diamondPolar_body {K : Set V} (hc : IsCompact K) (hv : Convex ℝ K) (h0 : (0 : V) ∈ interior K) :
    (∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ closedBall 0 r ⊆ K ∧ K ⊆ closedBall 0 R) ∧
    IsClosed (diamondPolar K) ∧ Convex ℝ (diamondPolar K) ∧
    IsCompact (diamondPolar K) ∧ (0 : V) ∈ interior (diamondPolar K) ∧
    diamondPolar (diamondPolar K) = K := by
  obtain ⟨r, hr, hi⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨R, hR, ho⟩ := hc.isBounded.subset_closedBall_lt r 0
  obtain ⟨hin, hout⟩ := diamondPolar_bounds hr hR.le hi ho
  refine ⟨⟨r, R, hr, hR.le, hi, ho⟩, isClosed_diamondPolar K, convex_diamondPolar K,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_diamondPolar K) hout,
    mem_interior_iff_mem_nhds.mpr (nhds_basis_closedBall.mem_iff.mpr
      ⟨R⁻¹, inv_pos.mpr (hr.trans hR), hin⟩), Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    by_contra h
    obtain ⟨p, ⟨hp, hm⟩, _⟩ := existsUnique_nearest ⟨0, interior_subset h0⟩ hc.isClosed hv z
    obtain ⟨hg, gap, pos⟩ := nearest_gap hv h hp hm
    rw [hg.csSup_eq] at gap
    have hlt : ⟪z - p, p⟫ < ⟪z - p, z⟫ := sub_pos.mp (gap.symm ▸ pos)
    have hn : 0 < ‖z - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => h (e.symm ▸ hp)))
    obtain ⟨x, hx, he⟩ := radial_point hr hn
    have hpos : 0 < ⟪z - p, p⟫ :=
      lt_of_lt_of_le (he.symm ▸ mul_pos hn hr : 0 < ⟪z - p, x⟫) (hg.2 ⟨x, hi hx, rfl⟩)
    have hy : ⟪z - p, p⟫⁻¹ • (z - p) ∈ diamondPolar K := by
      intro w hw
      rw [real_inner_smul_left, inv_mul_le_one₀ hpos]
      exact hg.2 ⟨w, hw, rfl⟩
    have bad := hz _ hy
    rw [real_inner_comm, real_inner_smul_left, inv_mul_le_one₀ hpos] at bad
    exact hlt.not_ge bad
  · intro z hz y hy
    rw [real_inner_comm]
    exact hy z hz

end A056.Geometry
