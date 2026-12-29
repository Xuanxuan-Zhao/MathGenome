import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GNearest
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {C : Set V}

theorem nearest_iff (hC : Convex ℝ C) (z p : V) :
    (p ∈ C ∧ ‖z - p‖ = ⨅ x : C, ‖z - x.val‖) ↔
    (p ∈ C ∧ ∀ x ∈ C, ⟪z - p, x - p⟫ ≤ 0) :=
  and_congr_right fun hp => norm_eq_iInf_iff_real_inner_le_zero hC hp

theorem existsUnique_nearest [FiniteDimensional ℝ V] {S : Set V}
    (hne : S.Nonempty) (hclosed : IsClosed S) (hS : Convex ℝ S) (z : V) :
    ∃! p : V, p ∈ S ∧ ‖z - p‖ = ⨅ x : S, ‖z - x.val‖ := by
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hS z
  refine ⟨p, ⟨hp, hmin⟩, ?_⟩
  rintro q ⟨hq, hqmin⟩
  have a := (norm_eq_iInf_iff_real_inner_le_zero hS hp).mp hmin q hq
  have b := (norm_eq_iInf_iff_real_inner_le_zero hS hq).mp hqmin p hp
  rw [← neg_sub q p, inner_neg_right, neg_nonpos] at b
  have h : ⟪q - p, q - p⟫ ≤ 0 := by
    calc
      _ = ⟪(z - p) - (z - q), q - p⟫ := by rw [sub_sub_sub_cancel_left]
      _ ≤ 0 := by rw [inner_sub_left]; exact sub_nonpos.mpr (a.trans b)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (le_antisymm h real_inner_self_nonneg))

theorem nearest_gap (hC : Convex ℝ C) {z p : V} (hz : z ∉ C) (hp : p ∈ C)
    (hmin : ‖z - p‖ = ⨅ x : C, ‖z - x.val‖) :
    IsGreatest ((fun x => ⟪z - p, x⟫) '' C) ⟪z - p, p⟫ ∧
    ⟪z - p, z⟫ - sSup ((fun x => ⟪z - p, x⟫) '' C) = ‖z - p‖ ^ 2 ∧
    0 < ‖z - p‖ ^ 2 := by
  have hg : IsGreatest ((fun x => ⟪z - p, x⟫) '' C) ⟪z - p, p⟫ := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h := (norm_eq_iInf_iff_real_inner_le_zero hC hp).mp hmin x hx
    rwa [inner_sub_right, sub_nonpos] at h
  refine ⟨hg, ?_, pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (show z ≠ p from fun e => hz (e.symm ▸ hp)))) 2⟩
  rw [hg.csSup_eq, ← inner_sub_right, real_inner_self_eq_norm_sq]

end A056.Geometry
