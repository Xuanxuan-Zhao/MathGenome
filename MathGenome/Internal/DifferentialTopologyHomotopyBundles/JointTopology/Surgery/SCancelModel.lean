import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRound

/-! Public local model for geometric cancellation (TOP02-6-A1). -/
noncomputable section
namespace JointTopology.SCancelModel

abbrev Point : CancelData.PointType := @CancelData.Point

abbrev Width : CancelData.WidthType := @CancelData.Width

abbrev Radius : CancelData.RadiusType := @CancelData.Radius

abbrev M : CancelData.MType := @CancelData.M

abbrev Y : CancelData.YType := @CancelData.Y

abbrev P : CancelData.PType := @CancelData.P

abbrev H : CancelData.HType := @CancelData.H

abbrev Q : CancelData.QType := @CancelData.Q

abbrev B : CancelData.BType := @CancelData.B

abbrev firstRegion : CancelData.firstRegionType := @CancelData.firstRegion

abbrev secondRegion : CancelData.secondRegionType := @CancelData.secondRegion

abbrev V : CancelData.VType := @CancelData.V

/-- The rounding parameter in the model is supplied by the upstream theorem. -/
theorem rounding : DRound.Rounding := DRound.exists_rounding

variable {k q : ℕ} [NeZero k] [NeZero q]

theorem outer_mem_iff (r : DRound.Rounding) (e e' : Width) (δ : Radius)
    (p : Point k q) (hp : 3 < Y p) :
    p ∈ secondRegion r e e' δ ↔ p ∈ firstRegion r e := by
  change (if Y p ≤ 3 then 0 ≤ M r e' (H r e p) (Q δ p)
          else p ∈ firstRegion r e) ↔ _
  rw [ite_eq_right (not_le.mpr hp)]

/-- The entire family of specified slices is included after rounding. -/
theorem slice_mem (r : DRound.Rounding) (e e' : Width) (δ : Radius)
    (z : HandleData.V q) (hz : ‖z‖ ≤ δ.val)
    (x : HandleData.V k × ℝ) (hx : x ∈ B r e z) :
    (x.1, x.2, z) ∈ secondRegion r e e' δ := by
  let p : Point k q := (x.1, x.2, z)
  change if Y p ≤ 3 then 0 ≤ M r e' (H r e p) (Q δ p)
         else p ∈ firstRegion r e
  rw [ite_eq_left hx.1]
  have hQ : 0 ≤ Q δ p := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg z) hz 2)
  exact (hQ.trans (le_max_right _ _)).trans
    ((r e'.val e'.property).choose_spec.2.2.2.2 (H r e p) (Q δ p)).1

end JointTopology.SCancelModel
