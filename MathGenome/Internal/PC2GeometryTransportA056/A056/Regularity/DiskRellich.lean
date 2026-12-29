import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskRellich
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.RellichLebesgue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
open P102.U4 P102.U4.GraphPieces P102.Sobolev.Geometry
open P102.Fractional (IsBoundedLipschitzOpen)
open Metric Set MeasureTheory TopologicalSpace
open scoped NNReal ENNReal
namespace A056.Disk

variable {n : ℕ} {r : ℝ}

private def cap (r : ℝ) (x : Space n) : ℝ := -Real.sqrt (r^2 - ‖x‖^2)

private lemma cap_bounds (hr : 0 < r) {x : Space n} (hx : x ∈ ball 0 (r/2)) :
    cap r x ^ 2 = r^2 - ‖x‖^2 ∧ cap r x ≤ -(r/2) := by
  rw [mem_ball, dist_zero_right] at hx
  have h : (r/2)^2 ≤ r^2 - ‖x‖^2 := by nlinarith [norm_nonneg x]
  unfold cap
  exact ⟨by rw [neg_sq, Real.sq_sqrt (by nlinarith)],
    neg_le_neg (by simpa [Real.sqrt_sq (show 0 ≤ r/2 by positivity)] using Real.sqrt_le_sqrt h)⟩

private lemma cap_lip (hr : 0 < r) :
    LipschitzOnWith 1 (cap (n := n) r) (ball 0 (r/2)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  obtain ⟨ex,bx⟩ := cap_bounds hr hx
  obtain ⟨ey,by'⟩ := cap_bounds hr hy
  rw [mem_ball, dist_zero_right] at hx hy
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  apply le_of_mul_le_mul_right _ (show 0 < -(cap r x + cap r y) by linarith)
  calc
    _ = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
      rw [← abs_of_nonpos (show cap r x + cap r y ≤ 0 by linarith),
        ← abs_mul, ← abs_of_nonneg (show 0 ≤ ‖x‖ + ‖y‖ by positivity), ← abs_mul,
        show (cap r x - cap r y) * (cap r x + cap r y) =
          -((‖x‖ - ‖y‖) * (‖x‖ + ‖y‖)) by nlinarith, abs_neg]
    _ ≤ _ := mul_le_mul (abs_norm_sub_norm_le x y) (by linarith) (by positivity) (norm_nonneg _)

-- In the sheared cylinder the last coordinate detects the side and the boundary.
private lemma cap_dist (hr : 0 < r) (c : Ambient n)
    (e : Ambient n ≃ᵃⁱ[ℝ] Ambient n) (he : e 0 = c)
    (z : Ambient n) (hz : z ∈ cylinder 0 (r/2) (r/2)) :
    (e (shear (cap r) z) ∈ ball c r ↔ 0 < z.ofLp.2) ∧
    (e (shear (cap r) z) ∈ sphere c r ↔ z.ofLp.2 = 0) := by
  obtain ⟨hs,hb⟩ := cap_bounds hr hz.1
  have ht := hz.2.2
  rw [mem_ball, mem_sphere, ← he, e.isometry.dist_eq, dist_zero_right]
  have hd := WithLp.prod_norm_sq_eq_of_L2 (shear (cap r) z)
  change ‖shear (cap r) z‖ ^ 2 = ‖z.ofLp.1‖^2 + ‖cap r z.ofLp.1 + z.ofLp.2‖^2 at hd
  rw [Real.norm_eq_abs, sq_abs] at hd
  have h : (‖shear (cap r) z‖ - r) * (‖shear (cap r) z‖ + r) =
      z.ofLp.2 * (2 * cap r z.ofLp.1 + z.ofLp.2) := by nlinarith only [hd, hs]
  have hp : 0 < ‖shear (cap r) z‖ + r := by positivity
  have hn : 2 * cap r z.ofLp.1 + z.ofLp.2 < 0 := by linarith
  constructor
  · rw [← sub_neg, ← mul_lt_mul_iff_left₀ hp, zero_mul, h, mul_neg_iff]
    simp only [hn, hn.not_gt, and_true, and_false, or_false]
  · rw [← sub_eq_zero, ← mul_left_inj' hp.ne', zero_mul, h]
    simp only [mul_eq_zero, hn.ne, or_false]

private theorem ball_charts (c : Ambient n) (hr : 0 < r) :
    IsLipschitzOpen (ball c r) := by
  refine ⟨isOpen_ball, isBounded_ball, ?_⟩
  intro p hp
  rw [frontier_ball c hr.ne', mem_sphere, dist_eq_norm] at hp
  let v := graph (cap r) (0 : Space n)
  have hv : ‖v‖ = ‖p - c‖ := by
    rw [hp]
    have hv2 : ‖v‖ ^ 2 = r ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [v, graph, cap, Real.sqrt_sq hr.le]
    nlinarith [norm_nonneg v]
  -- Reflect the lower pole to the desired radial vector before translating.
  let L := (ℝ ∙ (v - (p - c)))ᗮ.reflection
  let e := L.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ c)
  have he : e 0 = c := by change L 0 + c = c; simp
  have ep : e v = p := by
    change L v + c = p
    rw [show L v = p - c from Submodule.reflection_sub hv, sub_add_cancel]
  have ha : 0 < r/2 := by positivity
  have hf := cap_dist hr c e he
  refine ⟨⟨e, 0, r/2, r/2, ha, ha, cap r, 1, cap_lip hr, ?_, ?_⟩, ep⟩
  · ext y
    constructor
    · rintro ⟨hy, _, ⟨z,hz,rfl⟩,rfl⟩
      exact ⟨_, ⟨z, ⟨hz.1, (hf z hz).1.mp hy, hz.2.2⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z,hz,rfl⟩,rfl⟩
      have hz' : z ∈ cylinder 0 (r/2) (r/2) :=
        ⟨hz.1, (neg_lt_zero.mpr ha).trans hz.2.1, hz.2.2⟩
      exact ⟨(hf z hz').1.mpr hz.2.1, _, ⟨z,hz',rfl⟩,rfl⟩
  · rw [frontier_ball c hr.ne']
    ext y
    constructor
    · rintro ⟨hy, _, ⟨z,hz,rfl⟩,rfl⟩
      exact ⟨_, ⟨z.ofLp.1,hz.1, by simp only [graph, shear, (hf z hz).2.mp hy, add_zero]⟩,rfl⟩
    · rintro ⟨_, ⟨x,hx,rfl⟩,rfl⟩
      let z : Ambient n := WithLp.toLp 2 (x, (0 : ℝ))
      have hz : z ∈ cylinder 0 (r/2) (r/2) := ⟨hx, neg_lt_zero.mpr ha, ha⟩
      rw [show graph (cap r) x = shear (cap r) z by simp [graph, shear, z]]
      exact ⟨(hf z hz).2.mpr rfl, _, ⟨z,hz,rfl⟩,rfl⟩

theorem isBoundedLipschitzOpen (D : Disk (n+1)) :
    IsBoundedLipschitzOpen D.domain := by
  rw [IsBoundedLipschitzOpen, domain, LinearIsometryEquiv.preimage_ball]
  exact ball_charts _ D.radius_pos

theorem rellich (D : Disk (n+1)) :
    let Ω : Opens (Space (n+1)) := ⟨D.domain, Metric.isOpen_ball⟩
    ∀ A : Set (Sobolev ℝ Ω 1 2), Bornology.IsBounded A →
      IsCompact (closure (sobolevUnderlying '' A)) := by
  intro Ω A hA
  let : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have H := JointAnalysis.AN11.rellichLebesgue ℝ n Ω D.isBoundedLipschitzOpen
    1 0 (by decide) 2 2
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at H
  obtain ⟨J, _, hJ, hK⟩ := H (by apply sub_lt_self; positivity)
  apply ((hK A hA).image (sobolevUnderlyingCLM (𝕜 := ℝ) Ω 0 2).continuous).closure_of_subset
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨J u, subset_closure ⟨u,hu,rfl⟩, Lp.ext (hJ u)⟩

end A056.Disk
