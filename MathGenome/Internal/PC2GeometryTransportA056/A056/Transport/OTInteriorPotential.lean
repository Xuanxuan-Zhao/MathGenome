import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInteriorPotential
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Module

open Filter Topology InnerProductSpace
open scoped RealInnerProductSpace
namespace A056.OTPotential

variable {d : ℕ} {φ : E d → EReal} {x : E d}

private lemma coe_realPart (hx : x ∈ finiteDomain φ) :
    (realPart φ x : EReal) = φ x :=
  EReal.coe_toReal hx.2 hx.1

lemma ProperConvex.convexOn_realPart (h : ProperConvex φ) :
    ConvexOn ℝ (finiteDomain φ) (realPart φ) := by
  have epi (z : E d) (hz : z ∈ finiteDomain φ) :
      (z, realPart φ z) ∈ epigraph φ := (coe_realPart hz).ge
  have bound {u v : E d} (hu : u ∈ finiteDomain φ) (hv : v ∈ finiteDomain φ)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      φ (a • u + b • v) ≤ ((a • realPart φ u + b • realPart φ v : ℝ) : EReal) :=
    h.2.2 (epi u hu) (epi v hv) ha hb hab
  constructor
  · intro u hu v hv a b ha hb hab
    exact ⟨h.1 _, ne_top_of_le_ne_top (EReal.coe_ne_top _) (bound hu hv ha hb hab)⟩
  · intro u hu v hv a b ha hb hab
    exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal_le (h.1 _)).trans (bound hu hv ha hb hab))

theorem volume_frontier_finiteDomain (h : ProperConvex φ) :
    euclideanVolume d (frontier (finiteDomain φ)) = 0 :=
  h.convexOn_realPart.1.addHaar_frontier _

theorem locallyLipschitzOn_realPart (h : ProperConvex φ) :
    LocallyLipschitzOn (interior (finiteDomain φ)) (realPart φ) :=
  h.convexOn_realPart.locallyLipschitzOn_interior

lemma ProperConvex.gradient_mem_subdifferential (h : ProperConvex φ)
    (hx : DifferentiableAt φ x) : gradient φ x ∈ subdifferential φ x := by
  have hx' : x ∈ finiteDomain φ := interior_subset hx.1
  refine ⟨hx', fun z => ?_⟩
  by_cases ht : φ z = ⊤
  · rw [ht]
    exact le_top
  have hz : z ∈ finiteDomain φ := ⟨h.1 z, ht⟩
  rw [← coe_realPart hx', ← coe_realPart hz, ← EReal.coe_add, EReal.coe_le_coe_iff]
  apply le_sub_iff_add_le'.mp
  have hd : HasLineDerivAt ℝ (realPart φ) ⟪gradient φ x, z - x⟫ x (z - x) :=
    hx.2.hasGradientAt.hasFDerivAt.hasLineDerivAt _
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht0 ht1
  change 0 < t at ht0
  change t < 1 at ht1
  rw [smul_eq_mul, inv_mul_le_iff₀ ht0]
  have hc := h.convexOn_realPart.2 hx' hz (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  rw [show x + t • (z - x) = (1 - t) • x + t • z by module]
  simp only [smul_eq_mul] at hc
  linarith

theorem subdifferential_eq_singleton (h : ProperConvex φ) (hx : DifferentiableAt φ x) :
    subdifferential φ x = {gradient φ x} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (h.gradient_mem_subdifferential hx))
  intro y hy
  have hm : IsLocalMin (realPart φ - ⇑(toDual ℝ (E d) y)) x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx.1] with z hz
    have hs := hy.2 z
    rw [← coe_realPart hy.1, ← coe_realPart hz, ← EReal.coe_add, EReal.coe_le_coe_iff,
      inner_sub_right] at hs
    simp only [Pi.sub_apply, toDual_apply_apply]
    linarith
  have he := hm.hasFDerivAt_eq_zero
    (hx.2.hasGradientAt.hasFDerivAt.sub (toDual ℝ (E d) y).hasFDerivAt)
  exact ((toDual ℝ (E d)).injective (sub_eq_zero.mp he)).symm

end A056.OTPotential
