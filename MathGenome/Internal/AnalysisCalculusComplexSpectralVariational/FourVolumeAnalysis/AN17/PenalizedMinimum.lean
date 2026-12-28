import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PenalizedMinimum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D02_01
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexAnalysis.ProximalExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

universe u
namespace FourVolumeAnalysis.AN17
open VariationalNotes.ConvexAnalysis

theorem penalizedMinimum : FourVolumeAnalysis.AN17.Specs.penalizedMinimum.{u} := by
  intro H _ _ _ J hJ hc hl S hS z
  obtain ⟨w, hw⟩ := hJ
  obtain ⟨q, hq⟩ := hS
  obtain ⟨m, hm⟩ := (mem_domain_iff J q).mp (lt_of_le_of_lt (hq w) hw)
  have heq : S = VariationalNotes.ConvexAnalysis.Specs.sublevel J m := by
    ext x
    change (∀ y, J x ≤ J y) ↔ J x ≤ (m : WithTop ℝ)
    rw [← hm]
    exact ⟨fun h => h q, fun h y => h.trans (hq y)⟩
  have hs : IsClosed S := heq.symm ▸ (lowerSemicontinuous_iff_closed_sublevels J).mp hl m
  have hv : Convex ℝ S := by
    rw [heq]
    intro x hx y hy a b ha hb hab
    have h := hc (show (x,m) ∈ epigraph J from hx)
      (show (y,m) ∈ epigraph J from hy) ha hb hab
    change J (a • x + b • y) ≤ ((a*m + b*m : ℝ) : WithTop ℝ) at h
    rw [← add_mul, hab, one_mul] at h
    exact h
  refine ⟨hs, hv, ?_, ?_⟩
  · simpa only [norm_sub_rev z] using
      (projectionClosedConvex S ⟨q,hq⟩ hs hv).1 z
  intro ε hε F
  have hfin (x : H) (hx : ∀ y, F x ≤ F y) : J x < ⊤ := by
    have ht := hx q
    unfold F at ht
    rw [hm, ← WithTop.coe_add] at ht
    by_contra hn
    rw [not_lt_top_iff.mp hn, top_add] at ht
    exact (WithTop.coe_lt_top _).not_ge ht
  constructor
  · have bridge (x : H) : IsProximalMinimizer J ε⁻¹ z x ↔ ∀ y, F x ≤ F y := by
      have eqF : VariationalNotes.ConvexAnalysis.Specs.proximalObjective J ε⁻¹ z = F := by
        funext y
        change J y + ((‖y - z‖ ^ 2 / (2 * ε⁻¹) : ℝ) : WithTop ℝ) = _
        rw [show ‖y - z‖ ^ 2 / (2 * ε⁻¹) = ε / 2 * ‖y - z‖ ^ 2 by
          rw [div_eq_mul_inv, mul_inv_rev, inv_inv, div_eq_mul_inv]
          ring]
      change J x < ⊤ ∧ (∀ y, VariationalNotes.ConvexAnalysis.Specs.proximalObjective J ε⁻¹ z x ≤
        VariationalNotes.ConvexAnalysis.Specs.proximalObjective J ε⁻¹ z y) ↔ _
      rw [eqF]
      exact ⟨And.right, fun h => ⟨hfin x h, h⟩⟩
    obtain ⟨x, hx, hu⟩ := exists_unique_proximalMinimizer J ⟨w,hw⟩ hc hl ε⁻¹ (inv_pos.mpr hε) z
    exact ⟨x, (bridge x).mp hx, fun y hy => hu y ((bridge y).mpr hy)⟩
  intro p hp x hx
  have hp' : J p = (m : WithTop ℝ) := (le_antisymm (hp q) (hq p)).trans hm
  obtain ⟨r, hr⟩ := (mem_domain_iff J x).mp (hfin x hx)
  have hlow := hp x
  rw [hp', hr, WithTop.coe_le_coe] at hlow
  have hcomp := hx p
  unfold F at hcomp
  rw [hr, hp', ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hcomp
  have hpos : 0 < ε / 2 := half_pos hε
  refine ⟨?_, m, r, hp', hr, sub_nonneg.mpr hlow, ?_⟩
  · have hsquare : ‖x - z‖ ^ 2 ≤ ‖p - z‖ ^ 2 := by
      apply le_of_mul_le_mul_left _ hpos
      linarith
    exact le_of_sq_le_sq hsquare (norm_nonneg _)
  · linarith [mul_nonneg hpos.le (sq_nonneg ‖x - z‖)]

end FourVolumeAnalysis.AN17
