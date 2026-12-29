import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U144.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U144.Rulings
import MathGenome.Internal.MultivariableAnalysis.D04.C07.CoordinateSeamsVolumes
import MathGenome.Internal.MultivariableAnalysis.D04.C10.RuledAreas
import MathGenome.Internal.MultivariableAnalysis.D04.C12.OrientedPlanarDiskGeometry

open Set Real
open Specs.D04.C10.RuledAreas.Model
open Specs.D04.C12.DiskHemisphereAndBoxSigns.Model (disk)

namespace NotesR057.D04.U144

/-- R057-D04-144. Use radius (1-t)R in both directions, including t=1 and t=0. -/
theorem coneTip : Specs.NotesR057.D04.U144.coneTipType := by
  refine ⟨D04.RuledAreas.cone_apex, coneRulings, ?_⟩
  intro R hR D
  have image_eq : cone R 0 '' D = disk R := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      have ht : u 1 ∈ Icc (0 : ℝ) 1 := hu.2
      have hr : (1 - u 1) * R ≤ R := mul_le_of_le_one_left hR.le (sub_le_self _ ht.1)
      have hn := mul_nonneg (sub_nonneg.mpr ht.2) hR.le
      refine ⟨by simp [cone], ?_⟩
      change ((1 - u 1)*R*cos (u 0))^2 + ((1 - u 1)*R*sin (u 0))^2 ≤ R^2
      rw [mul_pow, mul_pow ((1 - u 1)*R) (sin _), ← mul_add, cos_sq_add_sin_sq, mul_one]
      exact pow_le_pow_left₀ hn hr 2
    · intro x hx
      obtain ⟨hz, hxy⟩ := hx
      obtain ⟨r, s, hr, hs, hsq, hcos, hsin⟩ :=
        D04.CoordinateSeamsVolumes.polar_representation (x 0) (x 1) 0
      rw [zero_add] at hs
      have hle : r ≤ R := by nlinarith
      refine ⟨WithLp.toLp 2 ![s, 1 - r/R], ⟨hs, ?_⟩, ?_⟩
      · change 1 - r/R ∈ Icc (0 : ℝ) 1
        exact ⟨sub_nonneg.mpr ((div_le_one hR).mpr hle), sub_le_self _ (div_nonneg hr hR.le)⟩
      · ext i
        fin_cases i <;> simp [cone, div_mul_cancel₀ _ hR.ne', hcos, hsin, hz]
  obtain ⟨hi, ha⟩ := D04.RuledAreas.cone_area R 0 hR
  refine ⟨image_eq, ?_, hi, ha.trans ?_, D04.RuledAreas.cone_disk_limit R hR⟩
  · rw [image_eq]
    exact D04.PlanarDiskGeometry.horizontal_manifold R hR
  · rw [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq hR.le]
    ring

end NotesR057.D04.U144
