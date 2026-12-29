import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridData
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace A056

namespace GridData
abbrev gridVertex := @A056.gridVertex
abbrev gridFace := @A056.gridFace
abbrev gridSkeleton := @A056.gridSkeleton
abbrev gridFaceCurrent := @A056.gridFaceCurrent
abbrev gridGenerators := @A056.gridGenerators
abbrev cubicalGroup := @A056.cubicalGroup
abbrev IsCubical := @A056.IsCubical
abbrev gridShifts := @A056.gridShifts
abbrev gridLaw := @A056.gridLaw
abbrev gridWidthOK := @A056.gridWidthOK
abbrev gridCoordinate := @A056.gridCoordinate
abbrev partialCompression := @A056.partialCompression
abbrev gridCompression := @A056.gridCompression
end GridData

theorem gridShifts_volume (N : ℕ) (δ : ℝ) :
    euclideanVolume N (gridShifts N δ) = ENNReal.ofReal δ ^ N := by
  let B := Set.pi Set.univ (fun _ : Fin N => Set.Ioo (0 : ℝ) δ)
  have he : gridShifts N δ =
      (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm ⁻¹' B := by
    ext v
    simp [gridShifts, B, Set.mem_pi]
  rw [he, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).measure_preimage_equiv]
  unfold B
  rw [Real.volume_pi_Ioo (a := fun _ => 0) (b := fun _ => δ)]
  simp

theorem gridLaw_probability : GridDataSpec.gridLaw_probability := by
  intro N δ hδ
  constructor
  rw [gridLaw, Measure.smul_apply, Measure.restrict_apply_univ, gridShifts_volume, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

private theorem grid_period {δ η v t : ℝ} (hδ : 0 < δ) (j : ℤ)
    (hl : v + j * δ - η * δ ≤ t) (hr : t < v + (j + 1 : ℝ) * δ - η * δ) :
    gridCoordinate δ η v t =
      j * δ + min δ ((t - (v + j * δ - η * δ)) / (2 * η)) := by
  have hf : ⌊(t - v + η * δ) / δ⌋ = j := by
    rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
    constructor <;> linarith
  unfold gridCoordinate
  dsimp only
  rw [hf, show t - v + η * δ - j * δ = t - (v + j * δ - η * δ) by ring]

theorem gridCoordinate_ramp : GridDataSpec.gridCoordinate_ramp := by
  rintro δ η hδ ⟨hη, hu⟩ v t j ⟨hl, hr⟩
  have hs := mul_lt_mul_of_pos_right hu hδ
  rw [grid_period hδ j hl (by linarith), min_eq_right]
  rw [div_le_iff₀ (by positivity : 0 < 2 * η)]
  linarith

theorem gridCoordinate_gap : GridDataSpec.gridCoordinate_gap := by
  rintro δ η hδ hη v t j ⟨hl, hr⟩
  rcases hr.eq_or_lt with he | ht
  · have he' : t = v + ((j + 1 : ℤ) : ℝ) * δ - η * δ := by simpa using he
    rw [gridCoordinate_ramp hδ hη v t (j+1) ⟨he'.ge, by
      have hp := mul_pos hη.1 hδ
      linarith⟩, ← he']
    simp
  · have hp := hη.1
    rw [grid_period hδ j (by linarith [mul_pos hp hδ]) ht, min_eq_left]
    · ring
    · rw [le_div_iff₀ (by positivity : 0 < 2 * η)]
      linarith

end A056
