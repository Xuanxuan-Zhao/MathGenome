import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLogConcaveEquality
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLogConcaveMarginals
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace A056.Geometry
namespace LogDensity

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {f : X → ℝ}

lemma convex_positive (hf : LogDensity f) : Convex ℝ {x | 0 < f x} := by
  apply convex_iff_forall_pos.mpr
  intro x hx y hy a b ha hb hab
  rw [show a = 1-b by linarith]
  exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _))
    (hf.concave x y b hb (by linarith))

lemma marginal_height (hf : LogDensity f) {u : X} (hu : ‖u‖ = 1) (t : ℝ) :
    0 < directionalMarginal f u t ↔ ∃ x, 0 < f x ∧ ⟪u, x⟫ = t := by
  rw [hf.marginal_pos hu]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨t • u + (w : X), hw, ?_⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property]
    ring
  · rintro ⟨x, hx, ht⟩
    have hw : x - t • u ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hu, ht]
      ring
    refine ⟨⟨_, hw⟩, ?_⟩
    simpa [slice, add_comm] using hx

lemma positive_of_heights (hf : LogDensity f) (x : X)
    (h : ∀ u : X, ‖u‖ = 1 → 0 < directionalMarginal f u ⟪u, x⟫) : 0 < f x := by
  by_contra hx
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hf.convex_positive hf.isOpen
    (show x ∉ {z | 0 < f z} from hx)
  let v := (InnerProductSpace.toDual ℝ X).symm L
  have sep : ∀ y, 0 < f y → ⟪v, y⟫ < ⟪v, x⟫ := by
    intro y hy
    simpa only [v, InnerProductSpace.toDual_symm_apply] using hL y hy
  have hv : v ≠ 0 := by
    obtain ⟨y, hy⟩ := hf.nonempty
    intro he
    simpa [he] using sep y hy
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨y, hy, he⟩ := (hf.marginal_height hu _).mp (h _ hu)
  rw [real_inner_smul_left, real_inner_smul_left] at he
  exact (mul_lt_mul_of_pos_left (sep y hy) (by positivity : 0 < ‖v‖⁻¹)).ne he

end LogDensity

theorem logConcaveEquality : LogConcaveEqualitySpec := by
  intro V _ _ _ _ _ f g h l hf hg hh hl hl' hfg he
  let m := densityMean g - densityMean f
  have shift := ((logConcaveMarginals f g h l hf hg hh hl hl' hfg).2 he).2.2
  have heights : ∀ u : V, ‖u‖ = 1 → ∀ t : ℝ,
      0 < directionalMarginal g u (t + ⟪u, m⟫) ↔ 0 < directionalMarginal f u t := by
    intro u hu t
    rw [← div_pos_iff_of_pos_right hg.mass_pos, shift u hu t,
      div_pos_iff_of_pos_right hf.mass_pos]
  ext y
  constructor
  · intro hy
    refine ⟨y - m, hf.positive_of_heights _ ?_, sub_add_cancel y m⟩
    intro u hu
    apply (heights u hu _).mp
    rw [inner_sub_right, sub_add_cancel]
    exact (hg.marginal_height hu _).mpr ⟨y, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    apply hg.positive_of_heights
    intro u hu
    rw [inner_add_right]
    exact (heights u hu _).mpr ((hf.marginal_height hu _).mpr ⟨x, hx, rfl⟩)

end A056.Geometry
