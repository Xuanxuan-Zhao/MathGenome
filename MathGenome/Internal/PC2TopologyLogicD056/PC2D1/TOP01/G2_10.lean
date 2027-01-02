import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_10
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_13

namespace PC2D1.TOP01

private theorem clippedFixedZero {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1)
    (hl : x = 0 → y < 0) (hu : x = 1 → 0 < y)
    (h : min 1 (max 0 (x - y)) = x) : y = 0 := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have h1 := hx.2.lt_of_ne (fun e => (hu e).not_gt hy)
    exact False.elim ((lt_min h1 (lt_max_of_lt_right (show x < x - y by rw [sub_eq_add_neg]; exact lt_add_of_pos_right x (neg_pos.mpr hy)))).ne h.symm)
  · exact hy
  · have h0 := hx.1.lt_of_ne (fun e => (hl e.symm).not_gt hy)
    exact False.elim ((min_lt_of_right_lt (max_lt h0 (sub_lt_self x hy))).ne h)

theorem inwardZero (n : ℕ) (_hn : 1 ≤ n) (F : Cube n → Ambient n) (hF : Continuous F)
    (hl : ∀ j : Fin n, ∀ x ∈ lowerFace j, F x j < 0)
    (hu : ∀ j : Fin n, ∀ x ∈ upperFace j, 0 < F x j) :
    ∃ x, F x = 0 := by
  let g : Cube n → Fin n → ℝ := fun x j => min 1 (max 0 (x.val j - F x j))
  have hg : Continuous g := by
    apply continuous_pi
    intro j
    have hc : Continuous (fun x : Ambient n => x j) :=
      (continuous_apply j).comp (ambientHomeomorph n).continuous
    exact continuous_const.min (continuous_const.max
      ((hc.comp continuous_subtype_val).sub (hc.comp hF)))
  let f : Cube n → Cube n := fun x =>
    ⟨(ambientHomeomorph n).symm (g x), fun j =>
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
  have hf : Continuous f :=
    ((ambientHomeomorph n).symm.continuous.comp hg).subtype_mk _
  obtain ⟨x, hx⟩ := cubeFixedPoint n f hf
  refine ⟨x, ?_⟩
  ext j
  exact clippedFixedZero (x.property j) (hl j x) (hu j x)
    (congrArg (fun z : Cube n => z.val j) hx)

end PC2D1.TOP01
