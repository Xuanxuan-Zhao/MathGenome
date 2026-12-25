import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Affine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_DirectedSides

/-! Directed side points and ratios for a real affine plane. -/

namespace JointGeometry.GEO03

open AffineSubspace

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- Membership on the full side line with both endpoints excluded. -/
abbrev IsDirectedSide (a b x : P) : Prop :=
  Specs.GEO03.IsDirectedSide a b x

/-- The frame ABC with D, E, and F on the ordered sides BC, CA, and AB. -/
abbrev IsDirectedTriangle (A B C D E F : P) : Prop :=
  IsAffineFrame ℝ (![A, B, C] : Fin 3 → P) ∧
    IsDirectedSide B C D ∧ IsDirectedSide C A E ∧ IsDirectedSide A B F

/-- The real affine parameter from the first endpoint to the second. -/
noncomputable abbrev sideParameter {a b x : P} (h : IsDirectedSide a b x) : ℝ :=
  Specs.GEO03.sideParameter h

/-- The ratio of the directed displacements from the first endpoint to the side point
and from the side point to the second endpoint. -/
noncomputable def directedRatio {a b x : P} (h : IsDirectedSide a b x) : ℝ :=
  sideParameter h / (1 - sideParameter h)

theorem sideParameter_spec {a b x : P} (h : IsDirectedSide a b x) :
    AffineMap.lineMap a b (sideParameter h) = x ∧
      sideParameter h ≠ 0 ∧ 1 - sideParameter h ≠ 0 := by
  have hx : AffineMap.lineMap a b (sideParameter h) = x :=
    Classical.choose_spec (mem_affineSpan_pair_iff_exists_lineMap_eq.mp h.1)
  refine ⟨hx, ?_, sub_ne_zero.mpr ?_⟩
  · intro ht
    rw [ht, AffineMap.lineMap_apply_zero] at hx
    exact h.2.1 hx.symm
  · intro ht
    rw [← ht, AffineMap.lineMap_apply_one] at hx
    exact h.2.2 hx.symm

theorem sideParameter_unique {a b x : P} (h : IsDirectedSide a b x) {t : ℝ}
    (ht : AffineMap.lineMap a b t = x) : t = sideParameter h := by
  have hab : a ≠ b := by
    intro heq
    subst b
    exact h.2.1 (by simpa using ht.symm)
  exact AffineMap.lineMap_injective ℝ hab (ht.trans (sideParameter_spec h).1.symm)

theorem isDirectedSide_iff_existsUnique {a b x : P} (hab : a ≠ b) :
    IsDirectedSide a b x ↔ ∃! t : ℝ, AffineMap.lineMap a b t = x ∧ t ≠ 0 ∧ 1 - t ≠ 0 := by
  constructor
  · intro h
    exact ⟨sideParameter h, sideParameter_spec h, fun _ ht => sideParameter_unique h ht.1⟩
  · rintro ⟨t, ⟨rfl, ht₀, ht₁⟩, _⟩
    refine ⟨AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_, ?_⟩
    · simpa [AffineMap.lineMap_eq_left_iff, hab] using ht₀
    · intro heq
      have ht : t = 1 := (AffineMap.lineMap_eq_right_iff.mp heq).resolve_left hab
      exact ht₁ (sub_eq_zero.mpr ht.symm)

theorem directedRatio_of_lineMap {a b x : P} (h : IsDirectedSide a b x) {t : ℝ}
    (ht : AffineMap.lineMap a b t = x) : directedRatio h = t / (1 - t) := by
  rw [sideParameter_unique h ht]
  rfl

theorem directedRatio_ne_zero {a b x : P} (h : IsDirectedSide a b x) :
    directedRatio h ≠ 0 :=
  div_ne_zero (sideParameter_spec h).2.1 (sideParameter_spec h).2.2

end JointGeometry.GEO03
