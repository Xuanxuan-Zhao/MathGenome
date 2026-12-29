import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U030.Translates

/-! R057-D11-030. Geometry of first-coordinate rational translations. -/
open Set D11.Ch03
namespace NotesR057.D11.U030

private theorem shift_zero (d : ℕ) [NeZero d] (q : Vitali.BoundedRational) :
    shift d q 0 = (q.val : ℝ) := by simp [shift]

private theorem shift_other {d : ℕ} [NeZero d] (q : Vitali.BoundedRational)
    {j : Fin d} (hj : j ≠ 0) : shift d q j = 0 := by simp [shift, hj]

theorem translates : Specs.NotesR057.D11.U030.translates := by
  intro d _ V hV
  have cover : cube d ⊆ ⋃ q, translated d V q := by
    intro x hx
    obtain ⟨v, ⟨hv, r, hr⟩, _⟩ := hV.2 (x 0) (hx 0)
    have hv' := hV.1 hv
    have hx' : 0 ≤ x 0 ∧ x 0 ≤ 1 := hx 0
    have hr' : r ∈ Icc (-1 : ℚ) 1 := by
      constructor
      · exact_mod_cast (show (-1 : ℝ) ≤ (r : ℝ) by linarith [hv'.2])
      · exact_mod_cast (show (r : ℝ) ≤ 1 by linarith [hv'.1])
    let q : Vitali.BoundedRational := ⟨r, hr'⟩
    have hfirst : (x - shift d q) 0 = v := by
      rw [PiLp.sub_apply, shift_zero]
      exact sub_eq_iff_eq_add.mpr (by change x 0 = v + (r : ℝ); linarith)
    refine mem_iUnion.mpr ⟨q, x - shift d q, ⟨?_, hfirst.symm ▸ hv⟩, add_sub_cancel _ _⟩
    intro j
    by_cases hj : j = 0
    · subst j
      rw [hfirst]
      exact hv'
    · rw [PiLp.sub_apply, shift_other q hj, sub_zero]
      exact hx j
  refine ⟨inferInstance, inferInstance, ?_, fun _ hx => hx.1, ?_, cover, ?_⟩
  · have hz : (0 : Point d) ∈ cube d := by intro j; simp
    obtain ⟨q, x, hx, _⟩ := mem_iUnion.mp (cover hz)
    exact ⟨x, hx⟩
  · intro q r hne
    apply Set.disjoint_left.mpr
    rintro p ⟨x, hx, hxp⟩ ⟨y, hy, hyp⟩
    have he := congrArg (fun z : Point d => z 0) (hxp.trans hyp.symm)
    simp only [PiLp.add_apply, shift_zero] at he
    have rel : Vitali.RationalEquivalent (x 0) (y 0) :=
      ⟨r.val - q.val, by push_cast; linarith⟩
    have hxy := (hV.2 (x 0) (hx.1 0)).unique
      ⟨hx.2, Vitali.rationalEquivalent_refl _⟩ ⟨hy.2, rel⟩
    apply hne
    exact Subtype.ext (Rat.cast_injective (by linarith : (q.val : ℝ) = (r.val : ℝ)))
  · intro p hp
    obtain ⟨q, x, hx, rfl⟩ := mem_iUnion.mp hp
    intro j
    have hb : 0 ≤ x j ∧ x j ≤ 1 := hx.1 j
    rw [PiLp.add_apply]
    by_cases hj : j = 0
    · subst j
      rw [shift_zero]
      have hl : (-1 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast q.property.1
      have hu : (q.val : ℝ) ≤ 1 := by exact_mod_cast q.property.2
      constructor <;> linarith
    · rw [shift_other q hj]
      constructor <;> linarith

end NotesR057.D11.U030
