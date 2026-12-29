import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P106.U113.Main

open VariationalNotes.ConvexAnalysis.Specs
universe u

/-- R057-P1-06-113. Compare all positive steps forward and use the unit step back. -/
theorem NotesR057.P106.U113.directionalSupport :
    Specs.NotesR057.P106.U113.directionalSupport.{u} := by
  intro X _ _ _ _ _ _ f _ _ x hx
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hx.ne
  apply Set.ext
  intro y
  constructor
  · rintro ⟨s, hs, support⟩ d
    refine le_iInf fun t => ?_
    change (y d : EReal) ≤ directionalQuotient f x d t.val
    have h := support (x + t.val • d)
    cases hz : f (x + t.val • d) with
    | top => simp [directionalQuotient, hz]
    | coe a =>
      rw [hz] at h
      simp only [add_sub_cancel_left, map_smul, smul_eq_mul, WithTop.coe_le_coe] at h
      simp only [directionalQuotient, hz, hs, WithTop.coe_ne_top, ↓reduceIte,
        WithTop.untopD_coe, EReal.coe_le_coe_iff]
      rw [le_div_iff₀ t.property, mul_comm, le_sub_iff_add_le']
      exact h
  · intro h
    refine ⟨r, hr.symm, fun z => ?_⟩
    have bound : (y (z - x) : EReal) ≤ directionalQuotient f x (z - x) 1 :=
      (h (z - x)).trans (iInf_le
        (fun t : {t : ℝ // 0 < t} => directionalQuotient f x (z - x) t.val)
        ⟨1, one_pos⟩)
    cases hz : f z with
    | top => exact le_top
    | coe a =>
      simp only [directionalQuotient, one_smul, add_sub_cancel, hz, ← hr,
        WithTop.coe_ne_top, ↓reduceIte, WithTop.untopD_coe, div_one, EReal.coe_le_coe_iff] at bound
      exact WithTop.coe_le_coe.mpr (le_sub_iff_add_le'.mp bound)
