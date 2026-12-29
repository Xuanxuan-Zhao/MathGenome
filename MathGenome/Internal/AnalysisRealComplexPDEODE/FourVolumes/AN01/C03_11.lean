import MathGenome.SingleVariableAnalysis.Continuity

open SingleVariableAnalysis

namespace FourVolumes.AN01

theorem intervalsAndMonotoneInverses (I : Set ℝ) (f : I → ℝ)
    (hI : RealInterval I) (hf : Continuous f) :
    RealInterval (Set.range f) ∧
      (StrictMono f ∨ StrictAnti f →
        ∃ g : Set.range f → I, Continuous g ∧
          (∀ x : I, g ⟨f x, x, rfl⟩ = x) ∧
          (∀ y : Set.range f, f (g y) = y.val)) := by
  constructor
  · exact continuous_real_interval_range I f hI
      ((relativeContinuous_subtype_iff _ _).mpr (hf.comp continuous_subtype_val))
  intro hm
  classical
  let F : ℝ → ℝ := fun x => if hx : x ∈ I then f ⟨x, hx⟩ else 0
  have hF (x : I) : F x = f x := by simp [F, x.property]
  have hc : RelativeContinuous F I := by
    apply (relativeContinuous_subtype_iff F I).mpr
    rw [show (fun x : I => F x) = f from funext hF]
    exact hf
  have hs : StrictMonoOn F I ∨ StrictAntiOn F I := by
    rcases hm with h | h
    · left
      intro x hx y hy hxy
      simpa only [F, dite_eq_left hx, dite_eq_left hy] using h (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy
    · right
      intro x hx y hy hxy
      simpa only [F, dite_eq_left hx, dite_eq_left hy] using h (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy
  obtain ⟨_, _, g, hg, hl, hr⟩ := continuous_monotone_inverse F I hI hc hs
  let j : Set.range f → F '' I := fun y =>
    ⟨y.val, by
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, x.property, (hF x).trans hx⟩⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  refine ⟨g ∘ j, hg.comp hj, ?_, ?_⟩
  · intro x
    exact (congrArg g (Subtype.ext (hF x).symm :
      j ⟨f x, x, rfl⟩ = ⟨F x, x, x.property, rfl⟩)).trans (hl x)
  · intro y
    exact (hF (g (j y))).symm.trans (hr (j y))

end FourVolumes.AN01
