import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_11
import MathGenome.Internal.VariationalMethods.VariationalNotes.FixedPoints.Schaefer

namespace FourVolumes.EQ01

universe u

theorem schaefer : Specs.FourVolumes.EQ01.schaefer.{u} := by
  intro X _ _ _ T hT hcompact hbounded
  by_contra hnone
  apply hnone
  apply VariationalNotes.FixedPoints.Schaefer.schaefer X T hT hcompact
  -- In the absence of a fixed point the endpoints add only the origin.
  apply (hbounded.insert 0).subset
  rintro x ⟨t, ⟨ht, ht'⟩, hx⟩
  rcases ht.eq_or_lt with h | h
  · subst t
    rw [zero_smul] at hx
    exact Or.inl hx
  rcases ht'.eq_or_lt with k | k
  · subst t
    rw [one_smul] at hx
    exact (hnone ⟨x, hx.symm⟩).elim
  exact Or.inr ⟨t, ⟨h, k⟩, hx⟩

end FourVolumes.EQ01
