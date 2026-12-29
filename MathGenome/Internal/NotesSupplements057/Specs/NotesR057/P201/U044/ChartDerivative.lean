import MathGenome.Internal.LinearPDE.P201.Common.SpatialInterfaces

open P201 Set

namespace NotesR057.P201.U044.Specs

/-- R057-P2-01-044. Applies both to a scalar and to its first derivative field. -/
def chartDerivative : Prop :=
  ∀ {m : ℕ} {Ω : Domain (m + 1)}, HasCkBoundary Ω 2 →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : Space (m + 1) → E} {J : Space (m + 1) → Space (m + 1) →L[ℝ] E},
      ContinuousOn F (closure (Ω : Set (Space (m + 1)))) →
      ContinuousOn J (closure (Ω : Set (Space (m + 1)))) →
      (∀ x ∈ Ω, HasFDerivAt F (J x) x) →
      ∀ z ∈ closure (Ω : Set (Space (m + 1))),
        HasFDerivWithinAt F (J z) (closure (Ω : Set (Space (m + 1)))) z

end NotesR057.P201.U044.Specs
