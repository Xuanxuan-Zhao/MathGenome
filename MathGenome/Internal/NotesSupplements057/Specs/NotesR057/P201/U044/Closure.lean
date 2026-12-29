import MathGenome.Internal.LinearPDE.P201.Common.SpatialInterfaces
import MathGenome.Internal.LinearPDE.P201Specs.Potential.GreenRepresentation

open P201 Set

namespace NotesR057.P201.U044

/-- R057-P2-01-044. Interior real derivatives with continuous extensions.
Only the restrictions of J and H to the closure matter. -/
def C2Extensions {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Domain n) (u : Space n → E) (J : Space n → Space n →L[ℝ] E)
    (H : Space n → Space n →L[ℝ] Space n →L[ℝ] E) : Prop :=
  ContDiffOn ℝ 2 u (Ω : Set _) ∧ ContinuousOn u (closure (Ω : Set _)) ∧
  ContinuousOn J (closure (Ω : Set _)) ∧ ContinuousOn H (closure (Ω : Set _)) ∧
  EqOn J (fderiv ℝ u) (Ω : Set _) ∧ EqOn H (fderiv ℝ (fderiv ℝ u)) (Ω : Set _)

/-- R057-P2-01-044, C² in the sense of the Green formula. -/
def InteriorC2OnClosure {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Domain n) (u : Space n → E) : Prop :=
  ∃ J H, C2Extensions Ω u J H

namespace Specs

def closureDerivatives : Prop :=
  ∀ {m : ℕ} {Ω : Domain (m+1)}, HasCkBoundary Ω 2 →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {u : Space (m+1) → E} {J H}, C2Extensions Ω u J H →
      let S := closure (Ω : Set (Space (m+1)))
      ContDiffOn ℝ 2 u S ∧ EqOn (fderivWithin ℝ u S) J S ∧
        EqOn (fderivWithin ℝ (fderivWithin ℝ u S) S) H S

def greenComponents : Prop :=
  ∀ {m : ℕ} {Ω : Domain (m+1)}, HasCkBoundary Ω 2 →
    ∀ {u : Space (m+1) → ℂ}, InteriorC2OnClosure Ω u →
      P201Specs.GreenRepresentation.C2OnClosure Ω (Complex.re ∘ u) ∧
      P201Specs.GreenRepresentation.C2OnClosure Ω (Complex.im ∘ u) ∧
      ∀ x ∈ Ω, laplacian u x =
        Complex.ofReal (laplacian (Complex.re ∘ u) x) + Complex.I * Complex.ofReal (laplacian (Complex.im ∘ u) x)

end Specs
end NotesR057.P201.U044
