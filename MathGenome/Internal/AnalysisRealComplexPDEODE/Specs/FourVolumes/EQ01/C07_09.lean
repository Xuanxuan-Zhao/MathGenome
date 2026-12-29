import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ReducedConstraints
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_08

namespace FourVolumes.EQ01.C07_09.Spec
open Forms.Spec ReducedConstraints.Spec
open scoped InnerProductSpace

noncomputable def inverseNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : X ≃L[ℝ] (X →L[ℝ] ℝ)) : ℝ := ‖E.symm.toContinuousLinearMap‖

/-- The equivalence E records the invertible kernel restriction.
The lift takes values in the orthogonal complement of the reduced kernel,
which equals the original kernel. -/
def redundant : Prop :=
  ∀ {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    (a : Coupling V V) (b : Coupling V Q),
    IsClosed (Set.range b) →
    ∀ E : kernel b ≃L[ℝ] (kernel b →L[ℝ] ℝ), ⇑E = ⇑(restricted (kernel b) a) →
    let N := nullSpace b
    ∃ R, C07_06.Spec.Lifts (reduced b) R ∧
      (Subsingleton ↥Nᗮ → R = 0) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : V →L[ℝ] ℝ) (g : Q →L[ℝ] ℝ),
        ((∃ x, block a b x = (f,g)) ↔ g ∈ annihilator N) ∧
        (g ∈ annihilator N →
          ∃ (u : V) (p : Nᗮ),
            block a b (u,p.val) = (f,g) ∧
            (∀ v q, block a b (v,q) = (f,g) ↔ v = u ∧ N.mkQ q = N.mkQ p.val) ∧
            ‖N.mkQ p.val‖ = ‖p‖ ∧
            ‖u‖ + ‖N.mkQ p.val‖ ≤ C * (‖f‖ + ‖g‖) ∧
            (∀ M : ℝ, ‖a‖ ≤ M →
              ‖u‖ ≤ ‖R‖ * ‖g‖ + Spec.inverseNorm E *
                (‖f‖ + M * ‖R‖ * ‖g‖) ∧
              ‖p‖ ≤ ‖R‖ * (‖f‖ + M * ‖u‖)) ∧
            (Subsingleton ↥Nᗮ → p = 0))

end FourVolumes.EQ01.C07_09.Spec
