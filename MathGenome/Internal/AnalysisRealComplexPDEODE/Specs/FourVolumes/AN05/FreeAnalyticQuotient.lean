import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs
import Mathlib.RingTheory.AdjoinRoot

noncomputable section
namespace FourVolumes.AN05.Expected

def freeAnalyticQuotient : Prop :=
  ∀ {n d : ℕ} (P : Polynomial (Rn n)), Distinguished P d →
    let I := Ideal.span ({evalLast n P} : Set (Rn (n+1)))
    let π := Ideal.Quotient.mk I
    letI := (π.comp (adjoinLast n)).toAlgebra
    (∃ e : AdjoinRoot P ≃ₐ[Rn n] (Rn (n+1) ⧸ I),
      ∀ F, e (AdjoinRoot.mk P F) = π (evalLast n F)) ∧
    (∃ b : Module.Basis (Fin d) (Rn n) (Rn (n+1) ⧸ I),
      ∀ i, b i = π (coordinateGerm (Fin.last n)) ^ i.val)

end FourVolumes.AN05.Expected
