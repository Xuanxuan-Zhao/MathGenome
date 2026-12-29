import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs
import Mathlib.Algebra.Polynomial.Taylor

open Polynomial
namespace FourVolumes.AN05.Expected

/-- Base germs are in translated coordinates at the chosen base point.
The last coordinate is w = t + a with t centered at the stalk.
The last column H is displayed separately. The coefficients c multiply
the elementary relations, and u multiplies one polynomial syzygy. -/
def okaReduction : Prop :=
  ∀ {n r : ℕ} (a : Rn n) (F : Fin r → (Rn n)[X]) (H : (Rn n)[X]),
    H.Monic → (∀ i, (F i).Monic ∧ (F i).natDegree ≤ H.natDegree) →
    let E := fun p => evalLast n (taylor a p)
    ∀ (g : Fin r → Rn (n+1)) (h : Rn (n+1)),
      (∑ i, E (F i) * g i) + E H * h = 0 →
      ∃ (c : Fin r → Rn (n+1)) (u : Rn (n+1))
        (B : Fin r → (Rn n)[X]) (D : (Rn n)[X]),
        IsUnit u ∧ (∀ i, (B i).degree < (H.natDegree : WithBot ℕ)) ∧
        D.degree < (H.natDegree : WithBot ℕ) ∧
        (∑ i, F i * B i) + H * D = 0 ∧
        (∀ i, g i = E H * c i + u * E (B i)) ∧
        h = -(∑ i, E (F i) * c i) + u * E D

end FourVolumes.AN05.Expected
