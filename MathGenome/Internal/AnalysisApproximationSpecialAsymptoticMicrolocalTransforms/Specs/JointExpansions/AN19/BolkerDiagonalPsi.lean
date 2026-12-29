import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.OperatorData

noncomputable section
open TopologicalSpace
namespace JointExpansions.AN19.Bolker.DiagonalPsi
open Mixed Matching
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

def Expected.of_splits : Prop :=
  ∀ {n l r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
    {N M : Fin r → ℕ} (P : ∀ i, FioLimits.Patch X Y (N i))
    (Q : ∀ j, FioLimits.Patch Y X (M j)) (m : ℝ)
    (L : ∀ i j, Coordinates (N i) (M j) l)
    (b : Fin r → Fin r → E l)
    (S : ∀ i j, Set (Point n n (N i) (M j) l))
    (Λ : Fin r → Fin r → Set (Cot (E n × E n)))
    (A : Fin r → Fin r → Kernel X),
    n ≤ l → (∀ i, (P i).order = m) → (∀ j, (Q j).order = m) →
    (∀ i j, Composition.Data (P i) (Q j) (L i j) (b i j) (S i j) (l-n) (Λ i j)) →
    (∀ i j, Composition.Split (P i) (Q j) (L i j) (b i j) (S i j) (l-n) (Λ i j) (A i j)) →
    (∀ i j, Λ i j ⊆ {q | ∃ (x : E n) (ξ : E n →L[ℝ] ℝ),
      q = ((x,x), ξ.coprod (-ξ))}) →
    IsClassicalPsi (2*m + ((l : ℝ)-n)/2) (∑ i, ∑ j, A i j)

end JointExpansions.AN19.Bolker.DiagonalPsi
