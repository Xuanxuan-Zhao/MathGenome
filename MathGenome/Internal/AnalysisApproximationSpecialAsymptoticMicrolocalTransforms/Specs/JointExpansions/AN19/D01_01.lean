import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BoundaryInversion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BoundaryRemainder

noncomputable section
namespace JointExpansions.AN19.D01_01
open Flat Transmission
open scoped ContDiff

def Expected.transmission : Prop :=
  ∀ {n : ℕ} (m : ℤ) (p : Sym (n+1)), Transmitting m p →
    ∀ u, compactSmoothUpTo u → ∃ v, TruncatedAction p u v ∧ smoothExtension v

/-- Group the monomials of a finite differential expression in D by degree.
The bound m may exceed its actual order. -/
def differentialTerms {n : ℕ} {ι : Type} [Fintype ι] (m : ℕ)
    (a : ι → E (n+1) → ℂ) (β : ι → MI (n+1)) (j : ℕ) : Sym (n+1) :=
  fun z => ∑ i, if (∑ l, β i l) + j = m then
    a i z.1 * ∏ l, (z.2 l : ℂ) ^ β i l else 0

def Expected.differential : Prop :=
  ∀ {n : ℕ} {ι : Type} [Fintype ι] (m : ℕ) (a : ι → E (n+1) → ℂ) (β : ι → MI (n+1)),
    (∀ i, ContDiffOn ℝ ∞ (a i) (Xclosed n)) → (∀ i, (∑ l, β i l) ≤ m) →
    Parity m (differentialTerms m a β)

end JointExpansions.AN19.D01_01
