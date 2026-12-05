import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.AtomicData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.BMOData

/-! The duality assertion of AN06-C06-02 for complex atomic H¹ and ball BMO. -/

open MeasureTheory

namespace Specs.AN06.Hardy

noncomputable section

def representsType : Type :=
  ∀ {d : ℕ}, (H1 d →L[ℂ] ℂ) → (Fourier.Euclidean d → ℂ) → Prop

/-- Agreement with the bilinear integral on every finite linear combination
of atoms, using the canonical Lebesgue L¹ class of the Hardy element. -/
def Represents : representsType := fun {d} Λ b =>
  ∀ (s : Finset (Atom d)) (c : Atom d → ℂ) (h : H1 d),
    embedding d h = ∑ a ∈ s, c a • a.val →
    Integrable (fun x => embedding d h x * b x) volume ∧
      Λ h = ∫ x, embedding d h x * b x

/-- Each BMO representative has a unique continuous extension, every
continuous complex-linear functional arises, and its representatives form
one BMO class. The quotient norm and operator norm are equivalent. -/
def hardyBMODualityType : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C : ℝ, 0 < C ∧
    (∀ b : BMOFunction d, ∃! Λ : H1 d →L[ℂ] ℂ, Represents Λ b.val) ∧
    (∀ Λ : H1 d →L[ℂ] ℂ, ∃ b : BMOFunction d, Represents Λ b.val) ∧
    (∀ (b : BMOFunction d) (Λ : H1 d →L[ℂ] ℂ), Represents Λ b.val →
      ‖Λ‖ ≤ 4 * bmoNorm (classOf b) ∧
      bmoNorm (classOf b) ≤ C * ‖Λ‖ ∧
      ∀ b' : BMOFunction d, Represents Λ b'.val ↔ classOf b' = classOf b)

end

end Specs.AN06.Hardy
