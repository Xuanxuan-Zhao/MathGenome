import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms

namespace FourVolumes.EQ01.C07_08.Spec
open Forms.Spec Metric

def IsIso {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) : Prop :=
  ∃ e : E ≃L[ℝ] F, ⇑e = ⇑T

def exactTest : Prop :=
  ∀ {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    (a : Coupling V V) (b : Coupling V Q),
    IsIso (block a b) ↔ Function.Surjective b ∧ IsIso (restricted (kernel b) a)

/-- Applies to any nonzero Hilbert space K, in particular the closed kernel. -/
def twoSided : Prop :=
  ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [Nontrivial K] (A : Coupling K K),
    IsIso A ↔
      0 < sInf ((fun k => sSup ((fun z => |A k z|) '' sphere 0 1)) '' sphere 0 1) ∧
      0 < sInf ((fun z => sSup ((fun k => |A k z|) '' sphere 0 1)) '' sphere 0 1)

def negativeExample : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (K : Submodule ℝ V) [CompleteSpace K] [Nontrivial K],
    ∃ a : Coupling V V, (∀ x y, a x y = -inner ℝ x y) ∧ IsIso (restricted K a) ∧
      ¬ ∃ α : ℝ, 0 < α ∧ ∀ k : K, α * ‖k‖ ^ 2 ≤ a k k

def symmetricEstimate : Prop :=
  ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (A : Coupling K K) (M δ : ℝ), 0 < δ →
    (∀ k z, |A k z| ≤ M * ‖k‖ * ‖z‖) →
    (∀ k z, A k z = A z k) → (∀ k, 0 ≤ A k k) →
    (∀ k, δ * ‖k‖ ≤ ‖A k‖) →
    (∀ k z, |A k z| ^ 2 ≤ A k k * A z z) ∧
    (∀ k, δ ^ 2 * ‖k‖ ^ 2 ≤ M * A k k) ∧
    ∃ α : ℝ, 0 < α ∧ ∀ k, α * ‖k‖ ^ 2 ≤ A k k

end FourVolumes.EQ01.C07_08.Spec
