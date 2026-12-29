import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.GroupProbability
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PolarVolume
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section
open MeasureTheory Set JointExpansions.AN19 AN06.Groups.Haar
open scoped Matrix Matrix.Norms.Frobenius ENNReal ContDiff
namespace JointExpansions.AN16.RotationMeasure
abbrev M (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
abbrev O (k : ℕ) := ↥(Matrix.orthogonalGroup (Fin k) ℝ)
abbrev Sym (k : ℕ) := ↥(selfAdjoint.submodule ℝ (M k))
instance (k : ℕ) : MeasurableSpace (M k) := borel _
instance (k : ℕ) : BorelSpace (M k) := ⟨rfl⟩

def gram {k : ℕ} (A : M k) : Sym k :=
  ⟨star A * A, show star (star A * A) = star A * A by simp⟩

def dim (k : ℕ) := Module.finrank ℝ (M k) - Module.finrank ℝ (Sym k)
def induced (k : ℕ) : Measure (O k) := @Measure.hausdorffMeasure (O k) _ _ (by exact inferInstanceAs (BorelSpace (O k))) (dim k)
def normalized {X : Type} [MeasurableSpace X] (μ : Measure X) := (μ univ)⁻¹ • μ

namespace Expected

def regular : Prop := ∀ (k : ℕ) [NeZero k], ContDiff ℝ ∞ (@gram k) ∧
  (∀ A : M k, A ∈ Matrix.orthogonalGroup (Fin k) ℝ ↔ gram A = gram (1 : M k)) ∧
  ∀ Q : O k, (∀ S : Sym k, fderiv ℝ gram Q.val ((2:ℝ)⁻¹ • (Q.val * S.val)) = S) ∧
    ∃ e : OpenPartialHomeomorph (M k) (Sym k × ↥(fderiv ℝ gram Q.val).ker),
      Q.val ∈ e.source ∧ ∀ A, (e A).1 = gram A

def haar : Prop := ∀ (k : ℕ) [NeZero k], ∃ _ : CompactSpace (O k),
  0 < induced k univ ∧ induced k univ < ⊤ ∧
  (∀ Q : O k, Isometry (fun P => Q * P) ∧ Isometry (fun P => P * Q)) ∧
  normalized (induced k) = compactHaar (O k) ∧
  IsProbabilityMeasure (normalized (induced k)) ∧
  (∀ Q : O k, MeasurePreserving (fun P => Q * P) (normalized (induced k)) (normalized (induced k)) ∧
    MeasurePreserving (fun P => P * Q) (normalized (induced k)) (normalized (induced k))) ∧
  MeasurePreserving (fun P : O k => P⁻¹) (normalized (induced k)) (normalized (induced k))

def orbit : Prop := ∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (a : G → X → X), Continuous (Function.uncurry a) →
  (∀ g h x, a (g*h) x = a g (a h x)) → (∀ x y, ∃ g, a g x = y) →
  ∀ μ : Measure X, IsProbabilityMeasure μ → (∀ g, MeasurePreserving (a g) μ μ) →
  ∀ x, (compactHaar G).map (fun g => a g x) = μ

def sphere : Prop := ∀ (k : ℕ) [NeZero k],
  IsProbabilityMeasure (normalized (surfaceMeasure k)) ∧
  ∀ μ : Measure (Direction k), IsProbabilityMeasure μ →
    (∀ A : E k ≃ₗᵢ[ℝ] E k, MeasurePreserving
      (fun w : Direction k => (⟨A w.val, by simp⟩ : Direction k)) μ μ) →
    μ = normalized (surfaceMeasure k)

end Expected
end JointExpansions.AN16.RotationMeasure
