import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_01

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open P102.Specs.U3 (Euclidean)
namespace Specs.JointAnalysis.AN11.CubeVector
open Diagonal

/-- Counting-measure sequence norm, with the supremum endpoint. -/
def seqNorm {ι : Type} (u : ℝ≥0∞) (v : ι → ℝ≥0∞) :=
  if u = ∞ then ⨆ i, v i else (∑' i, v i ^ u.toReal) ^ (1 / u.toReal)

def scalarType : Prop :=
  ∀ {d : ℕ} [NeZero d] {h : ℝ} {w : Euclidean d → ℝ}, Ah 1 h w →
  ∃ C : ℝ≥0, ∀ f : Euclidean d → ℂ, MemLp f (.ofReal h) (weighted w) →
    MemLp (maximal 1 f) (.ofReal h) (weighted w) ∧
    eLpNorm (maximal 1 f) (.ofReal h) (weighted w) ≤ C * eLpNorm f (.ofReal h) (weighted w)

def vectorType : Prop :=
  ∀ {d : ℕ} [NeZero d] {h : ℝ} {w : Euclidean d → ℝ}, Ah 1 h w →
  ∀ {u : ℝ≥0∞}, 1 < u →
  ∃ C : ℝ≥0, ∀ {ι : Type} [Countable ι] (f : ι → Euclidean d → ℂ),
    (∀ i, AEStronglyMeasurable (f i) volume) →
    let G := fun x => seqNorm u (fun i => ‖f i x‖ₑ)
    let F := fun x => seqNorm u (fun i => maximal 1 (f i) x)
    MemLp G (.ofReal h) (weighted w) →
    MemLp F (.ofReal h) (weighted w) ∧
    eLpNorm F (.ofReal h) (weighted w) ≤ C * eLpNorm G (.ofReal h) (weighted w)

end Specs.JointAnalysis.AN11.CubeVector
