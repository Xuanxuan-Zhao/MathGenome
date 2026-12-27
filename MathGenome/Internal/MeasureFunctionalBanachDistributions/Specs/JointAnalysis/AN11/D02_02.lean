import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.CubeVector
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open P102.Specs.U3 (Euclidean)
namespace Specs.JointAnalysis.AN11.WeightedAverages
open Diagonal CubeVector

def Hyp {d : ℕ} (a : Axis d) (h : ℝ) (w : Euclidean d → ℝ) : Prop :=
  Valid a ∧ 1 < h ∧ ((a = 1 ∧ Ah a h w) ∨
    ∃ v, w = productWeight v ∧ ∀ i, LineAh h (v i))

def scalarType : Prop :=
  ∀ {d : ℕ} [NeZero d] {h : ℝ} {w : Euclidean d → ℝ} {a : Axis d}, Hyp a h w →
  ∃ C : ℝ≥0, ∀ f : Euclidean d → ℂ, MemLp f (.ofReal h) (weighted w) →
    MemLp (maximal a f) (.ofReal h) (weighted w) ∧
    eLpNorm (maximal a f) (.ofReal h) (weighted w) ≤ C * eLpNorm f (.ofReal h) (weighted w)

def vectorType : Prop :=
  ∀ {d : ℕ} [NeZero d] {h : ℝ} {w : Euclidean d → ℝ} {a : Axis d}, Hyp a h w →
  ∀ {u : ℝ≥0∞}, 1 < u →
  ∃ C : ℝ≥0, ∀ {ι : Type} [Countable ι] (f : ι → Euclidean d → ℂ),
    (∀ i, AEStronglyMeasurable (f i) volume) →
    let G := fun x => seqNorm u (fun i => ‖f i x‖ₑ)
    let F := fun x => seqNorm u (fun i => maximal a (f i) x)
    MemLp G (.ofReal h) (weighted w) →
    MemLp F (.ofReal h) (weighted w) ∧
    eLpNorm F (.ofReal h) (weighted w) ≤ C * eLpNorm G (.ofReal h) (weighted w)

end Specs.JointAnalysis.AN11.WeightedAverages
