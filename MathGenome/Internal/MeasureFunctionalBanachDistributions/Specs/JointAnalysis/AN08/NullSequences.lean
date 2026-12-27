import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C01SequenceSpaces

noncomputable section
open Filter
open scoped Topology ENNReal
universe u v
namespace JointAnalysis.AN08

/-- Norm-null sequences, with D16's indexing (coordinate n corresponds to n+1). -/
def nullSubmodule (𝕜 : Type u) [RCLike 𝕜] (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Submodule 𝕜 (lp (fun _ : ℕ => X) ∞) where
  carrier := {x | Tendsto (fun n => x n) atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' hx hy := by simpa using hx.add hy
  smul_mem' a x hx := by simpa using hx.const_smul a

abbrev NullSequences (𝕜 : Type u) [RCLike 𝕜] (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] := ↥(nullSubmodule 𝕜 X)

def nullSingle (𝕜 : Type u) [RCLike 𝕜] (X : Type v)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (n : ℕ) :
    X →L[𝕜] NullSequences 𝕜 X :=
  (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => X) ∞ n).codRestrict
    (nullSubmodule 𝕜 X) (by
      intro x
      change Tendsto (fun j => lp.single (E := fun _ : ℕ => X) ∞ n x j) atTop (𝓝 0)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop n] with j hj
      simp [lp.single_apply, ne_of_gt hj])

namespace NullSpec
def SpaceType := ∀ (𝕜 : Type u) [RCLike 𝕜] (X : Type v)
  [NormedAddCommGroup X] [NormedSpace 𝕜 X], Type v
def SpaceValue : SpaceType.{u,v} := NullSequences

def SingleType := ∀ (𝕜 : Type u) [RCLike 𝕜] (X : Type v)
  [NormedAddCommGroup X] [NormedSpace 𝕜 X], ℕ → (X →L[𝕜] NullSequences 𝕜 X)
def SingleValue : SingleType.{u,v} := nullSingle

def Identification : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    (∀ x : ℕ → X, (∃ y : NullSequences 𝕜 X, (fun n => y.val n) = x) ↔
      Tendsto x atTop (𝓝 0)) ∧
    (∀ y : NullSequences 𝕜 X, ‖y‖ = ⨆ n, ‖y.val n‖) ∧
    (∀ n (x : X), ‖nullSingle 𝕜 X n x‖ = ‖x‖ ∧
      ∀ j, (nullSingle 𝕜 X n x).val j = if j = n then x else 0)

def Scalar : Prop := ∀ (𝕜 : Type u) [RCLike 𝕜],
  NullSequences 𝕜 𝕜 = ExpandedFA.P1.C01SequenceSpaces.SequenceC0 𝕜

def Complete : Prop := ∀ (𝕜 : Type u) [RCLike 𝕜] (X : Type v)
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X],
  CompleteSpace (NullSequences 𝕜 X)
end NullSpec
end JointAnalysis.AN08
