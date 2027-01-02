import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
namespace IndexGeometry.AN10.HilbertTensor
open UniformSpace Filter
open scoped TensorProduct Classical Topology InnerProductSpace
universe u v w

abbrev SumSpace (I : Type u) (L : Type v) [NormedAddCommGroup L] :=
  lp (fun _ : I => L) 2
abbrev Scalar (I : Type u) := SumSpace I ℂ

variable (K : Type u) (L : Type v)
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

abbrev Tensor := Completion (K ⊗[ℂ] L)
variable {K L}
def simple (x : K) (y : L) : Tensor K L := ↑(x ⊗ₜ[ℂ] y)
def amp (L : Type v) [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (X : K →L[ℂ] K) : Tensor K L →L[ℂ] Tensor K L :=
  (X.rTensor L).completion

variable {I : Type u}
def delta (i : I) : Scalar I := lp.single 2 i 1
def unitOp (i j : I) : Scalar I →L[ℂ] Scalar I :=
  (lp.singleContinuousLinearMap ℂ (fun _ : I => ℂ) 2 i).comp
    (lp.evalCLM ℂ (fun _ : I => ℂ) 2 j)
def cut (s : Finset I) : Scalar I →L[ℂ] Scalar I := ∑ i ∈ s, unitOp i i
def compress (X : Scalar I →L[ℂ] Scalar I) (s : Finset I) := cut s * X * cut s

namespace Spec
def productInner : Prop := ∀ (K : Type u) (L : Type v)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (x z : K) (y t : L),
    ⟪simple x y, simple z t⟫_ℂ = ⟪x,z⟫_ℂ * ⟪y,t⟫_ℂ

def identification : Prop := ∀ (I : Type u) (L : Type v)
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L],
    ∃ U : Tensor (Scalar I) L ≃ₗᵢ[ℂ] SumSpace I L,
      ∀ (i : I) (y : L), U (simple (delta i) y) = lp.single 2 i y

def ampliation : Prop := ∀ (K : Type u) (L : Type v)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (X : K →L[ℂ] K),
    (∀ x y, amp L X (simple x y) = simple (X x) y) ∧
    ‖amp L X‖ ≤ ‖X‖ ∧ (Nontrivial L → ‖amp L X‖ = ‖X‖)

def matrixUnits : Prop := ∀ (I : Type u) (L : Type v)
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (i j : I),
    (∀ x : Scalar I, unitOp i j x = lp.single 2 i (x j)) ∧
    ‖unitOp i j‖ = 1 ∧ (Nontrivial L → ‖amp L (unitOp i j)‖ = 1) ∧
    ∀ (k : I) (y : L), amp L (unitOp i j) (simple (delta k) y) =
      if k = j then simple (delta i) y else 0

def compressions : Prop := ∀ (I : Type u) (L : Type v)
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] (X : Scalar I →L[ℂ] Scalar I),
    (∀ s, ‖compress X s‖ ≤ ‖X‖ ∧ ‖amp L (compress X s)‖ ≤ ‖X‖) ∧
    (∀ x, Tendsto (fun s => compress X s x) atTop (𝓝 (X x))) ∧
    ∀ z, Tendsto (fun s => amp L (compress X s) z) atTop (𝓝 (amp L X z))
end Spec
end IndexGeometry.AN10.HilbertTensor
