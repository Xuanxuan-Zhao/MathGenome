import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_HAAR_DEFINITION
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace JointExpansions.AN13
open Set Real

variable {K : Type*} [TopologicalSpace K] {V : Submodule ℝ C(K, ℝ)} {d : ℕ}

def evalDet (B : Module.Basis (Fin d) ℝ V) (x : Fin d → K) : ℝ :=
  (Matrix.of fun i j => (B j).val (x i)).det

def signedMinor (B : Module.Basis (Fin d) ℝ V) (x : Fin (d+1) → K)
    (i : Fin (d+1)) : ℝ :=
  (-1 : ℝ) ^ i.val * evalDet B (x ∘ i.succAbove)

def OrderedCofactors {S : Set ℝ} (q : S → K) (B : Module.Basis (Fin d) ℝ V) : Prop :=
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    (∀ x : Fin d → S, StrictMono x → 0 < ε * evalDet B (q ∘ x)) ∧
    ∀ x : Fin (d+1) → S, StrictMono x →
      (∀ i : Fin (d+1), 0 < ε * (-1 : ℝ) ^ i.val * signedMinor B (q ∘ x) i) ∧
      ∀ c : Fin (d+1) → ℝ,
        (∀ v : V, ∑ i, c i * v.val (q (x i)) = 0) ↔
          ∃ r : ℝ, ∀ i, c i = r * signedMinor B (q ∘ x) i

namespace Expected

def intervalCofactors : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ {V : Submodule ℝ C(Icc a b, ℝ)} {d : ℕ},
    1 ≤ d → IsHaar V d → ∀ B : Module.Basis (Fin d) ℝ V, OrderedCofactors id B

def circleCofactors : Prop :=
  ∀ {V : Submodule ℝ C(AddCircle (2 * π), ℝ)} {d : ℕ},
    1 ≤ d → IsHaar V d → ∀ B : Module.Basis (Fin d) ℝ V,
      OrderedCofactors (fun t : Ico 0 (2 * π) => (t.val : AddCircle (2 * π))) B

end Expected
end JointExpansions.AN13
