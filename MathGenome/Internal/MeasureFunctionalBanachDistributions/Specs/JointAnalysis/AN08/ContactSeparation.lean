import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Bodies
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric

noncomputable section
namespace Specs.JointAnalysis.AN08.John
open Matrix

def contactCone {n : ℕ} [NeZero n] (K : Set (Space n)) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | ∃ (ι : Type) (_ : Fintype ι) (u : ι → Space n) (c : ι → ℝ),
    (∀ i, u i ∈ polar K ∩ frontier (ball n)) ∧ (∀ i, 0 ≤ c i) ∧
    ∑ i, c i • vecMulVec (fun j => u i j) (fun j => u i j) = A}

def contactCone_closed : Prop :=
  ∀ {n : ℕ} [NeZero n] {K : Set (Space n)}, IsSymmetricBody K → ball n ⊆ K →
    IsClosed (contactCone K)

def contactSeparation : Prop :=
  ∀ {n : ℕ} [NeZero n] {K : Set (Space n)}, IsSymmetricBody K → ball n ⊆ K →
    1 ∉ contactCone K → ∃ H : Matrix (Fin n) (Fin n) ℝ, H.IsSymm ∧ 0 < H.trace ∧
      ∀ u ∈ polar K ∩ frontier (ball n), (fun i => u i) ⬝ᵥ (H *ᵥ fun i => u i) < 0

end Specs.JointAnalysis.AN08.John
