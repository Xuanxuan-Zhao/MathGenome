import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceData
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex

noncomputable section
namespace IndexGeometry.AN10.Dyadic
open Star.Spec C05.Spec
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace ComplexOrder

abbrev Mat (n : ℕ) := Matrix (Fin (2^n)) (Fin (2^n)) ℂ

def indices (n : ℕ) : Fin (2^n) × Fin 2 ≃ Fin (2^(n+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)

def step (n : ℕ) (x : Mat n) : Mat (n+1) :=
  Matrix.reindex (indices n) (indices n) (x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

def normalized (n : ℕ) (x : Mat n) : ℂ := x.trace / (2:ℂ)^n

structure Completion (A : Type) [CStarAlgebra A]
    (i : ∀ n, Mat n →⋆ₐ[ℂ] A) (τ : A →L[ℂ] ℂ) : Prop where
  iso : ∀ n, Isometry (i n)
  compat : ∀ n x, i (n+1) (step n x) = i n x
  dense : Dense (⋃ n, Set.range (i n))
  state : TraceData.Spec.IsTracialState A τ
  finite : ∀ n x, τ (i n x) = normalized n x

def Spec.build : Prop :=
  ∃ (A : Type) (_ : CStarAlgebra A) (i : ∀ n, Mat n →⋆ₐ[ℂ] A)
    (τ : A →L[ℂ] ℂ), Completion A i τ

def Spec.closureResult : Prop :=
  ∀ (A : Type) [CStarAlgebra A] (i : ∀ n, Mat n →⋆ₐ[ℂ] A)
    (τ : A →L[ℂ] ℂ), Completion A i τ →
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (π : A →⋆ₐ[ℂ] Operator H) (Ω : H)
    (R : StarSubalgebra ℂ (Operator H)) (t : R →L[ℂ] ℂ),
    DenseRange (fun a => π a Ω) ∧ ‖Ω‖ = 1 ∧ (∀ a, τ a = ⟪Ω, π a Ω⟫_ℂ) ∧
    isVonNeumann H R ∧
    (R : Set (Operator H)) = Set.centralizer (Set.centralizer (Set.range π)) ∧
    (R : Set (Operator H)) = @closure _ (sot H) (⋃ n, Set.range (π.comp (i n))) ∧
    (∀ n, Function.Injective (π.comp (i n))) ∧
    (∀ a : A, ∃ r : Operator H, (∀ b, r (π b Ω) = π (b*a) Ω) ∧
      ∀ x : R, Commute r x.val) ∧
    (∀ x : R, x.val Ω = 0 → x = 0) ∧
    (∀ x : R, t x = ⟪Ω, x.val Ω⟫_ℂ) ∧ isNormalFunctional H R t.toLinearMap ∧
    ‖t‖ = 1 ∧ (∀ x : R, 0 ≤ t (star x * x)) ∧
    (∀ x : R, t (star x * x) = 0 → x = 0) ∧ (∀ x y : R, t (x*y) = t (y*x))

end IndexGeometry.AN10.Dyadic
