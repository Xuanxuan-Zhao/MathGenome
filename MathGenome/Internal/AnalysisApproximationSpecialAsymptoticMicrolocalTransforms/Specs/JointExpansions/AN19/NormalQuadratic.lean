import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MixedCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.HessianCongruence
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
open Filter Topology Module
open scoped ContDiff
namespace JointExpansions.AN19.Normal
open Mixed AN15

abbrev Rn (n : ℕ) := Fin n → ℝ

/-- Columns of A are a normal frame expressed in the normalized coordinates.
The ambient density has coefficient ρ in the normalized frame. -/
def Density {n : ℕ} (s : Rn n) : Prop :=
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 →
    let H := A.transpose * Matrix.diagonal s * A
    H.det ≠ 0 ∧ ∀ ρ : ℝ, ρ * |A.det| / Real.sqrt |H.det| = ρ

variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Joint local coordinates preserving parameters. At the zero section the
normal derivative carries the slice Hessian to the fixed diagonal form. -/
def Reduction (f : P → W → ℝ) (p : P) : Prop :=
  let n := finrank ℝ W
  ∃ (s : Rn n) (Y : P × W → Rn n) (X : P × Rn n → W),
    (∀ i, s i = -1 ∨ s i = 1) ∧ Density s ∧
    (∀ᶠ a in 𝓝 p, Y (a,0) = 0 ∧
      ∃ D : W ≃L[ℝ] Rn n, fderiv ℝ (fun w => Y (a,w)) 0 = D.toContinuousLinearMap ∧
        ∀ u v, hess (f a) 0 u v = ∑ i, s i * D u i * D v i) ∧
    (∀ᶠ x in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ Y x ∧ X (x.1,Y x) = x.2 ∧
      f x.1 x.2 - f x.1 0 = (1/2 : ℝ) * QuadraticMap.weightedSumSquares ℝ s (Y x)) ∧
    ∀ᶠ y in 𝓝 (p,(0 : Rn n)), ContDiffAt ℝ ∞ X y ∧ Y (y.1,X y) = y.2

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {I J : Submodule ℝ Z} {N : ℕ}

def point (x : Coord I J) (y : J × E N) : Z × E N :=
  ((x.1 : Z) + (y.1 : Z),y.2)

def phase (φ : Z × E N → ℝ) (x : Coord I J) (y : J × E N) :=
  φ (point x y) - x.2 y.1

/-- Before the normal substitution the integration variable is c(x,t)+w.
The projection identity gives its inverse t=L(y), w=y-c(x,t). -/
def Chart (Ω : Set (Z × E N)) (φ : Z × E N → ℝ) (e : ℕ)
    (g : Coord I J → Cot Z) (S : Coord I J → ℝ) (x : Coord I J) (y : J × E N) : Prop :=
  ∃ (K W : Submodule ℝ (J × E N)) (L : J × E N →L[ℝ] K)
    (c : Coord I J × K → J × E N),
    finrank ℝ K = e ∧ finrank ℝ W = N + finrank ℝ J - e ∧
    (∀ t : K, L t = t) ∧ LinearMap.ker L.toLinearMap = W ∧
    c (x,L y) = y ∧
    (∀ᶠ a in 𝓝 (x,L y), ContDiffAt ℝ ∞ c a ∧ L (c a) = a.2 ∧
      point a.1 (c a) ∈ stationaryFiber Ω φ (g a.1) ∧ phase φ a.1 (c a) = S a.1) ∧
    Reduction (fun a (w : W) => phase φ a.1 (c a + w)) (x,L y)

def Expected : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {I J : Submodule ℝ Z} {N e : ℕ} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
    {Λ : Set (Cot Z)} (A : Z →L[ℝ] I) (B : Z →L[ℝ] J) (g : Coord I J → Cot Z)
    (x : Coord I J) (q : Z × E N),
    IsCleanPhase Ω φ e Λ → IsCompl I J → (∀ z, (A z : Z) + (B z : Z) = z) →
    q ∈ stationaryFiber Ω φ (g x) → project I J A (g x) = x →
    (∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ g u) →
    (∀ᶠ v in 𝓝 (g x), v ∈ Λ → g (project I J A v) = v) →
    Chart Ω φ e g (generating I J B g) x (B q.1,q.2)
end JointExpansions.AN19.Normal
