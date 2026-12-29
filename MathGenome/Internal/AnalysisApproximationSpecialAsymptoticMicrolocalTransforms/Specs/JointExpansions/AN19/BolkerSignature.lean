import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerGeometry

noncomputable section
open Module
open scoped Real
namespace JointExpansions.AN19.Bolker
open AN15 Conversion
variable {l n N : ℕ}
abbrev U (l N : ℕ) := E l × E N
abbrev V (n N : ℕ) := E n × E N
abbrev W (l n N : ℕ) := U l N × V n N

open ContinuousLinearMap in
def left : U l N →L[ℝ] Space l n N :=
  ((fst ℝ (E l) (E N)).prod 0).prod (snd ℝ (E l) (E N))
open ContinuousLinearMap in
def right : V n N →L[ℝ] Space l n N :=
  ((0 : V n N →L[ℝ] E l).prod (fst ℝ (E n) (E N))).prod (snd ℝ (E n) (E N))

/-- Increments u=(dy,dθ), v=(z-x,η-θ). The linear Fourier phase
uses the kernel covector in z. -/
def mixedPhase (φ : Space l n N → ℝ) (q : Space l n N) (ζ : E n →L[ℝ] ℝ)
    (w : W l n N) :=
  φ (q + (left w.1 + right w.2)) - φ (q + left w.1) - ζ (q.1.2 + w.2.1)

/-- Differential of the defining equations φ_θ and of φ_y on dy=0.
Vanishing of both on (0,dz,dη) is precisely tangency to the critical
set with zero left projection differential. -/
def Immersion (φ : Space l n N → ℝ) (q : Space l n N) : Prop :=
  ∀ v : V n N, (∀ t : E N, hess φ q (right v) (0,t) = 0) →
    (∀ y : E l, hess φ q (right v) ((y,0),0) = 0) → v = 0

/-- Tangents at fixed x with dφ_x and dφ_θ zero. -/
def fiberMap (φ : Space l n N → ℝ) (q : Space l n N) :
    U l N →ₗ[ℝ] Dual ℝ (V n N) :=
  (ContinuousLinearMap.coeLM ℝ).comp ((hess φ q).bilinearComp left right).toLinearMap

/-- Coefficient relative to fiber coordinates dt. D is the positive
Jacobian in the stationary chart. A is any regular mixed frame for
the original symbol, including its base change of density. -/
def fiberDensity {d : ℕ} (e : ℕ) (D : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (A : Principal.Frame) :=
  (2 * π : ℝ) ^ (-(e : ℝ) / 2) * D / Real.sqrt |M.det| /
    (A.D * density A.φ A.q)

set_option maxHeartbeats 1000000
def Expected.signature : Prop :=
  ∀ {l n N : ℕ} {Ω : Set (Space l n N)} {φ : Space l n N → ℝ},
    NondegeneratePhase Ω φ → ∀ q ∈ criticalSet Ω φ, Immersion φ q →
    ∀ ζ : E n →L[ℝ] ℝ,
    let B := hess (mixedPhase φ q ζ) 0
    let K := LinearMap.ker B.toLinearMap
    let I := LinearMap.ker (LinearMap.snd ℝ (U l N) (V n N))
    (∀ w, w ∈ K ↔ w.2 = 0 ∧ fiberMap φ q w.1 = 0) ∧
    finrank ℝ K = l - n ∧ K ≤ I ∧
    (∀ w ∈ I, ∀ w' ∈ I, B w w' = 0) ∧
    finrank ℝ (I.map K.mkQ) = n + N ∧
    finrank ℝ (W l n N ⧸ K) = 2 * (n + N) ∧
    ∀ {d : ℕ} (T : E d →ₗ[ℝ] W l n N), Function.Injective T →
      IsCompl K (LinearMap.range T) →
      ∀ M : Matrix (Fin d) (Fin d) ℝ,
      (∀ x y, dot x (M.toEuclideanLin y) = B (T x) (T y)) →
      M.det ≠ 0 ∧ hessianSignature M = 0 ∧
      ∀ D : ℝ, 0 < D → ∀ A : Principal.Frame,
        0 < fiberDensity (l-n) D M A ∧ ∀ a : ℂ,
        (↑((2 * π : ℝ) ^ (-((l-n : ℕ) : ℝ) / 2)) : ℂ) *
          (a * star a * Complex.exp (Complex.I * π * ↑(hessianSignature M) / 4) *
            ↑(D / Real.sqrt |M.det|)) =
          ↑(‖A.coeff a‖ ^ 2 * fiberDensity (l-n) D M A)
end JointExpansions.AN19.Bolker
