import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CleanPhase
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.Complemented

noncomputable section
open Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.Mixed
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
abbrev Cot (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := Z × (Z →L[ℝ] ℝ)
variable (I J : Submodule ℝ Z)
abbrev Coord := I × (J →L[ℝ] ℝ)

def project (A : Z →L[ℝ] I) : Cot Z →L[ℝ] Coord I J :=
  (A.comp (ContinuousLinearMap.fst ℝ Z (Z →L[ℝ] ℝ))).prod
    ((J.subtypeL.precomp ℝ).comp (ContinuousLinearMap.snd ℝ Z (Z →L[ℝ] ℝ)))

def generating (B : Z →L[ℝ] J) (g : Coord I J → Cot Z) (x : Coord I J) :=
  -x.2 (B (g x).1)

variable {N : ℕ}
/-- Differential in the integration variables, written in dual J and frequency components.
The Fourier term subtracts a constant covector, so disappears on differentiation. -/
def gradient (φ : Z × E N → ℝ) (q : Z × E N) :=
  ((phaseLift φ q).2.comp J.subtypeL, fun j => phasePartial φ j q)

def hessian (φ : Z × E N → ℝ) (q : Z × E N) :=
  (fderiv ℝ (gradient J φ) q).toLinearMap.comp
    (J.subtype.prodMap (LinearMap.id : E N →ₗ[ℝ] E N))

/-- Tangent of the level set of the critical submersion, in ambient coordinates. -/
def fiberTangent (φ : Z × E N → ℝ) (q : Z × E N) :=
  LinearMap.ker (phaseThetaDifferential φ q) ⊓
    LinearMap.ker (fderiv ℝ (phaseLift φ) q).toLinearMap

variable [FiniteDimensional ℝ Z]
def Expected : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {Λ : Set (Cot Z)}, ConicLagrangianPatch Λ → ∀ p ∈ Λ,
    ∃ (I J : Submodule ℝ Z) (A : Z →L[ℝ] I) (B : Z →L[ℝ] J)
      (g : Coord I J → Cot Z) (U : Set (Coord I J)) (V : Set (Cot Z)),
    let m := project I J A
    let S := generating I J B g
    IsCompl I J ∧ (∀ z, (A z : Z) + (B z : Z) = z) ∧
    IsOpen U ∧ IsOpen V ∧ p ∈ V ∧ m p ∈ U ∧
    ContDiffOn ℝ ∞ g U ∧ ContDiffOn ℝ ∞ S U ∧
    (∀ y ∈ V ∩ Λ, m y ∈ U ∧ g (m y) = y) ∧
    ∀ x ∈ U, g x ∈ V ∩ Λ ∧ m (g x) = x ∧ x.2 ≠ 0 ∧
      (∀ r : ℝ, 0 < r → (x.1, r • x.2) ∈ U → S (x.1, r • x.2) = r * S x) ∧
      (∀ v : Coord I J, fderiv ℝ S x v = (g x).2 v.1 - v.2 (B (g x).1)) ∧
      ∀ {N e : ℕ} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ},
        IsCleanPhase Ω φ e Λ → ∀ q ∈ stationaryFiber Ω φ (g x),
        φ q - x.2 (B q.1) = S x ∧ gradient J φ q = (x.2, 0) ∧
        (LinearMap.ker (hessian J φ q)).map
          (J.subtype.prodMap (LinearMap.id : E N →ₗ[ℝ] E N)) = fiberTangent φ q ∧
        Module.finrank ℝ (LinearMap.range (hessian J φ q)) =
          N + Module.finrank ℝ J - e
end JointExpansions.AN19.Mixed
