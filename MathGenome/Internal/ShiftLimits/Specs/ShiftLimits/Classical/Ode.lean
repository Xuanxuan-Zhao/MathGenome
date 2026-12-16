import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApOde
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApWeakOde
import Mathlib.RingTheory.Polynomial.Vieta

namespace Specs.ShiftLimits.Classical.Ode

open Specs.OrdinaryV89.ApOde (jet scalarSolution)
open OrdinaryV89.ApWeakDerivative (HasWeakDerivative)
open Set MeasureTheory
open scoped ContDiff

universe u v

def normalConvergence : Prop := Specs.OrdinaryV89.ApOde.normalConvergence.{u, v}
def continuousFlow : Prop := Specs.OrdinaryV89.ApOde.continuousFlow.{u, v}
def matrixIVP : Prop := Specs.OrdinaryV89.ApOde.matrixIVP.{u, v}
def continuousMatrixIVP : Prop := Specs.OrdinaryV89.ApOde.continuousMatrixIVP.{u, v}
def companionSystem : Prop := Specs.OrdinaryV89.ApOde.companionSystem.{u}
def scalarIVP : Prop := Specs.OrdinaryV89.ApOde.scalarIVP.{u}
def continuousScalarIVP : Prop := Specs.OrdinaryV89.ApOde.continuousScalarIVP.{u}

/-- Lower coefficients of the monic polynomial with the given roots,
counted with multiplicity. -/
noncomputable def rootCoefficients {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}
    (r : Fin (n + 1) → 𝕜) (j : Fin (n + 1)) : 𝕜 :=
  (∏ i, (Polynomial.X - Polynomial.C (r i))).coeff j.val

/-- The solution jet varies continuously even at tuples containing equal roots. -/
def continuousRootIVP : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜], ∀ n : ℕ,
    Continuous (fun p : (Fin (n + 1) → 𝕜) × EuclideanSpace 𝕜 (Fin (n + 1)) × ℝ =>
      jet n (scalarSolution (rootCoefficients p.1) p.2.1) p.2.2)

/-- Real smooth tests give the same distributional derivative for both scalar fields. -/
def realTests : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {I : Set ℝ} {v g : ℝ → 𝕜},
    LocallyIntegrableOn v I → LocallyIntegrableOn g I →
    (HasWeakDerivative I v g ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I →
        (∫ x, deriv φ x • v x) = -(∫ x, φ x • g x))

def weakDerivativeZero : Prop :=
  OrdinaryV89.ApWeakDerivative.Spec.weakDerivativeZero.{u}
def weakDerivativePrimitive : Prop :=
  OrdinaryV89.ApWeakDerivative.Spec.weakDerivativePrimitive.{u}
def weakDerivativeMul : Prop :=
  OrdinaryV89.ApWeakDerivative.Spec.weakDerivativeMul.{u}
def firstOrderSolutions : Prop :=
  OrdinaryV89.ApWeakDerivative.Spec.firstOrderSolutions.{u}
def classicalRepresentative : Prop :=
  OrdinaryV89.ApWeakOde.Spec.classicalRepresentative.{u}
def uniqueContinuation : Prop :=
  OrdinaryV89.ApWeakOde.Spec.uniqueContinuation.{u}

/-- Vanishing on the subinterval propagates pointwise for the classical representative. -/
def classicalRepresentativeVanishes : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {I J : Set ℝ} {v g : ℝ → 𝕜} (a b : 𝕜),
    IsOpen I → OrdConnected I →
    (∀ K : Set ℝ, K ⊆ I → IsCompact K → MemLp v 2 (volume.restrict K)) →
    (∀ K : Set ℝ, K ⊆ I → IsCompact K → MemLp g 2 (volume.restrict K)) →
    HasWeakDerivative I v g →
    HasWeakDerivative I (fun x ↦ g x - b * v x) (fun x ↦ a * (g x - b * v x)) →
    IsOpen J → OrdConnected J → J.Nonempty → J ⊆ I → v =ᵐ[volume.restrict J] 0 →
    ∀ u : ℝ → 𝕜, ContinuousOn u I → v =ᵐ[volume.restrict I] u → EqOn u 0 I

end Specs.ShiftLimits.Classical.Ode
