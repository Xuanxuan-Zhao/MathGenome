import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Ode
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApOde
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApWeakOde

namespace ShiftLimits.Classical.Ode

universe u v

open Set MeasureTheory
open Specs.OrdinaryV89.ApOde (jet scalarSolution)
open Specs.ShiftLimits.Classical.Ode (rootCoefficients)

theorem normalConvergence : Specs.ShiftLimits.Classical.Ode.normalConvergence.{u, v} :=
  OrdinaryV89.ApOde.normalConvergence

theorem continuousFlow : Specs.ShiftLimits.Classical.Ode.continuousFlow.{u, v} :=
  OrdinaryV89.ApOde.continuousFlow

theorem matrixIVP : Specs.ShiftLimits.Classical.Ode.matrixIVP.{u, v} :=
  OrdinaryV89.ApOde.matrixIVP

theorem continuousMatrixIVP : Specs.ShiftLimits.Classical.Ode.continuousMatrixIVP.{u, v} :=
  OrdinaryV89.ApOde.continuousMatrixIVP

theorem companionSystem : Specs.ShiftLimits.Classical.Ode.companionSystem.{u} :=
  OrdinaryV89.ApOde.companionSystem

theorem scalarIVP : Specs.ShiftLimits.Classical.Ode.scalarIVP.{u} :=
  OrdinaryV89.ApOde.scalarIVP

theorem continuousScalarIVP : Specs.ShiftLimits.Classical.Ode.continuousScalarIVP.{u} :=
  OrdinaryV89.ApOde.continuousScalarIVP

private theorem continuousRootCoefficients {𝕜 : Type u} [RCLike 𝕜] (n : ℕ) :
    Continuous (rootCoefficients (𝕜 := 𝕜) (n := n)) := by
  apply continuous_pi
  intro j
  have hj : j.val ≤ (Finset.univ : Finset (Fin (n + 1))).card := by
    simp
  simp only [rootCoefficients, sub_eq_add_neg, ← map_neg,
    Finset.prod_X_add_C_coeff _ _ hj]
  exact continuous_finsetSum _ fun s _ ↦
    continuous_finsetProd _ fun i _ ↦ (continuous_apply i).neg

theorem continuousRootIVP : Specs.ShiftLimits.Classical.Ode.continuousRootIVP.{u} := by
  intro 𝕜 _ n
  let Param := (Fin (n + 1) → 𝕜) × EuclideanSpace 𝕜 (Fin (n + 1)) × ℝ
  have hparams : Continuous (fun p : Param ↦ (rootCoefficients p.1, p.2)) :=
    (((continuousRootCoefficients (𝕜 := 𝕜) n).comp continuous_fst).prodMk continuous_snd)
  have hjet : Continuous (fun p : Param ↦ jet n (scalarSolution p.1 p.2.1) p.2.2) :=
    continuousScalarIVP (𝕜 := 𝕜) n
  change Continuous (fun p : Param ↦ jet n (scalarSolution (rootCoefficients p.1) p.2.1) p.2.2)
  simpa only [Function.comp_def] using hjet.comp hparams

theorem realTests : Specs.ShiftLimits.Classical.Ode.realTests.{u} := by
  intro 𝕜 _ I v g hv hg
  exact OrdinaryV89.ApWeakDerivative.hasWeakDerivative_iff_realTests hv hg

theorem weakDerivativeZero : Specs.ShiftLimits.Classical.Ode.weakDerivativeZero.{u} :=
  OrdinaryV89.ApWeakDerivative.weakDerivativeZero

theorem weakDerivativePrimitive : Specs.ShiftLimits.Classical.Ode.weakDerivativePrimitive.{u} :=
  OrdinaryV89.ApWeakDerivative.weakDerivativePrimitive

theorem weakDerivativeMul : Specs.ShiftLimits.Classical.Ode.weakDerivativeMul.{u} :=
  OrdinaryV89.ApWeakDerivative.weakDerivativeMul

theorem firstOrderSolutions : Specs.ShiftLimits.Classical.Ode.firstOrderSolutions.{u} :=
  OrdinaryV89.ApWeakDerivative.firstOrderSolutions

theorem classicalRepresentative : Specs.ShiftLimits.Classical.Ode.classicalRepresentative.{u} :=
  OrdinaryV89.ApWeakOde.classicalRepresentative

theorem uniqueContinuation : Specs.ShiftLimits.Classical.Ode.uniqueContinuation.{u} :=
  OrdinaryV89.ApWeakOde.uniqueContinuation

theorem classicalRepresentativeVanishes :
    Specs.ShiftLimits.Classical.Ode.classicalRepresentativeVanishes.{u} := by
  intro 𝕜 _ I J v g a b hI hOrd hv hg hvg hfact hJ hOrdJ hne hJI hzero u hu hvu
  exact Measure.eqOn_open_of_ae_eq
    (hvu.symm.trans (uniqueContinuation a b hI hOrd hv hg hvg hfact hJ hOrdJ hne hJI hzero))
    hI hu continuousOn_const

end ShiftLimits.Classical.Ode
