import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PositiveSpectrum
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TimeDerivative
import Mathlib.Analysis.Normed.Lp.ProdLp

noncomputable section
open ExpandedFA.Unbounded RealNonnegativeSpectralCalculus
open scoped NNReal
namespace FourVolumes.EQ01.DampedData.Expected
universe u

abbrev RealizesType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
  Operator ℝ H H → Calculus (H := H) → Prop

/-- The relation to the original operator. A realization exists by PositiveSpectrum. -/
abbrev RealizesValue : RealizesType.{u} :=
  fun {_H} _ _ _ => fun A C => PositiveOperators.Expected.NonnegativeSelfAdjointValue A ∧
    C.integral coordinate = A ∧ WaveLaws C A

abbrev threeHalvesType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
  Calculus (H := H) → Operator ℝ H H

/-- The multiplier s √s on its maximal spectral domain. -/
abbrev threeHalvesValue : threeHalvesType.{u} :=
  fun {_H} _ _ _ => fun C => C.integral (coordinate * root)

abbrev VType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
  (C : Calculus (H := H)) → Submodule ℝ (WithLp 1 (H × H))

/-- Graph realization of D(√A) with norm ‖x‖ + ‖√A x‖. -/
abbrev VValue : VType.{u} :=
  fun {H} _ _ _ => fun C => (squareRoot C).graph.comap (WithLp.linearEquiv 1 ℝ (H × H)).toLinearMap

abbrev inclusionType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
  (C : Calculus (H := H)) → VValue C →L[ℝ] H

/-- First coordinate of the graph. -/
abbrev inclusionValue : inclusionType.{u} :=
  fun {H} _ _ _ => fun C => (WithLp.fstL 1 ℝ H H).comp (VValue C).subtypeL

abbrev gradientType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
  (C : Calculus (H := H)) → VValue C →L[ℝ] H

/-- Square root on the graph domain. -/
abbrev gradientValue : gradientType.{u} :=
  fun {H} _ _ _ => fun C => (WithLp.sndL 1 ℝ H H).comp (VValue C).subtypeL

abbrev pivotType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
  (C : Calculus (H := H)) → H →L[ℝ] (VValue C →L[ℝ] ℝ)

/-- Embedding of the pivot space into the continuous dual. -/
abbrev pivotValue : pivotType.{u} :=
  fun {H} _ _ _ => fun C => 
    ((ContinuousLinearMap.compL ℝ (VValue C) H ℝ).flip (inclusionValue C)).comp (innerSL ℝ)

abbrev formType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
  (C : Calculus (H := H)) → VValue C →L[ℝ] (VValue C →L[ℝ] ℝ)

/-- The form operator V → V′. -/
abbrev formValue : formType.{u} :=
  fun {H} _ _ _ => fun C => 
    ((ContinuousLinearMap.compL ℝ (VValue C) H ℝ).flip (gradientValue C)).comp ((innerSL ℝ).comp (gradientValue C))

abbrev accelerationType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
  (C : Calculus (H := H)) → ℝ → VValue C → H → (VValue C →L[ℝ] ℝ)

/-- Continuous representative of the distributional acceleration for positive ε. -/
abbrev accelerationValue : accelerationType.{u} :=
  fun {_H} _ _ _ => fun C ε u v => (-ε⁻¹) • (pivotValue C v + formValue C u)

abbrev EnergySolutionType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
  (C : Calculus (H := H)) → ℝ → VValue C → H → (ℝ → VValue C) → (ℝ → H) → Prop

/-- Paths are restricted to the closed half-line, with right derivative at zero.
The equation is tested on every (0,T). Values at negative times are immaterial. -/
abbrev EnergySolutionValue : EnergySolutionType.{u} :=
  fun {_H} _ _ _ => fun C ε x y u v =>
    ε ∈ Set.Ioc (0 : ℝ) 1 ∧
    ContinuousOn u (Set.Ici 0) ∧ ContinuousOn v (Set.Ici 0) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun s => inclusionValue C (u s))
      (v t) (Set.Ici 0) t) ∧
    u 0 = x ∧ v 0 = y ∧
    ∀ T : {t : ℝ // 0 < t}, Time.HasTimeDeriv T (fun t => pivotValue C (v t))
      (fun t => accelerationValue C ε (u t) (v t))

end FourVolumes.EQ01.DampedData.Expected
