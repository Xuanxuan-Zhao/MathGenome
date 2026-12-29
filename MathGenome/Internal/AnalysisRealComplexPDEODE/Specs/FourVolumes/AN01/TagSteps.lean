import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D02_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D02_03
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

open Set MeasureTheory SingleVariableAnalysis.Riemann

namespace Specs.FourVolumes.AN01.TagSteps

abbrev stepType := {a b : ℝ} → (P : Partition a b) → Tagging P → (ℝ → ℝ) → ℝ → ℝ → ℝ

noncomputable def stepValue : stepType := fun {a _} P t f c x =>
  ({a} : Set ℝ).indicator (fun _ => c) x +
    ∑ i : Fin P.n, (Ioc (P.point i.castSucc) (P.point i.succ)).indicator (fun _ => f (t i)) x

def cover : Prop := ∀ {a b : ℝ} (P : Partition a b),
  let S := fun i : Fin P.n => Ioc (P.point i.castSucc) (P.point i.succ)
  (∀ i, MeasurableSet (S i)) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧ (⋃ i, S i) = Ioc a b

def values : Prop := ∀ {a b : ℝ} (P : Partition a b) (t : Tagging P) (f : ℝ → ℝ) (c : ℝ),
  stepValue P t f c a = c ∧
  (∀ x ∉ Icc a b, stepValue P t f c x = 0) ∧
  (∀ i : Fin P.n, ∀ x ∈ Ioc (P.point i.castSucc) (P.point i.succ),
    stepValue P t f c x = f (t i) ∧ dist x (t i : ℝ) ≤ mesh P) ∧
  Measurable (stepValue P t f c)

def integral : Prop := ∀ {a b : ℝ} (h : a < b) (F : ℝ → ℝ), BVValue F a b →
  RightContinuousOnValue F a b → ∀ (P : Partition a b) (t : Tagging P) (f : ℝ → ℝ) (c : ℝ),
  Integrable (stepValue P t f c) (dFValue F a b).totalVariation ∧
  (∫ᵛ x, stepValue P t f c x ∂•(dFValue F a b)) = D02_10.sumValue h P t f F

end Specs.FourVolumes.AN01.TagSteps
