import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_01
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C06.SlicingAndMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace Specs.FourVolumeAnalysis.AN02.Integration
open Specs.D04.C06.DarbouxIntegral.Model Specs.D04.C06.JordanRegions.Model
open Specs.D04.C06.SlicingAndMoments.Model

/-- The data live on the closures of the base and the full region.
The same iterated integral applies to all four endpoint conventions. -/
def regionsBetweenGraphsType : Prop :=
  ∀ {p : ℕ}, 0 < p → ∀ (A : Set (E p)), Jordan A →
  ∀ (a b : closure A → ℝ), Continuous a → Continuous b → (∀ x, a x ≤ b x) →
  let l := closureExtension a
  let u := closureExtension b
  let S := between A l u true true
  Bornology.IsBounded S ∧ Jordan S ∧
  RegionIntegrable (fun x : A => u x - l x) ∧
  ∀ il iu : Bool,
    let T := between A l u il iu
    Jordan T ∧ volume T = regionIntegral (fun x : A => u x - l x) ∧
    ∀ f : closure S → ℝ, Continuous f →
      let F := closureExtension f
      let g := fun x : A => ∫ t in l x..u x, F (stackPoint x t)
      (∀ x : A, IntervalIntegrable (fun t => F (stackPoint x t)) MeasureTheory.volume
          (l x) (u x) ∧ sliceIntegral l u F x = g x) ∧
      RegionIntegrable (fun z : T => F z) ∧ RegionIntegrable g ∧
      regionIntegral (fun z : T => F z) = regionIntegral g
end Specs.FourVolumeAnalysis.AN02.Integration
