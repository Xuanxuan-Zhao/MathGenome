import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Inertia
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C05.Morse

open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C05.Morse (NormalForm)

namespace Specs.FourVolumeAnalysis.AN02

def morse_finite : Prop :=
  ∀ {n : ℕ} (r : ℕ), 1 ≤ r → ∀ (U : Set (E n)) (f : E n → ℝ) (a : E n),
    IsOpen U → a ∈ U → ContDiffOn ℝ (↑(r + 2 : ℕ)) f U → fderiv ℝ f a = 0 →
    (∀ v, (∀ u, higherDifferential 2 f a ![v,u] = 0) → v = 0) →
    ∃ p q : ℕ,
      IsGreatest (subspaceDims (fun v => 0 < higherDifferential 2 f a ![v,v])) p ∧
      IsGreatest (subspaceDims (fun v => higherDifferential 2 f a ![v,v] < 0)) q ∧
      p + q = n ∧ NormalForm r U f a p

def morse_smooth : Prop :=
  ∀ {n : ℕ} (U : Set (E n)) (f : E n → ℝ) (a : E n),
    IsOpen U → a ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f a = 0 →
    (∀ v, (∀ u, higherDifferential 2 f a ![v,u] = 0) → v = 0) →
    ∃ p q : ℕ,
      IsGreatest (subspaceDims (fun v => 0 < higherDifferential 2 f a ![v,v])) p ∧
      IsGreatest (subspaceDims (fun v => higherDifferential 2 f a ![v,v] < 0)) q ∧
      p + q = n ∧ NormalForm ∞ U f a p

end Specs.FourVolumeAnalysis.AN02
