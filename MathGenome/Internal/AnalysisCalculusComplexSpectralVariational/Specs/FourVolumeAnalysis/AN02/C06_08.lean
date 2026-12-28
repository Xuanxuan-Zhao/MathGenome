import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C03_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C06_05

open Set
open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C04.RegularLevel.Model
open Specs.D04.C05.Morse (standardQuadratic)

namespace Specs.FourVolumeAnalysis.AN02

/-- The forward coordinates extend to O. They invert ψ on the part of the
level in O. The two counts refer to the fixed-multiplier form on the kernel. -/
def LevelMorseStatement (k r : ℕ∞ω) : Prop :=
  ∀ {n q : ℕ} (U : Set (E n)) (f : E n → ℝ) (G : E n → E q)
    (c : E q) (a : E n) (ℓ : E q →L[ℝ] ℝ),
    IsOpen U → a ∈ level U G c → ContDiffOn ℝ k f U → ContDiffOn ℝ k G U →
    Function.Surjective (fderiv ℝ G a) → fderiv ℝ f a = ℓ.comp (fderiv ℝ G a) →
    let T := LinearMap.ker (fderiv ℝ G a).toLinearMap
    let B := fun v w : T => higherDifferential 2 (fun x => f x - ℓ (G x)) a ![v.val,w.val]
    (∀ v, (∀ w, B v w = 0) → v = 0) →
    ∃ p m : ℕ, IsGreatest (subspaceDims (fun v => 0 < B v v)) p ∧
      IsGreatest (subspaceDims (fun v => B v v < 0)) m ∧ p + m = n - q ∧
      ∃ (O : Set (E n)) (Y : Set (E (n-q))) (χ : E n → E (n-q)) (ψ : E (n-q) → E n),
        IsOpen O ∧ O ⊆ U ∧ a ∈ O ∧ IsOpen Y ∧ 0 ∈ Y ∧
        MapsTo χ (level U G c ∩ O) Y ∧ MapsTo ψ Y (level U G c ∩ O) ∧
        LeftInvOn ψ χ (level U G c ∩ O) ∧ RightInvOn ψ χ Y ∧
        χ a = 0 ∧ ψ 0 = a ∧ ContDiffOn ℝ r χ O ∧ ContDiffOn ℝ r ψ Y ∧
        ∀ y ∈ Y, f (ψ y) = f a + standardQuadratic p y

def level_morse_finite : Prop := ∀ r : ℕ, 1 ≤ r → LevelMorseStatement (↑(r + 2 : ℕ)) r

def level_morse_smooth : Prop := LevelMorseStatement ∞ ∞

end Specs.FourVolumeAnalysis.AN02
