import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Diffeomorphism
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C08.MovingDomains

noncomputable section
open Set D04
open Specs.D04.C08.MovingDomains.Model
open Specs.D04.C06.JordanRegions.Model
namespace Specs.FourVolumeAnalysis.AN02

def transportJordan : Prop :=
  ∀ {m n : ℕ} (J : Set (E n)) (P : Set (E m)) (W : Set (E n))
    (Θ : E m × E n → E n) (e : Family m n)
    (O : Set (E m × E n)) (f : E m × E n → ℝ),
    Jordan J → IsOpen P → IsOpen W → closure J ⊆ W →
    ContDiffOn ℝ 2 Θ (P ×ˢ W) →
    (∀ p ∈ P, IsC1DiffeomorphismValue W (e p).target (e p)) →
    (∀ p ∈ P, ∀ x ∈ W, e p x = Θ (p, x)) →
    IsOpen O → ContDiffOn ℝ 1 f O →
    (∀ p ∈ P, ∀ x ∈ closure J, (p, Θ (p, x)) ∈ O) →
    RegularFamily P W e ∧ MixedCommutes P W e ∧
    ContDiffOn ℝ 1 (movingIntegral J e f) P ∧
    ∀ p ∈ P,
      (e p) '' J = (fun x => Θ (p, x)) '' J ∧
      Jordan ((e p) '' J) ∧ RegionIntegrable (fun y : (e p) '' J => f (p, y)) ∧
      ∀ h : E m,
        (∀ y ∈ (e p).target, velocity e p h y =
          fderiv ℝ (fun q => Θ (q, (e p).symm y)) p h) ∧
        RegionIntegrable (fun y : (e p) '' J => spatialIntegrand e f p h y) ∧
        fderiv ℝ (movingIntegral J e f) p h =
          regionIntegral (fun y : (e p) '' J => spatialIntegrand e f p h y)

end Specs.FourVolumeAnalysis.AN02
