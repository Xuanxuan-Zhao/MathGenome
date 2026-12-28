import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C03_03
import Mathlib.Topology.Maps.Basic

open Set Topology
open scoped ContDiff
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C04.ConstantRank

namespace Specs.FourVolumeAnalysis.AN02

/-- U is the open neighborhood of regularity, which can be any such
neighborhood inside the original domain. At rank m all outputs are
the corresponding input coordinates. -/
def submersion_coordinates : Prop :=
  ∀ {n m : ℕ} (r : ℕ∞ω) (U : Set (E n)) (f : E n → E m) (a : E n),
    1 ≤ r → IsOpen U → ContDiffOn ℝ r f U → a ∈ U →
    Function.Surjective (fderiv ℝ f a) →
    m ≤ n ∧ NeighborhoodRank f a m ∧ RankNormalForm r U f a m ∧
    ∀ S ∈ 𝓝 a, f '' S ∈ 𝓝 (f a)

/-- At rank n the normal projection copies all n coordinates and pads
with zeros. The homeomorphism realizes the restriction on its image. -/
def immersion_coordinates : Prop :=
  ∀ {n m : ℕ} (r : ℕ∞ω) (U : Set (E n)) (f : E n → E m) (a : E n),
    1 ≤ r → IsOpen U → ContDiffOn ℝ r f U → a ∈ U →
    Function.Injective (fderiv ℝ f a) →
    n ≤ m ∧ NeighborhoodRank f a n ∧ RankNormalForm r U f a n ∧
    ∃ X : Set (E n), IsOpen X ∧ a ∈ X ∧ X ⊆ U ∧
      IsEmbedding (fun x : X => f x) ∧
      ∃ e : X ≃ₜ (f '' X), ∀ x : X, (e x).val = f x

end Specs.FourVolumeAnalysis.AN02
