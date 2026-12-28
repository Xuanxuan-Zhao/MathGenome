import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.RankMultiplier
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.ChartTests

open Set Filter Topology
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C04.ConstantRank
open Specs.D04.C05.ExtremaInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

/-- AN02-C06-06. Local straightening, multipliers and second variation
on a level of locally constant rank, including zero-dimensional fibers. -/
def constantRankSecondVariation : Prop :=
  ∀ {n m : ℕ} (U : Set (E n)) (f : E n → ℝ) (G : E n → E m)
    (a : E n) (c : E m) (k : ℕ),
    IsOpen U → ContDiffOn ℝ 2 f U → ContDiffOn ℝ 2 G U →
    a ∈ U → G a = c → NeighborhoodRank G a k →
    let M := {x ∈ U | G x = c}
    let T := LinearMap.ker (fderiv ℝ G a).toLinearMap
    let B := fun (l : E m →L[ℝ] ℝ) (v w : E n) =>
      higherDifferential 2 (fun x => f x - l (G x)) a ![v,w]
    (k ≤ min n m ∧
      ∃ (Φ : OpenPartialHomeomorph (E n) (E n)) (J : E (n-k) →L[ℝ] E n)
        (V : Set (E (n-k))) (θ : E (n-k) → E n) (π : E n → E (n-k)),
        a ∈ Φ.source ∧ Φ.source ⊆ U ∧ Φ a = 0 ∧
        ContDiffOn ℝ 2 Φ Φ.source ∧ ContDiffOn ℝ 2 Φ.symm Φ.target ∧
        Function.Injective J ∧ Set.range J = {u | normalProjection n m k u = 0} ∧
        (∀ x ∈ Φ.source, G x = c ↔ Φ x ∈ Set.range J) ∧
        V = J ⁻¹' Φ.target ∧ IsOpen V ∧ (0 : E (n-k)) ∈ V ∧
        θ = Φ.symm ∘ J ∧ θ 0 = a ∧ ContDiffOn ℝ 2 θ V ∧ ContDiffOn ℝ 2 π Φ.source ∧
        MapsTo θ V (Φ.source ∩ G ⁻¹' {c}) ∧ MapsTo π (Φ.source ∩ G ⁻¹' {c}) V ∧
        InvOn θ π (Φ.source ∩ G ⁻¹' {c}) V ∧
        Function.Injective (fderiv ℝ θ 0) ∧
        LinearMap.range (fderiv ℝ θ 0).toLinearMap = LinearMap.ker (fderiv ℝ G a).toLinearMap ∧
        (∀ v : E n, fderiv ℝ G a v = 0 ↔
          ∃ γ : ℝ → E n, γ 0 = a ∧ ContDiffAt ℝ 1 γ 0 ∧ HasDerivAt γ v 0 ∧
            ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U ∧ G (γ t) = c) ∧
        (k = n → Φ.source ∩ G ⁻¹' {c} = {a})) ∧
    (IsLocalExtrOn f M a → ∃ l : E m →L[ℝ] ℝ, fderiv ℝ f a = l.comp (fderiv ℝ G a)) ∧
    ∀ ℓ : E m →L[ℝ] ℝ, fderiv ℝ f a = ℓ.comp (fderiv ℝ G a) →
    (∀ l : E m →L[ℝ] ℝ, fderiv ℝ f a = l.comp (fderiv ℝ G a) →
      EqOn ℓ l (LinearMap.range (fderiv ℝ G a).toLinearMap) ∧
      ∀ v ∈ T, ∀ w ∈ T, B ℓ v w = B l v w) ∧
    (LocalMinimumOn M f a → ∀ v ∈ T, 0 ≤ B ℓ v v) ∧
    (LocalMaximumOn M f a → ∀ v ∈ T, B ℓ v v ≤ 0) ∧
    ((∀ v ∈ T, v ≠ 0 → 0 < B ℓ v v) → StrictLocalMinimumOn M f a ∧
      ∃ b > 0, ∀ᶠ x in 𝓝[M] a, f a + b * ‖x - a‖ ^ 2 ≤ f x) ∧
    ((∀ v ∈ T, v ≠ 0 → B ℓ v v < 0) → StrictLocalMaximumOn M f a ∧
      ∃ b > 0, ∀ᶠ x in 𝓝[M] a, f x ≤ f a - b * ‖x - a‖ ^ 2) ∧
    ((∃ v ∈ T, 0 < B ℓ v v) → (∃ v ∈ T, B ℓ v v < 0) → SaddlePoint M f a)

end Specs.FourVolumeAnalysis.AN02
