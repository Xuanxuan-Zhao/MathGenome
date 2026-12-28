import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C03_03
import Mathlib.Analysis.Calculus.Deriv.Basic

open Set Filter Topology
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C04.ConstantRank

namespace Specs.FourVolumeAnalysis.AN02

/-- A centered ambient chart with the level straightened to the zero first block,
and its inverse restricted to that block. The inverse parameter map extends
smoothly (of class C²) over the ambient neighborhood. -/
def rankFiber : Prop :=
  ∀ {n m : ℕ} (U : Set (E n)) (G : E n → E m) (a : E n) (c : E m) (k : ℕ),
  IsOpen U → ContDiffOn ℝ 2 G U → a ∈ U → G a = c → NeighborhoodRank G a k →
  k ≤ min n m ∧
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
    (k = n → Φ.source ∩ G ⁻¹' {c} = {a})

end Specs.FourVolumeAnalysis.AN02
