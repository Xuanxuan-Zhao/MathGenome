import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZContinuation
import Mathlib.Analysis.Meromorphic.Order

namespace LocalUniformity.Eisenstein.WeakSpec

open Filter MeasureTheory
open scoped Topology
open Hyperbolic ZQuotientSpec ZEnergySpec ZSeriesSpec ZContinuationSpec
open KubSpec (Group level)

noncomputable section

local instance orbitBorel (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) :=
  borel (OrbitSpace H)

/-- A meromorphic continuation of the series multiplied by a compact smooth
cutoff. Equality with the original series is in the scalar component of the
energy space, and as a germ on the original half-plane. -/
def IsLocalContinuation {H : Subgroup Group} {d : VolumeFrame H}
    (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (χ : OrbitSpace H → ℂ)
    (Fχ : ℂ → EnergySpace d) : Prop :=
  MeromorphicOn Fχ continuationDomain ∧
    ∀ s ∈ convergenceDomain, ∀ᶠ z in 𝓝[≠] s,
      ∃ f : OrbitSpace H → ℂ,
        (∀ p : Upper, f (project H p) = combination ν π a p.val z) ∧
        Represents (Fχ z) (χ * f)

/-- Order zero includes removable singularities. The test against every
point of the cutoff profile is equivalent to testing all its end coefficients,
since the only singular term of that profile on an end is its mean residue
times `χ(y) * y^(2-s*)`, with `χ = 1` on the high part of the end. -/
def CutoffPoleBound {H : Subgroup Group} (V₀ : ℂ → OrbitSpace H → ℂ) (n : ℕ) : Prop :=
  ∀ x, -(n : ℤ) ≤ meromorphicOrderAt (fun s => V₀ s x) criticalParameter

/-- The order bound for the same continuation as in the preceding section,
both for the energy remainder and for every compact localization of the
full series. -/
def poleOrderStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (H : Subgroup Group),
    let m := level * π.val
    Geometry H m → CommonInvariance ν π H →
    ∀ T ≥ (2 : ℝ), ∀ (d : VolumeFrame H) (e : Ends H m T),
      ∃ (V₀ : ℂ → OrbitSpace H → ℂ) (B : ℂ → ScalarL2 d)
        (S : Submodule ℂ (EnergySpace d)) (U₀ : ℂ → S),
        cutoffData d e ν π a V₀ B ∧
        IsClosed (S : Set (EnergySpace d)) ∧ (∀ u, u ∈ S ↔ HasZeroMeans e u) ∧
        MeromorphicOn U₀ continuationDomain ∧
        (∀ n, CutoffPoleBound V₀ n →
          -(n : ℤ) ≤ meromorphicOrderAt U₀ criticalParameter) ∧
        ∀ χ : OrbitSpace H → ℂ, SmoothTest χ →
          ∃ Fχ : ℂ → EnergySpace d,
            IsLocalContinuation ν π a χ Fχ ∧
            (∀ s ∈ continuationDomain, ∀ᶠ z in 𝓝[≠] s,
              Represents (Fχ z) (fun x => χ x * (scalarMap d (U₀ z).val x + V₀ z x))) ∧
            (∀ n, CutoffPoleBound V₀ n →
              -(n : ℤ) ≤ meromorphicOrderAt Fχ criticalParameter) ∧
            -(1 : WithTop ℤ) ≤ meromorphicOrderAt Fχ criticalParameter

/-- For an at-most-simple pole the residue is the limit of the once
regularized family. This gives zero also in the removable case. -/
def HasResidue {E : Type*} [TopologicalSpace E] [SMul ℂ E]
    (F : ℂ → E) (r : E) : Prop :=
  Tendsto (fun z => (z - criticalParameter) • F z) (𝓝[≠] criticalParameter) (𝓝 r)

def residueComparisonStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (H : Subgroup Group),
    let m := level * π.val
    Geometry H m → CommonInvariance ν π H →
    ∀ (d : VolumeFrame H) (χ : OrbitSpace H → ℂ), SmoothTest χ →
      ∃ (Uχ Vχ : ℂ → EnergySpace d) (rU rV : EnergySpace d),
        IsLocalContinuation ν π ![0, 1, 0] χ Uχ ∧ HasResidue Uχ rU ∧
        IsLocalContinuation ν π ![0, 0, 1] χ Vχ ∧ HasResidue Vχ rV ∧
        rU = ((primeNorm π ^ (1 / 3 : ℝ) : ℝ) : ℂ) • rV

def nonzeroResidueStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (H : Subgroup Group),
    let m := level * π.val
    Geometry H m → CommonInvariance ν π H →
    ∀ d : VolumeFrame H,
      ∃ (χ : OrbitSpace H → ℂ) (Eχ : ℂ → EnergySpace d) (rE : EnergySpace d),
        SmoothTest χ ∧ IsLocalContinuation ν π ![1, 0, 0] χ Eχ ∧
        HasResidue Eχ rE ∧ scalarMap d rE ≠ 0

end
end LocalUniformity.Eisenstein.WeakSpec
