import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZContinuationInitialEnergy
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZEnergy
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZInverse
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Meromorphic.IsolatedZeros

namespace LocalUniformity.Eisenstein.ZContinuationSpec

open MeasureTheory Topology Filter
open scoped InnerProductSpace ContDiff
open Hyperbolic ZSeriesSpec ZQuotientSpec ZEnergySpec
open KubSpec (Group level)

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000

attribute [local instance] ZEnergySpec.orbitBorel

abbrev eigenvalue := ZContinuationCutoffSpec.eigenvalue
abbrev convergenceDomain := ZContinuationInitialEnergySpec.convergenceDomain
abbrev continuationDomain := CuspSpec.continuationDomain
abbrev combination := ZContinuationInitialEnergySpec.combination
abbrev CommonInvariance := ZContinuationInitialEnergySpec.CommonInvariance
abbrev meanLeading := ZContinuationInitialEnergySpec.meanLeading
abbrev combinationMean := ZContinuationInitialEnergySpec.combinationMean

def heightMeanStatement : Prop :=
  ∀ ν π a g, ∃ b : ℂ → ℂ, AnalyticOnNhd ℂ b continuationDomain ∧
    ∀ y > (0 : ℝ), ∀ s ∈ convergenceDomain,
      combinationMean ν π a g y s =
        meanLeading ν π a g * (y : ℂ) ^ s +
          (b s / (s - criticalParameter)) * (y : ℂ) ^ (2 - s)

abbrev translatedTerm := ZContinuationInitialEnergySpec.translatedTerm
abbrev translatedSize := ZContinuationInitialEnergySpec.translatedSize

def decayStatement : Prop := ZContinuationInitialEnergySpec.decayStatement

abbrev IsHeightCutoff := ZContinuationCutoffSpec.IsHeightCutoff

def WeakEquation {H : Subgroup Group} {d : VolumeFrame H}
    (s : ℂ) (u v : EnergySpace d) (B : ScalarL2 d) : Prop :=
  energyPair u v - (1 + eigenvalue s) * l2Pair (scalarMap d u) (scalarMap d v) =
    l2Pair B (scalarMap d v)

abbrev Represents := @ZContinuationInitialEnergySpec.Represents

def cutoffData {H : Subgroup Group} {m : Integer} {T : ℝ}
    (d : VolumeFrame H) (e : Ends H m T) (ν : Character) (π : PrimaryPrime)
    (a : Fin 3 → ℂ) (V₀ : ℂ → OrbitSpace H → ℂ) (B : ℂ → ScalarL2 d) : Prop :=
  ∃ (χ : Fin e.count → ℝ → ℝ) (b : Fin e.count → ℂ → ℂ),
    (∀ i, IsHeightCutoff T (χ i) ∧ AnalyticOnNhd ℂ (b i) continuationDomain ∧
      ∀ y > 0, ∀ s ∈ convergenceDomain,
        combinationMean ν π a (e.endAt i).representative y s =
          meanLeading ν π a (e.endAt i).representative * (y : ℂ) ^ s +
            (b i s / (s - criticalParameter)) * (y : ℂ) ^ (2 - s)) ∧
    MeromorphicOn B continuationDomain ∧
    ∀ s ∈ continuationDomain, s ≠ criticalParameter →
      (∀ i z (y : Set.Ioi T), V₀ s ((e.endAt i).coord (z, y)).val =
        (χ i y : ℂ) *
          (meanLeading ν π a (e.endAt i).representative * (y.val : ℂ) ^ s +
            (b i s / (s - criticalParameter)) * (y.val : ℂ) ^ (2 - s))) ∧
      (∀ x ∉ tail e T, V₀ s x = 0) ∧
      ContDiffOn ℝ ∞ (liftScalar (V₀ s)) upper ∧
      (∃ Bₛ : OrbitSpace H → ℂ, (fun x => B s x) =ᵐ[d.measure] Bₛ ∧
        Function.support Bₛ ⊆ tail e T \ tail e (2 * T) ∧
        ∀ p : Upper, Bₛ (project H p) =
          -(laplacian (liftScalar (V₀ s)) p.val - eigenvalue s * V₀ s (project H p)))

def cutoffStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (H : Subgroup Group),
    let m := level * π.val
    Geometry H m → CommonInvariance ν π H →
    ∀ T ≥ (2 : ℝ), ∀ (d : VolumeFrame H) (e : Ends H m T),
      ∃ V₀ B, cutoffData d e ν π a V₀ B

abbrev TruncatedInEnergy := @ZContinuationInitialEnergySpec.TruncatedInEnergy

def initialStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (H : Subgroup Group),
    let m := level * π.val
    Geometry H m → CommonInvariance ν π H →
    ∀ T ≥ (2 : ℝ), ∀ (d : VolumeFrame H) (e : Ends H m T) V₀ B,
      cutoffData d e ν π a V₀ B →
      ∀ s ∈ convergenceDomain, ∃ (u : EnergySpace d) (f : OrbitSpace H → ℂ),
        (∀ p : Upper, f (project H p) = combination ν π a p.val s) ∧
        Represents u (f - V₀ s) ∧ HasZeroMeans e u ∧
        TruncatedInEnergy e (f - V₀ s) u ∧ ∀ v, WeakEquation s u v (B s)

/-- The inclusion and its adjoint use the energy norm on the closed
mean-zero subspace, and the volume norm on the range space. -/
def inclusion {H : Subgroup Group} (d : VolumeFrame H)
    (S : Submodule ℂ (EnergySpace d)) : S →L[ℂ] ScalarL2 d :=
  (scalarMap d).comp S.subtypeL

set_option backward.isDefEq.respectTransparency false in
def resolventStatement : Prop :=
  ∀ (H : Subgroup Group) (d : VolumeFrame H) (S : Submodule ℂ (EnergySpace d)),
    ∀ hS : IsClosed (S : Set (EnergySpace d)), finiteRankApproximation d S →
    ∀ B : ℂ → ScalarL2 d, MeromorphicOn B continuationDomain →
    ∀ u : ℂ → S, (∀ s ∈ convergenceDomain, ∀ v, WeakEquation s (u s).val v (B s)) →
    letI : CompleteSpace (EnergySpace d) :=
      (Submodule.span ℂ {a | SmoothGraph d a}).isClosed_topologicalClosure.completeSpace_coe
    letI : CompleteSpace S := completeSpace_coe_iff_isComplete.mpr hS.isComplete
    let i := inclusion d S
    let iAdj := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := S) (F := ScalarL2 d) i
    let K : S →L[ℂ] S := iAdj.comp i
    let b := fun s => iAdj (B s)
    let U₀ := fun s => (Ring.inverse (1 - (1 + eigenvalue s) • K)) (b s)
    ZInverseSpec.Approximable K ∧
      (∀ u v : S, energyPair (K u).val v.val = l2Pair (i u) (i v)) ∧
      (∀ s (v : S), energyPair (b s).val v.val = l2Pair (B s) (i v)) ∧
      MeromorphicOn U₀ continuationDomain ∧
      (∀ s ∈ convergenceDomain, IsUnit (1 - (1 + eigenvalue s) • K) → U₀ s = u s) ∧
      ∀ v, ∀ s ∈ continuationDomain, ∀ᶠ z in 𝓝[≠] s, WeakEquation z (U₀ z).val v (B z)

/-- Local energy is measured by multiplication by compact smooth cutoffs.
The full weak equation is tested against every compactly supported smooth
function, using a cutoff identically one on a neighborhood of its support. -/
def localContinuationStatement : Prop :=
  ∀ (ν : Character) (π : PrimaryPrime) (a : Fin 3 → ℂ) (H : Subgroup Group),
    let m := level * π.val
    Geometry H m → CommonInvariance ν π H →
    ∀ T ≥ (2 : ℝ), ∀ (d : VolumeFrame H) (e : Ends H m T),
      ∃ (V₀ : ℂ → OrbitSpace H → ℂ) (B : ℂ → ScalarL2 d)
        (S : Submodule ℂ (EnergySpace d)) (U₀ : ℂ → S),
        cutoffData d e ν π a V₀ B ∧
        IsClosed (S : Set (EnergySpace d)) ∧ (∀ u, u ∈ S ↔ HasZeroMeans e u) ∧
        MeromorphicOn U₀ continuationDomain ∧
        (∀ s ∈ convergenceDomain, ∀ᶠ z in 𝓝[≠] s,
          ∃ f : OrbitSpace H → ℂ,
            (∀ p : Upper, f (project H p) = combination ν π a p.val z) ∧
            Represents (U₀ z).val (f - V₀ z)) ∧
        (∀ v, ∀ s ∈ continuationDomain, ∀ᶠ z in 𝓝[≠] s, WeakEquation z (U₀ z).val v (B z)) ∧
        (∀ φ : OrbitSpace H → ℂ, SmoothTest φ →
          ∃ (χ : OrbitSpace H → ℂ) (O : Set (OrbitSpace H)) (v : EnergySpace d),
            SmoothTest χ ∧ IsOpen O ∧ tsupport φ ⊆ O ∧
              Set.EqOn χ (fun _ => 1) O ∧ Represents v φ) ∧
        ∀ χ : OrbitSpace H → ℂ, SmoothTest χ →
          ∃ Fχ : ℂ → EnergySpace d, MeromorphicOn Fχ continuationDomain ∧
            (∀ s ∈ continuationDomain, ∀ᶠ z in 𝓝[≠] s,
              Represents (Fχ z) (fun x => χ x * (scalarMap d (U₀ z).val x + V₀ z x))) ∧
            ∀ (φ : OrbitSpace H → ℂ), SmoothTest φ →
              (∃ O : Set (OrbitSpace H), IsOpen O ∧ tsupport φ ⊆ O ∧
                Set.EqOn χ (fun _ => 1) O) →
              ∀ v : EnergySpace d, Represents v φ →
              ∀ s ∈ continuationDomain, ∀ᶠ z in 𝓝[≠] s, WeakEquation z (Fχ z) v 0

end
end LocalUniformity.Eisenstein.ZContinuationSpec
