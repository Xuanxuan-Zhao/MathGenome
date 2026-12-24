import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRescale
import Mathlib.Topology.Sets.VietorisTopology

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology

namespace Specs.YeChenExp.MSingularSet

abbrev PositiveRational := {δ : ℚ // 0 < δ}

abbrev singularOrbitCompacts_type :=
  ℂ → (ℕ → ℝ) → (ℕ → ℕ) → ℕ → NonemptyCompacts Base.Sphere

/-- At each index, adjoin infinity to the positive-time rescaled orbit through the given lag.
The zero lag gives the singleton at infinity. -/
def singularOrbitCompacts : singularOrbitCompacts_type := fun c r t n =>
  ⟨⟨insert D12Complex.sphereInfty
      ((fun j => D12Complex.sphereFinite (Scales.rescaledOrbit c r (fun _ => j) n)) ''
        (↑(Finset.Icc 1 (t n)) : Set ℕ)),
    ((Finset.finite_toSet _).image _).insert _ |>.isCompact⟩,
    Set.insert_nonempty _ _⟩

abbrev singularOrbitLimit_type :=
  ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → (ℕ → ℕ) → NonemptyCompacts Base.Sphere

/-- The ultralimit in the nonempty compact hyperspace of the sphere.
For the chordal metric this topology is the Hausdorff metric topology. -/
def singularOrbitLimit : singularOrbitLimit_type := fun c U r t =>
  (U.1.map (singularOrbitCompacts c r t)).lim

abbrev singularSet_type := ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → (ℕ → ℕ) → Set ℂ

/-- The finite part of the spherical limit. In §10 the lag is eventually at
most the cutoff for a fixed positive threshold. -/
def singularSet : singularSet_type := fun c U r t =>
  D12Complex.sphereFinite ⁻¹' (singularOrbitLimit c U r t : Set Base.Sphere)

abbrev singularComplementComponent_type := singularSet_type

/-- The component at zero of the complement of the finite limit set. -/
def singularComplementComponent : singularComplementComponent_type := fun c U r t =>
  connectedComponentIn (singularSet c U r t)ᶜ 0

abbrev cutoffSingularSet_type := ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → ℝ → Set ℂ

/-- The finite limit set at the cutoff for the given threshold. -/
def cutoffSingularSet : cutoffSingularSet_type := fun c U r δ =>
  singularSet c U r (MRescale.cutoffTime c r δ)

abbrev singularCandidateSet_type := ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → Set ℂ

/-- The set of candidate singular values, including zero, before taking closure. -/
def singularCandidateSet : singularCandidateSet_type := fun c U r =>
  insert 0 (⋃ δ : PositiveRational, cutoffSingularSet c U r (δ.1 : ℝ))

abbrev closedSingularSet_type := singularCandidateSet_type

/-- The closure in the plane of the candidate set. -/
def closedSingularSet : closedSingularSet_type := fun c U r =>
  closure (singularCandidateSet c U r)

def tendsto_singularOrbitCompacts_type : Prop :=
  ∀ c U r t, Tendsto (singularOrbitCompacts c r t) (Limits.freeFilter U)
    (𝓝 (singularOrbitLimit c U r t))

def singularOrbitLimit_eq_type : Prop :=
  ∀ c U r t, (singularOrbitLimit c U r t : Set Base.Sphere) =
    insert D12Complex.sphereInfty (D12Complex.sphereFinite '' singularSet c U r t)

/-- The effective-time description of the same candidate set from §6.2–6.3. -/
def singularCandidateSet_eq_effectiveLimits_type : Prop :=
  ∀ c U r, Exp.Recurs c → Scales.IsScale U r →
    singularCandidateSet c U r =
      insert 0 {z | ∃ t ∈ Scales.effectiveTimes c U r,
        (∀ᶠ n in Limits.freeFilter U, 1 ≤ t n) ∧
        Tendsto (Scales.rescaledOrbit c r t) (Limits.freeFilter U) (𝓝 z)}

end Specs.YeChenExp.MSingularSet
