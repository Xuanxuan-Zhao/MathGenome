import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ParamCircle
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RootCount
import Mathlib.Algebra.Polynomial.Roots

open scoped Classical
open Polynomial Complex Real Metric Filter Topology
namespace FourVolumes.AN05.Expected

def enclosedRoots : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} {Ω : Set ℂ} (b : Cn n) (F : Cn n → ℂ → ℂ)
    (c : ℂ) (r : ℝ), b ∈ U → IsOpen U → IsOpen Ω → 0 < r → closedBall c r ⊆ Ω →
    DifferentiableOn ℂ (Function.uncurry F) (U ×ˢ Ω) →
    (∀ w ∈ sphere c r, F b w ≠ 0) →
    ∃ V : Set (Cn n), IsOpen V ∧ b ∈ V ∧ V ⊆ U ∧
    ∃ P : Cn n → ℂ[X], (∀ j, HolomorphicOn (fun x => (P x).coeff j) V) ∧
    ∀ x ∈ V, (P x).Monic ∧ (P x).natDegree = (P b).natDegree ∧
      (∀ w ∈ sphere c r, F x w ≠ 0) ∧
      (∀ w ∈ ball c r, analyticOrderAt (F x) w ≠ ⊤) ∧
      (∀ w, (P x).rootMultiplicity w =
        if w ∈ ball c r then analyticOrderNatAt (F x) w else 0) ∧
      ∀ k : ℕ, ((P x).roots.map (fun w => w ^ k)).sum =
        (2 * π * I : ℂ)⁻¹ * (∮ w in C(c, r), w ^ k * (deriv (F x) w / F x w))

def clusterFactors : Prop :=
  ∀ {n : ℕ} {U : Set (Cn n)} (b : Cn n) (Q : Cn n → ℂ[X]), b ∈ U → IsOpen U →
    (∀ x ∈ U, (Q x).Monic ∧ (Q x).natDegree = (Q b).natDegree) →
    (∀ j, HolomorphicOn (fun x => (Q x).coeff j) U) →
    ∃ V : Set (Cn n), IsOpen V ∧ b ∈ V ∧ V ⊆ U ∧
    ∃ r : ℝ, 0 < r ∧
    let S := (Q b).roots.toFinset
    (S : Set ℂ).PairwiseDisjoint (fun a => ball a r) ∧
    ∃ P : ℂ → Cn n → ℂ[X],
      (∀ a ∈ S, (∀ j, HolomorphicOn (fun x => (P a x).coeff j) V) ∧
        P a b = (X - Polynomial.C a) ^ (Q b).rootMultiplicity a ∧
        ∀ x ∈ V, (P a x).Monic ∧ (P a x).natDegree = (Q b).rootMultiplicity a ∧
          ∀ z ∈ (P a x).roots, z ∈ ball a r) ∧
      ∀ x ∈ V, Q x = ∏ a ∈ S, P a x

end FourVolumes.AN05.Expected
