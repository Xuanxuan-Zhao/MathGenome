import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ram
import Mathlib.Analysis.Asymptotics.Defs

noncomputable section

open Filter Set
open scoped Topology Asymptotics

namespace YeChenII.ClExampleSpec

open DiskSpec (S sphereFinite sphereInfty)
open RatdefsSpec (Rat ratIterate)
open DegreeDefsSpec (localDegree criticalSet)

/-- The affine formula, used away from the listed poles. -/
def criticalExampleG {d : ℕ} (a : Fin (d - 1) → ℝ) (ε : ℝ) (z : ℂ) : ℂ :=
  z + ∑ j, (ε : ℂ)^2 / (z - (a j : ℂ))

/-- The spherical extension of the displayed partial fraction formula plus the real
translation. A nonzero residue sends each listed pole to infinity. -/
def criticalExampleMap {d : ℕ} (a : Fin (d - 1) → ℝ) (ε C : ℝ) : S → S :=
  fun p => OnePoint.elim p sphereInfty (fun z =>
    if ∃ j, z = (a j : ℂ) then sphereInfty
    else sphereFinite (criticalExampleG a ε z + (C : ℂ)))

abbrev criticalExampleG_type :=
  {d : ℕ} → (Fin (d - 1) → ℝ) → ℝ → ℂ → ℂ

abbrev criticalExampleMap_type :=
  {d : ℕ} → (Fin (d - 1) → ℝ) → ℝ → ℝ → S → S

abbrev Label (d : ℕ) := Fin (d - 1) × Bool

def sign (b : Bool) : ℂ := if b then 1 else -1

def criticalExample_degree_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (a : Fin (d - 1) → ℝ), Function.Injective a →
    ∀ ε : ℝ, ε ≠ 0 → ∀ C : ℝ, ∃ f : Rat d, f.val = criticalExampleMap a ε C

def criticalExample_criticalPoints_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (a : Fin (d - 1) → ℝ), Function.Injective a →
    ∃ c : Label d → ℝ → ℂ,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Function.Injective (fun i => c i ε) ∧
        Function.Injective (fun i => criticalExampleG a ε (c i ε)) ∧
        (∀ i j, c i ε ≠ (a j : ℂ)) ∧
        ∀ C : ℝ,
          criticalSet univ (criticalExampleMap a ε C) =
            range (fun i => sphereFinite (c i ε)) ∧
          ∀ i, localDegree (criticalExampleMap a ε C) (sphereFinite (c i ε)) = 2) ∧
      (∀ i, (fun ε : ℝ => c i ε - ((a i.1 : ℂ) + sign i.2 * (ε : ℂ))) =O[𝓝[>] (0 : ℝ)]
        (fun ε : ℝ => ε^3)) ∧
      (∀ i, (fun ε : ℝ => criticalExampleG a ε (c i ε) -
        ((a i.1 : ℂ) + 2 * sign i.2 * (ε : ℂ))) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ => ε^2))

/-- Fixed positive iterates, in the finite coordinate, with epsilon fixed. -/
def criticalExample_iterate_type : Prop :=
  ∀ {d : ℕ} (a : Fin (d - 1) → ℝ) (ε : ℝ) (c : ℂ),
    (∀ j, c ≠ (a j : ℂ)) → ∀ n : ℕ, 0 < n →
    ∃ w : ℝ → ℂ,
      (∀ᶠ C in atTop,
        (criticalExampleMap a ε C)^[n] (sphereFinite c) = sphereFinite (w C)) ∧
      (fun C : ℝ => w C - ((n : ℂ) * (C : ℂ) + criticalExampleG a ε c))
        =O[atTop] (fun C : ℝ => C⁻¹)

/-- With the poles prescribed, any sufficiently small positive epsilon works.
For each finite time bound, all sufficiently large translations separate the
critical orbit indices. -/
def criticalExample_familySeparating_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (a : Fin (d - 1) → ℝ), Function.Injective a →
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ N : ℕ, ∀ᶠ C : ℝ in atTop,
      ∃ f : Rat d, f.val = criticalExampleMap a ε C ∧
        (∀ c ∈ criticalSet univ f.val, localDegree f.val c = 2) ∧
        Function.Injective (fun p : (criticalSet univ f.val) × Fin (N + 1) =>
          ratIterate f p.2.val p.1.val)

def criticalExample_separating_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ N : ℕ, ∃ f : Rat d,
    (∀ c ∈ criticalSet univ f.val, localDegree f.val c = 2) ∧
    Function.Injective (fun p : (criticalSet univ f.val) × Fin (N + 1) =>
      ratIterate f p.2.val p.1.val)

end YeChenII.ClExampleSpec
