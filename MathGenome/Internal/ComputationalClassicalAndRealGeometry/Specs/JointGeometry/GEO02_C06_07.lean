import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Basic

open Polynomial

namespace JointGeometry.RootSectionSpecs

universe u v

/-- Indices of the families which are nonzero in at least one fiber. Under the
fixed-degree hypothesis these families are nonzero in every fiber. -/
noncomputable def activeIndices {A : Type u} {ι : Type v} [Fintype ι]
    (p : ι → A → Polynomial ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => ∃ x, p i x ≠ 0

/-- Fiberwise product of the nonzero families, with empty product equal to one. -/
noncomputable def activeProduct {A : Type u} {ι : Type v} [Fintype ι]
    (p : ι → A → Polynomial ℝ) (x : A) : Polynomial ℝ :=
  (activeIndices p).prod fun i => p i x

/-- GEO02-C06-07, including the empty base. The increasing sections enumerate
exactly the distinct real roots of the active product, with constant incidence
for each active family. -/
def OrderedRealRootSectionsPreconnected : Prop :=
  ∀ {k : ℕ} (C : Set (Fin k → ℝ)), IsPreconnected C →
    ∀ {ι : Type v} [Fintype ι] (p : ι → C → Polynomial ℝ),
      (∀ i n, Continuous fun x => (p i x).coeff n) →
      (∀ i, (∀ x, p i x = 0) ∨ ∃ d : ℕ, ∀ x, p i x ≠ 0 ∧ (p i x).natDegree = d) →
      (∀ x y, ((activeProduct p x).rootSet ℂ).ncard = ((activeProduct p y).rootSet ℂ).ncard) →
      ∃ m : ℕ, ∃ r : Fin m → C → ℝ,
        (∀ j, Continuous (r j)) ∧
        (∀ x, StrictMono fun j => r j x) ∧
        (∀ x, Set.range (fun j => r j x) = (activeProduct p x).rootSet ℝ) ∧
        ∀ i ∈ activeIndices p, ∀ j x y,
          (p i x).eval (r j x) = 0 ↔ (p i y).eval (r j y) = 0

/-- The nonempty-base form of GEO02-C06-07. -/
def OrderedRealRootSections : Prop :=
  ∀ {k : ℕ} (C : Set (Fin k → ℝ)), IsConnected C →
    ∀ {ι : Type v} [Fintype ι] (p : ι → C → Polynomial ℝ),
      (∀ i n, Continuous fun x => (p i x).coeff n) →
      (∀ i, (∀ x, p i x = 0) ∨ ∃ d : ℕ, ∀ x, p i x ≠ 0 ∧ (p i x).natDegree = d) →
      (∀ x y, ((activeProduct p x).rootSet ℂ).ncard = ((activeProduct p y).rootSet ℂ).ncard) →
      ∃ m : ℕ, ∃ r : Fin m → C → ℝ,
        (∀ j, Continuous (r j)) ∧
        (∀ x, StrictMono fun j => r j x) ∧
        (∀ x, Set.range (fun j => r j x) = (activeProduct p x).rootSet ℝ) ∧
        ∀ i ∈ activeIndices p, ∀ j x y,
          (p i x).eval (r j x) = 0 ↔ (p i y).eval (r j y) = 0

end JointGeometry.RootSectionSpecs
