import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRecords
import Mathlib.Order.Filter.AtTopBot.Basic

namespace LocalUniformity.SpFailuresSpec

open SpRecordsSpec
open scoped BigOperators

universe u v w z j i

noncomputable section

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
  (G : ComparisonGraph X d V E C)

abbrev Label (T : ℝ) := ↥(bandPrimes T)

def compare (D : ℝ) (v w : V) (p q : ℕ) : Prop :=
  SpRelationSpec.Related G.windows G.basis G.lattice G.T D (v, p) (w, q)

/-- The intermediate vertices and label in a failure of the first kind. -/
def firstFailures (D K : ℝ) (ell : Label G.T) (e : E) :
    Finset (V × V × Label G.T) := by
  classical
  exact Finset.univ.filter fun (v', w', r) =>
    compare G D (G.incidence.src e) v' ell r ∧
    compare G D v' w' (G.incidence.p e) (G.incidence.q e) ∧
    ¬ compare G (K * D) (G.incidence.dst e) w' ell r

/-- The two source and two target vertices and two intermediate labels. -/
def secondFailures (D K : ℝ) (ell : Label G.T) (e : E) :
    Finset (V × V × V × V × Label G.T × Label G.T) := by
  classical
  exact Finset.univ.filter fun (v₁, v₂, w₁, w₂, r₁, r₂) =>
    compare G D (G.incidence.src e) v₁ ell r₁ ∧
    compare G D v₁ v₂ r₁ r₂ ∧
    compare G D v₁ w₁ (G.incidence.p e) (G.incidence.q e) ∧
    compare G D v₂ w₂ (G.incidence.p e) (G.incidence.q e) ∧
    ¬ compare G (K * D) w₁ w₂ r₁ r₂

/-- Count each indexed record once when either cutoff is exceeded at any listed diameter. -/
def discarded {J : Type j} (A : Finset J) (D : J → ℝ) (K : ℝ) (ell : Label G.T) :
    Finset E := by
  classical
  exact Finset.univ.filter fun e => ∃ j ∈ A,
    (primeCount G.T : ℝ) ^ (1 / 2 : ℝ) < ((firstFailures G (D j) K ell e).card : ℝ) ∨
    (primeCount G.T : ℝ) ^ (3 / 2 : ℝ) < ((secondFailures G (D j) K ell e).card : ℝ)

/-- Finite-scale bounds uniform in the maximum diameter and in the indexed list
of covering diameters. The enlargement is independent of the diameter. -/
def failureCountsStatement : Prop :=
  ∀ k d : ℕ, ∃ a c : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold N k}
      {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
      (G : ComparisonGraph X d V E C) (H Dmax : ℝ),
      GridDSpec.ControlledModel X G.lattice G.basis H →
      G.diameter ≤ Dmax → 1 ≤ G.T →
      (H * Dmax) ^ c * G.T ^ 3 ≤ G.windows.length →
      ∀ (ell : Label G.T) {J : Type j} (A : Finset J) (D : J → ℝ),
      (∀ j ∈ A, G.diameter ≤ D j ∧ D j ≤ Dmax) →
      let n : ℝ := Fintype.card V
      let m : ℝ := primeCount G.T
      let K := H ^ a
      let loss := (G.J₀ : ℝ) * (H * Dmax) ^ c
      (∀ j ∈ A,
        (∑ e : E, ((firstFailures G (D j) K ell e).card : ℝ)) ≤ loss * n * m ^ 2 ∧
        (∑ e : E, ((secondFailures G (D j) K ell e).card : ℝ)) ≤ loss * n * m ^ 3) ∧
      ((discarded G A D K ell).card : ℝ) ≤ 2 * A.card * loss * n * m ^ (3 / 2 : ℝ)


open Filter

/-- The Section 8 bound with one spectral envelope for the two sums and the
union of cutoff deletions. The terminal scales use only the consequences
S ≤ T and T^10 ≤ h of the budget. -/
def spectralFailureCountsStatement : Prop :=
  ∀ k d : ℕ, ∃ a : ℕ,
    ∀ {ι : Type i} (f : Filter ι) (x Y : ι → ℝ)
      {N : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold N k}
      {V : ι → Type w} {E : ι → Type z}
      [∀ t, Fintype (V t)] [∀ t, Fintype (E t)] {C : PositionBounds}
      (G : ∀ t, ComparisonGraph X d (V t) (E t) C)
      (H Dmax : ι → ℝ) {J : Type j} (A : ι → Finset J) (D : ι → J → ℝ) (B : ℝ),
      Tendsto x f atTop →
      SpScaleSpec.IsLogarithmicScale f x Y →
      SpScaleSpec.HasFixedLogPowerSize f x (fun t => (G t).windows.length) →
      0 < B →
      (∀ᶠ t in f,
        (G t).Y = Y t ∧
        GridDSpec.ControlledModel X (G t).lattice (G t).basis (H t) ∧
        (G t).diameter ≤ Dmax t ∧
        SpScaleSpec.S (Y t) (G t).windows.length ≤ (G t).T ∧
        (G t).T ^ (10 : ℕ) ≤ (G t).windows.length ∧
        H t ≤ SpScaleSpec.spectralEnvelope B (x t) ∧
        Dmax t ≤ SpScaleSpec.spectralEnvelope B (x t) ∧
        ((G t).J₀ : ℝ) ≤ SpScaleSpec.spectralEnvelope B (x t) ∧
        ((A t).card : ℝ) ≤ SpScaleSpec.spectralEnvelope B (x t) ∧
        ∀ j ∈ A t, (G t).diameter ≤ D t j ∧ D t j ≤ Dmax t) →
      ∃ B' : ℝ, 0 < B' ∧ ∀ᶠ t in f,
        ∀ ell : Label (G t).T,
          let n : ℝ := Fintype.card (V t)
          let m : ℝ := primeCount (G t).T
          let K := H t ^ a
          let loss := SpScaleSpec.spectralEnvelope B' (x t)
          (∀ j ∈ A t,
            (∑ e : E t, ((firstFailures (G t) (D t j) K ell e).card : ℝ)) ≤ loss * n * m ^ 2 ∧
            (∑ e : E t, ((secondFailures (G t) (D t j) K ell e).card : ℝ)) ≤ loss * n * m ^ 3) ∧
          ((discarded (G t) (A t) (D t) K ell).card : ℝ) ≤ loss * n * m ^ (3 / 2 : ℝ)

end
end LocalUniformity.SpFailuresSpec
