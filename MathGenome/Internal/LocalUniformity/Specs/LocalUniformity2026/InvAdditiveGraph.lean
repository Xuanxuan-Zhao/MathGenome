import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.ZMod.Basic

open scoped Pointwise

namespace LocalUniformity.InvAdditiveGraphSpec

noncomputable section

/-- The graph with the positive integer base embedded in the integers. -/
def graph {V : Type} (H : Finset ℕ) (g : ℕ → V) : Finset (ℤ × V) := by
  classical
  exact H.image fun (h : ℕ) => ((h : ℤ), g h)

/-- Sumsets with the indicated number of positive and negative terms. -/
def signedSum {G : Type} [AddCommGroup G] (B : Finset G) (k l : ℕ) : Finset G := by
  classical
  exact k • B - l • B

/-- Equal first coordinates determine equal points. -/
def IsGraph {V : Type} (B : Finset (ℤ × V)) : Prop :=
  Set.InjOn Prod.fst (B : Set (ℤ × V))

def vertical {V : Type} (B : Finset (ℤ × V)) : Finset (ℤ × V) := by
  classical
  exact B.filter fun x => x.1 = 0

/-- The coordinates after rounding, with the original positive rounding units restored. -/
def roundedValue {d : ℕ} (ε : Fin d → ℝ) (g : ℕ → Fin d → ℤ) (h : ℕ) :
    Fin d → ℝ :=
  fun i => ε i * (g h i : ℝ)

def cyclicBase (N : ℕ) (H : Finset ℕ) : Finset (ZMod (100 * N)) :=
  H.image fun (h : ℕ) => (h : ZMod (100 * N))

def verticalCountStatement : Prop :=
  ∀ {d : ℕ} (B : Finset (ℤ × (Fin d → ℝ))), IsGraph B →
    (vertical (signedSum B 8 8)).card * B.card ≤ (signedSum B 9 8).card

/-- A power enlargement of the common bound is allowed by the size convention. The map
is specified on the two-fold sum-difference set; using an ambient function allows evaluation
there without carrying membership proofs in its arguments. -/
def extractionStatement : Prop :=
  ∀ (C : ℕ) (A : ℝ), 2 ≤ A →
  ∀ (N d : ℕ), 0 < N →
  ∀ (H : Finset ℕ) (ε : Fin d → ℝ) (g : ℕ → Fin d → ℤ),
    H ⊆ initialSegment N →
    (∀ i, 0 < ε i) →
    (N : ℝ) / InvSizeSpec.Q A C ≤ (H.card : ℝ) →
    ((signedSum (graph H (roundedValue ε g)) 9 8).card : ℝ) ≤ InvSizeSpec.Q A C * N →
    ∃ H' : Finset ℕ, H' ⊆ H ∧
      (N : ℝ) / InvSizeSpec.Q A (C + 5) ≤ (H'.card : ℝ) ∧
      IsGraph (signedSum (graph H' (roundedValue ε g)) 4 4) ∧
      let A₀ := cyclicBase N H'
      ∃ f : ZMod (100 * N) → Fin d → ℝ,
        (∀ x ∈ signedSum (graph H' (roundedValue ε g)) 2 2,
          f (x.1 : ZMod (100 * N)) = x.2) ∧
        (∀ x y, x ∈ signedSum A₀ 2 2 → y ∈ signedSum A₀ 2 2 →
          x + y ∈ signedSum A₀ 2 2 → f (x + y) = f x + f y) ∧
        ∀ a ∈ H', ∀ b ∈ H',
          f ((a : ZMod (100 * N)) - (b : ZMod (100 * N))) =
            roundedValue ε g a - roundedValue ε g b

end

end LocalUniformity.InvAdditiveGraphSpec
