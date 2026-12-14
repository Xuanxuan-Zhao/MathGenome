import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize

namespace LocalUniformity.RatNSpec

open InvSizeSpec

noncomputable section

/-- A common-denominator approximation in fixed coordinates. When rational parts
are disabled this is the coordinatewise error bound alone. -/
def Small {ι : Type} (rational : Bool) (A : ℝ) (C N j : ℕ) (z : ι → ℝ) : Prop :=
  0 < N ∧ 0 < j ∧
    ∃ (q : ℕ) (a : ι → ℤ) (e : ι → ℝ), 0 < q ∧ (q : ℝ) ≤ Q A C ∧
      (rational = false → a = 0) ∧
      ∀ i, z i = (a i : ℝ) / (q : ℝ) + e i ∧ |e i| ≤ Q A C / (N : ℝ) ^ j

def smallRjStatement : Prop :=
  ∀ {d : ℕ} (A : ℝ) (C N j : ℕ) (z : Fin d → ℝ),
    Small true A C N j z ↔ Rj A C N j z

def smallErrorStatement : Prop :=
  ∀ {ι : Type} (A : ℝ) (C N j : ℕ) (z : ι → ℝ), 2 ≤ A →
    (Small false A C N j z ↔
      0 < N ∧ 0 < j ∧ ∀ i, |z i| ≤ Q A C / (N : ℝ) ^ j)

def countStatement : Prop :=
  ∀ C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (ι : Type) [Fintype ι], 2 ≤ A →
    ControlledCount A C (Fintype.card ι) →
    ∃ n : ℕ, (n : ℝ) ≤ Q A D ∧
      Nonempty ({f : ι → ℚ // ∀ i, (rationalHeight (f i) : ℝ) ≤ Q A C} ↪ Fin n)

def commonDenominatorStatement : Prop :=
  ∀ C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (N j d : ℕ), 2 ≤ A →
    ControlledCount A C d → 0 < N → 0 < j →
    ∀ z : Fin d → ℝ,
      (∀ i, ∃ (q : ℕ) (a : ℤ) (e : ℝ), 0 < q ∧ (q : ℝ) ≤ Q A C ∧
        z i = (a : ℝ) / (q : ℝ) + e ∧ |e| ≤ Q A C / (N : ℝ) ^ j) →
      Rj A D N j z

/-- The real map induced by a rational matrix. -/
def realMap {ι κ : Type} [Fintype κ] (T : Matrix ι κ ℚ) :
    (κ → ℝ) →ₗ[ℝ] (ι → ℝ) := (T.map ((↑) : ℚ → ℝ)).mulVecLin

def matrixStatement : Prop :=
  ∀ C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (N j : ℕ) (ι κ : Type)
    [Fintype ι] [Fintype κ], 2 ≤ A →
    ControlledCount A C (Fintype.card ι) → ControlledCount A C (Fintype.card κ) →
    ∀ (T : Matrix ι κ ℚ) (z : κ → ℝ) (rational : Bool),
      (∀ i t, (rationalHeight (T i t) : ℝ) ≤ Q A C) →
      Small rational A C N j z → Small rational A D N j (realMap T z)

/-- Existence of controlled quotient coordinates, and their equivalence with an
ambient decomposition. The bound can increase in either direction. -/
def quotientStatement : Prop :=
  ∀ C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (d : ℕ) (W : Submodule ℝ (Fin d → ℝ)), 2 ≤ A →
    ControlledSubspace A C W →
    (∃ (m : ℕ) (T : Matrix (Fin m) (Fin d) ℚ), IsQuotientCoordinateMap A D W T) ∧
    ∀ (N j m : ℕ) (T : Matrix (Fin m) (Fin d) ℚ) (z : Fin d → ℝ) (rational : Bool),
      IsQuotientCoordinateMap A C W T →
      (Small rational A C N j (realMap T z) →
        ∃ w ∈ W, Small rational A D N j (z - w)) ∧
      ((∃ w ∈ W, Small rational A C N j (z - w)) →
        Small rational A D N j (realMap T z))

def changeCoordinatesStatement : Prop :=
  ∀ C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (N j d m n : ℕ), 2 ≤ A →
    ∀ (W : Submodule ℝ (Fin d → ℝ)) (T : Matrix (Fin m) (Fin d) ℚ)
      (U : Matrix (Fin n) (Fin d) ℚ) (z : Fin d → ℝ) (rational : Bool),
      IsQuotientCoordinateMap A C W T → IsQuotientCoordinateMap A C W U →
      Small rational A C N j (realMap T z) →
      Small rational A D N j (realMap U z)

/-- The shared quotient predicate agrees, up to uniform enlargement, with the
ambient decomposition by a small vector. -/
def quotientMembershipStatement : Prop :=
  ∀ C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (N j d : ℕ), 2 ≤ A →
    ∀ (W : Submodule ℝ (Fin d → ℝ)) (z : Fin d → ℝ),
      (RjInQuotient A C N j W z → ∃ w ∈ W, Rj A D N j (z - w)) ∧
      (ControlledSubspace A C W → (∃ w ∈ W, Rj A C N j (z - w)) →
        RjInQuotient A D N j W z)

/-- The family may be empty. The scale assumptions apply also in that case. -/
def intersectionStatement : Prop :=
  ∀ C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (N j d l : ℕ), 2 ≤ A → 0 < N → 0 < j →
    ControlledCount A C d → ControlledCount A C l →
    ∀ (W : Fin l → Submodule ℝ (Fin d → ℝ)) (z : Fin d → ℝ) (rational : Bool),
      (∀ i, ControlledSubspace A C (W i)) →
      (∀ i, ∃ w ∈ W i, Small rational A C N j (z - w)) →
      ControlledSubspace A D (⨅ i, W i) ∧
        ∃ w ∈ (⨅ i, W i), Small rational A D N j (z - w)

/-- Restrict the lift to a prescribed controlled subspace containing the input.
The two correction vectors separately belong to that subspace. -/
def liftWithinStatement : Prop :=
  ∀ C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (N j d m : ℕ), 2 ≤ A →
    ∀ (U W : Submodule ℝ (Fin d → ℝ)) (T : Matrix (Fin m) (Fin d) ℚ)
      (z : Fin d → ℝ) (rational : Bool),
      ControlledSubspace A C U → z ∈ U → IsQuotientCoordinateMap A C W T →
      Small rational A C N j (realMap T z) →
      ∃ (w : Fin d → ℝ) (q : ℕ) (a : Fin d → ℤ) (e : Fin d → ℝ),
        w ∈ U ⊓ W ∧ (fun i => (a i : ℝ) / (q : ℝ)) ∈ U ∧ e ∈ U ∧
        0 < q ∧ (q : ℝ) ≤ Q A D ∧ (rational = false → a = 0) ∧
        ∀ i, z i = w i + (a i : ℝ) / (q : ℝ) + e i ∧ |e i| ≤ Q A D / (N : ℝ) ^ j

end

end LocalUniformity.RatNSpec
