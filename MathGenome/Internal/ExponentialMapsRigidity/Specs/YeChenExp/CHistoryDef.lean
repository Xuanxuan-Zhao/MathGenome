import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Order.Lattice.Nat

namespace Specs.YeChenExp.CHistoryDef

open Function

abbrev CoherentInverseBranches_type := (ℂ → ℂ) → Set ℂ → ℕ → (ℕ → ℂ → ℂ) → Prop

/-- Branches on a common domain, indexed by lag. Only lags through `L` and values
on the common domain enter the conditions. -/
def CoherentInverseBranches : CoherentInverseBranches_type := fun F B L h =>
  (∀ j ≤ L, Base.UnivalentOn B (h j)) ∧
  (∀ j ≤ L, ∀ k ≤ j, Set.EqOn (F^[j - k] ∘ h j) (h k) B)

abbrev IsAffineInverseHistory_type :=
  (ℂ → ℂ) → (ℂ ≃ᵃ[ℂ] ℂ) → ℝ → ℕ → (ℕ → ℂ → ℂ) → Prop

/-- The terminal disk is centered at zero, and the lag-zero branch is the
invertible affine coordinate on that disk. -/
def IsAffineInverseHistory : IsAffineInverseHistory_type := fun F τ r L h =>
  Differentiable ℂ F ∧ (∃ z w, F z ≠ F w) ∧ 0 < r ∧
  CoherentInverseBranches F (Base.disk 0 r) L h ∧
  Set.EqOn (h 0) τ (Base.disk 0 r)

abbrev historyMark_type := (ℕ → ℂ → ℂ) → ℕ → ℂ

/-- The mark at lag `j` in the original coordinate. -/
def historyMark : historyMark_type := fun h j => h j 0

abbrev normalizedBranch_type := (ℂ ≃ᵃ[ℂ] ℂ) → (ℕ → ℂ → ℂ) → ℕ → ℂ → ℂ

/-- The branch `H_j = τ⁻¹ ∘ h_j` in the terminal coordinate. -/
noncomputable def normalizedBranch : normalizedBranch_type := fun τ h j => τ.symm ∘ h j

abbrev conjugatedMap_type := (ℂ ≃ᵃ[ℂ] ℂ) → (ℂ → ℂ) → ℂ → ℂ

/-- The forward map in the same coordinate as the normalized branches. -/
noncomputable def conjugatedMap : conjugatedMap_type := fun τ F => τ.symm ∘ F ∘ τ

abbrev IsNormalizedInverseHistory_type :=
  (ℂ → ℂ) → ℂ → ℝ → ℕ → (ℕ → ℂ → ℂ) → Prop

/-- A history in a single coordinate, on a disk with arbitrary center `x₀`. -/
def IsNormalizedInverseHistory : IsNormalizedInverseHistory_type := fun P x₀ r L I =>
  Differentiable ℂ P ∧ (∃ z w, P z ≠ P w) ∧ 0 < r ∧
  CoherentInverseBranches P (Base.disk x₀ r) L I ∧
  Set.EqOn (I 0) id (Base.disk x₀ r)

abbrev shortIntervalCluster_type :=
  ℝ → ℕ → Finset ℕ → (ℕ → ℂ) → (ℕ → ℝ) → ℝ → ℂ → ℝ → Finset ℕ

open scoped Classical in
/-- The lags matching one common window, center and scale. For the history
application the finite set `S` is contained in `(A,L]`. -/
noncomputable def shortIntervalCluster : shortIntervalCluster_type :=
  fun η A S y ρ u z s =>
    S.filter (fun j => u ≤ (j : ℝ) - A ∧ (j : ℝ) - A ≤ (1 + η) * u ∧
      ‖y j - z‖ ≤ 10 * s ∧ s ≤ ρ j ∧ ρ j ≤ 2 * s)

abbrev shortIntervalMultiplicity_type :=
  ℝ → ℕ → Finset ℕ → (ℕ → ℂ) → (ℕ → ℝ) → ℕ

/-- The maximum number of lags in an admissible cluster. The input consists of
marks and scales indexed by lag, independently of any branches. Equal marks
at distinct lags contribute separately to the cardinality. -/
noncomputable def shortIntervalMultiplicity : shortIntervalMultiplicity_type :=
  fun η A S y ρ => sSup {n : ℕ | ∃ (u : ℝ) (z : ℂ) (s : ℝ),
    1 ≤ u ∧ 0 < s ∧ (shortIntervalCluster η A S y ρ u z s).card = n}

def affineInverseHistory_normalize_type : Prop :=
  ∀ (F : ℂ → ℂ) (τ : ℂ ≃ᵃ[ℂ] ℂ) (r : ℝ) (L : ℕ) (h : ℕ → ℂ → ℂ),
    IsAffineInverseHistory F τ r L h →
      IsNormalizedInverseHistory (conjugatedMap τ F) 0 r L (normalizedBranch τ h)

def shortIntervalMultiplicity_isGreatest_type : Prop :=
  ∀ (η : ℝ) (A : ℕ) (S : Finset ℕ) (y : ℕ → ℂ) (ρ : ℕ → ℝ),
    IsGreatest {n : ℕ | ∃ (u : ℝ) (z : ℂ) (s : ℝ),
      1 ≤ u ∧ 0 < s ∧ (shortIntervalCluster η A S y ρ u z s).card = n}
      (shortIntervalMultiplicity η A S y ρ)

def shortIntervalMultiplicity_empty_type : Prop :=
  ∀ (η : ℝ) (A : ℕ) (y : ℕ → ℂ) (ρ : ℕ → ℝ),
    shortIntervalMultiplicity η A ∅ y ρ = 0

end Specs.YeChenExp.CHistoryDef
