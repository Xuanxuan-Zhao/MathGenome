import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # The Euclidean Clifford model and the Hermitian Clifford module -/

noncomputable section

open scoped InnerProductSpace

namespace Geo0702.CliffordSpec

universe u

abbrev V (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The Riemannian convention is that a vector squares to minus its squared norm. -/
def quadraticForm (n : ℕ) : QuadraticForm ℝ (V n) :=
  -LinearMap.BilinMap.toQuadraticMap (innerₗ (V n))

abbrev Cl (n : ℕ) : Type := CliffordAlgebra (quadraticForm n)

/-- The canonical inclusion of vectors into the real Clifford algebra. -/
def ι (n : ℕ) : V n →ₗ[ℝ] Cl n := CliffordAlgebra.ι (quadraticForm n)

abbrev cliffordTopology (n : ℕ) : TopologicalSpace (Cl n) := moduleTopology ℝ (Cl n)

/-- Generators of Spin are products of two vectors from the Euclidean unit sphere.
Membership is stated via the value of the unit in the Clifford algebra. -/
def spinGenerators (n : ℕ) : Set (Cl n)ˣ :=
  {s | ∃ u v : V n, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (s : Cl n) = ι n u * ι n v}

def spinSubgroup (n : ℕ) : Subgroup (Cl n)ˣ := Subgroup.closure (spinGenerators n)

abbrev SpinGroup (n : ℕ) : Type := ↥(spinSubgroup n)

/-- The value of a spin element in the real Clifford algebra. -/
def spinVal {n : ℕ} (s : SpinGroup n) : Cl n := (s.1 : Cl n)

/-- The topology pulled back directly from the values in the Clifford algebra. -/
abbrev spinTopology (n : ℕ) : TopologicalSpace (SpinGroup n) :=
  @TopologicalSpace.induced (SpinGroup n) (Cl n) spinVal (cliffordTopology n)

instance instCliffordTopology (n : ℕ) : TopologicalSpace (Cl n) := cliffordTopology n

instance instSpinTopology (n : ℕ) : TopologicalSpace (SpinGroup n) := spinTopology n

section Hermitian

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Hermitian pairing with the first argument complex linear. -/
def hermitianPairing (x y : S) : ℂ := ⟪y, x⟫_ℂ

/-- Real-linear Clifford multiplication on a finite-dimensional Hermitian space. -/
structure CliffordModule (n : ℕ) (S : Type*) [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] where
  c : V n →ₗ[ℝ] Module.End ℂ S
  clifford : ∀ v w, c v * c w + c w * c v =
    (-2 * ⟪v, w⟫_ℝ) • (1 : Module.End ℂ S)
  skewAdjoint : ∀ v, LinearMap.adjoint (c v) = -c v

def adjoint_pairing : Prop :=
  ∀ {S : Type u} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (A : Module.End ℂ S) (x y : S),
    hermitianPairing (A x) y = hermitianPairing x (LinearMap.adjoint A y)

end Hermitian

def quadraticForm_apply : Prop :=
  ∀ (n : ℕ) (v : V n), quadraticForm n v = -⟪v, v⟫_ℝ

def quadraticForm_polar : Prop :=
  ∀ (n : ℕ) (v w : V n), QuadraticMap.polar (quadraticForm n) v w = -2 * ⟪v, w⟫_ℝ

def clifford_finite : Prop :=
  ∀ n : ℕ, FiniteDimensional ℝ (Cl n)

def ι_square : Prop :=
  ∀ (n : ℕ) (v : V n),
    ι n v * ι n v = algebraMap ℝ (Cl n) (-⟪v, v⟫_ℝ)

def ι_anticommutator : Prop :=
  ∀ (n : ℕ) (v w : V n),
    ι n v * ι n w + ι n w * ι n v = algebraMap ℝ (Cl n) (-2 * ⟪v, w⟫_ℝ)

/-- Every ordered pair of unit vectors gives a generator of the subgroup of units. -/
def exists_spinGenerator : Prop :=
  ∀ (n : ℕ) (u v : V n), ‖u‖ = 1 → ‖v‖ = 1 →
    ∃ s ∈ spinGenerators n, (s : Cl n) = ι n u * ι n v

abbrev SpaceFamilyType : Type 1 := ℕ → Type
abbrev QuadraticFormType : Type := (n : ℕ) → QuadraticForm ℝ (V n)
abbrev VectorInclusionType : Type := (n : ℕ) → V n →ₗ[ℝ] Cl n
abbrev CliffordTopologyType : Type := (n : ℕ) → TopologicalSpace (Cl n)
abbrev SpinGeneratorsType : Type := (n : ℕ) → Set (Cl n)ˣ
abbrev SpinSubgroupType : Type := (n : ℕ) → Subgroup (Cl n)ˣ
abbrev SpinValType : Type := {n : ℕ} → SpinGroup n → Cl n
abbrev SpinTopologyType : Type := (n : ℕ) → TopologicalSpace (SpinGroup n)
abbrev HermitianPairingType : Type (u + 1) :=
  {S : Type u} → [NormedAddCommGroup S] → [InnerProductSpace ℂ S] → S → S → ℂ
abbrev CliffordModuleType : Type (u + 1) :=
  (n : ℕ) → (S : Type u) → [NormedAddCommGroup S] → [InnerProductSpace ℂ S] →
    [FiniteDimensional ℂ S] → Type u

abbrev cliffordModuleValue (n : ℕ) (S : Type u) [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] : Type u :=
  CliffordModule n S

end Geo0702.CliffordSpec
