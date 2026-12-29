import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegerFlatMetric
import Mathlib.Analysis.Normed.Group.Completion

noncomputable section
open UniformSpace Filter Topology
open scoped ENNReal
namespace A056.Flat

-- The two facts are discharged by the upstream theorems in the implementation.
section
variable [hl : Fact IntegerFlatMetric.Spec.laws]

def gauge (N : ℕ) (m : ℤ) : AddGroupNorm (PolyhedralChain N m) where
  toFun A := (polyhedralFlat A).toReal
  map_zero' := by rw [((hl.out (0 : PolyhedralChain N m)).2.2.2.1).mpr rfl, ENNReal.toReal_zero]
  neg' A := congrArg ENNReal.toReal (hl.out A).2.2.1
  add_le' A B := (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨(hl.out A).2.1.ne,(hl.out B).2.1.ne⟩)
    ((hl.out A).2.2.2.2 B)).trans ENNReal.toReal_add_le
  eq_zero_of_map_eq_zero' A h := (hl.out A).2.2.2.1.mp
    (((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (hl.out A).2.1.ne)

local instance group (N : ℕ) (m : ℤ) : NormedAddCommGroup (PolyhedralChain N m) :=
  (gauge N m).toNormedAddCommGroup
local instance uniform (N : ℕ) (m : ℤ) : UniformSpace (PolyhedralChain N m) :=
  (group N m).toMetricSpace.toPseudoMetricSpace.toUniformSpace
local instance topology (N : ℕ) (m : ℤ) : TopologicalSpace (PolyhedralChain N m) :=
  (uniform N m).toTopologicalSpace
local instance compatible (N : ℕ) (m : ℤ) : IsUniformAddGroup (PolyhedralChain N m) :=
  inferInstance

abbrev Chain (N : ℕ) (m : ℤ) := Completion (PolyhedralChain N m)

variable {N : ℕ} {m : ℤ}

def embed (A : PolyhedralChain N m) : Chain N m := ↑A

def norm (A : Chain N m) : ℝ≥0∞ := ENNReal.ofReal ‖A‖

def mass (A : Chain N m) : ℝ≥0∞ :=
  ⨅ (P : ℕ → PolyhedralChain N m) (_ : Tendsto (fun i => embed (P i)) atTop (𝓝 A)),
    liminf (fun i => polyhedralMass (P i)) atTop

/-- Ambient closed subgroup, in particular for every IsChainBox K. -/
def inSet (K : Set (E N)) (m : ℤ) : AddSubgroup (Chain N m) :=
  (AddSubgroup.closure {A | ∃ P : PolyhedralChain N m, P.val ∈ polyhedralIn K m ∧
    embed P = A}).topologicalClosure

variable [hb : Fact PolyhedralOperations.Spec.boundary]

def polyBoundary (N : ℕ) (m : ℤ) : PolyhedralChain N m →+ PolyhedralChain N (m-1) where
  toFun A := ⟨currentBoundary A.val, hb.out A.property⟩
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)

def boundary (A : Chain N m) : Chain N (m-1) := Completion.map (polyBoundary N m) A

def normalMass (A : Chain N m) : ℝ≥0∞ := mass A + mass (boundary A)

end

namespace Spec
attribute [local instance] group uniform topology compatible

def realization : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
    ∀ (N : ℕ) (m : ℤ),
      (∀ P : PolyhedralChain N m, norm (embed P) = polyhedralFlat P ∧
        boundary (embed P) = embed (polyBoundary N m P)) ∧
      LipschitzWith 1 (boundary (N := N) (m := m)) ∧
      (∀ A B : Chain N m, boundary (A+B) = boundary A + boundary B) ∧
      (m < 0 ∨ (N : ℤ) < m → Subsingleton (Chain N m))

def conventions : Prop :=
  SimplexStokesSpec.boundary ∧ SimplexStokesSpec.point ∧ SimplexStokesSpec.degenerate ∧
  PolyhedralOperations.Spec.points ∧ PolyhedralOperations.Spec.refinement ∧
  PolyhedralDataSpec.polyhedral_outside ∧ IntegerFlatMetric.Spec.metric
def ChainType := [Fact IntegerFlatMetric.Spec.laws] → ℕ → ℤ → Type
def ChainValue : ChainType := @A056.Flat.Chain

def embedType := [Fact IntegerFlatMetric.Spec.laws] → {N : ℕ} → {m : ℤ} → PolyhedralChain N m → Chain N m
def embedValue : embedType := @A056.Flat.embed

def normType := [Fact IntegerFlatMetric.Spec.laws] → {N : ℕ} → {m : ℤ} → Chain N m → ℝ≥0∞
def normValue : normType := @A056.Flat.norm

def massType := [Fact IntegerFlatMetric.Spec.laws] → {N : ℕ} → {m : ℤ} → Chain N m → ℝ≥0∞
def massValue : massType := @A056.Flat.mass

def inSetType := [Fact IntegerFlatMetric.Spec.laws] → {N : ℕ} → Set (E N) → (m : ℤ) → AddSubgroup (Chain N m)
def inSetValue : inSetType := @A056.Flat.inSet

def polyBoundaryType := [Fact PolyhedralOperations.Spec.boundary] → (N : ℕ) → (m : ℤ) → PolyhedralChain N m →+ PolyhedralChain N (m-1)
def polyBoundaryValue : polyBoundaryType := @A056.Flat.polyBoundary

def boundaryType := [Fact IntegerFlatMetric.Spec.laws] → {N : ℕ} → {m : ℤ} → [Fact PolyhedralOperations.Spec.boundary] → Chain N m → Chain N (m-1)
def boundaryValue : boundaryType := @A056.Flat.boundary

def normalMassType := [Fact IntegerFlatMetric.Spec.laws] → {N : ℕ} → {m : ℤ} → [Fact PolyhedralOperations.Spec.boundary] → Chain N m → ℝ≥0∞
def normalMassValue : normalMassType := @A056.Flat.normalMass

end Spec
end A056.Flat
