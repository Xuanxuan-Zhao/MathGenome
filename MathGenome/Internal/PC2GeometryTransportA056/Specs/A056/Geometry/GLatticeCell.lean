import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeData
import Mathlib.Algebra.Module.ZLattice.Covolume

open MeasureTheory
open scoped ENNReal
namespace A056.GLattice.Spec

def lattice_discrete : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n), DiscreteTopology (lattice B)

def lattice_isZLattice : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n) [DiscreteTopology (lattice B)], IsZLattice ℝ (lattice B)

def lattice_countable : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n), Countable (lattice B)

def lattice_finite_inter : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n) {s : Set (E n)}, Bornology.IsBounded s →
    (s ∩ (lattice B : Set (E n))).Finite

def cell_eq_fundamentalDomain : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n), cell B = ZSpan.fundamentalDomain (columns B)

def cell_partition : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n) (x : E n), ∃! v : lattice B, x - (v : E n) ∈ cell B

def cell_measurable : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n), MeasurableSet (cell B)

def cell_isAddFundamentalDomain : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n),
    IsAddFundamentalDomain (lattice B).toAddSubgroup (cell B) (euclideanVolume n)

def covolume_eq_det : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n), covolume B = ENNReal.ofReal |B.toLinearMap.det|

def translate_cell_volume : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n) (v : E n),
    euclideanVolume n ((v + ·) '' cell B) = covolume B

def covolume_eq_zlattice : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n),
    covolume B = ENNReal.ofReal (ZLattice.covolume (lattice B) (euclideanVolume n))

def covolume_congr : Prop :=
  ∀ {n : ℕ} (B C : E n ≃ₗ[ℝ] E n), lattice B = lattice C → covolume B = covolume C

end A056.GLattice.Spec
