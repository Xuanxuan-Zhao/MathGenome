import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Strata
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_DimensionRules
import Mathlib.Topology.OpenPartialHomeomorph.Basic

namespace Specs.JointGeometry.GEO13_FaultCharts

open Set Filter
open scoped Topology
open GEO13_Strata GEO13_OMin GEO13_Dimension

universe v w

local notation "Coords" => fun n : ℕ => Fin n → ℝ
local notation "Euc" => fun n : ℕ => EuclideanSpace ℝ (Fin n)

noncomputable section

/-- Matrix entries in the canonical orthonormal coordinate basis, indexed by
row and column. -/
def projectionEntries {n : ℕ} (P : Euc n →L[ℝ] Euc n) (ij : Fin n × Fin n) : ℝ :=
  (P (EuclideanSpace.single ij.2 1)) ij.1

def tangentProjectionDefinableStatement : Prop :=
  ∀ {n d p : ℕ} (E : Expansion.{0,v,w} ℝ) {S : Set (Coords n)},
    IsDefinableManifold E p d S →
    DefinableMap E (fun x : S => projectionEntries (tangentProjection S x.val))

def whitneyFaultsDefinableStatement : Prop :=
  ∀ {n dS dT p : ℕ} (E : Expansion.{0,v,w} ℝ) {S T : Set (Coords n)},
    IsDefinableManifold E p dS S → IsDefinableManifold E p dT T →
    Disjoint S T → T ⊆ closure S →
    Definable E {y | WhitneyAFault S T y} ∧ Definable E {y | WhitneyBFault S T y}

/-- The local form of ambient-coordinate invariance. The open source discards
only points away from the tested limit point. -/
def whitneyFaultsInvarianceStatement : Prop :=
  ∀ {n : ℕ} {S T : Set (Coords n)} {y : Coords n}
    (e : OpenPartialHomeomorph (Coords n) (Coords n)),
    y ∈ T → y ∈ e.source → Disjoint S T → T ⊆ closure S →
    ContDiffOn ℝ 1 e e.source → ContDiffOn ℝ 1 e.symm e.target →
    let S' := e '' (S ∩ e.source)
    let T' := e '' (T ∩ e.source)
    (WhitneyAFault S T y ↔ WhitneyAFault S' T' (e y)) ∧
    (WhitneyBFault S T y ↔ WhitneyBFault S' T' (e y))

/-- A full-dimensional definable subset of the lower manifold contains a
nonempty relatively open patch. The coordinates and shear of the displayed
chart flatten the lower manifold there. -/
def fullDimensionFlatPatchStatement : Prop :=
  ∀ {n d p : ℕ} (E : Expansion.{0,v,w} ℝ) (F T : Set (Coords n)),
    IsOMinimal E → IsDefinableManifold E p d T →
    Definable E F → F ⊆ T → intrinsicDimension E F = (d : WithBot ℕ) →
    ∃ (y : Coords n) (e : Coords n ≃L[ℝ] (Coords d × Coords (n - d)))
      (U : Set (Coords d)) (f : Coords d → Coords (n - d)) (W : Set (Coords n))
      (V : Set (Coords d)),
      y ∈ F ∧ IsLocalSmoothGraph p T y e U f W ∧
      IsOpen V ∧ (e y).1 ∈ V ∧ V ⊆ U ∧
      (∀ q ∈ V, e.symm (q, f q) ∈ W ∩ F) ∧
      DefinableMap E (fun q : V => f q.val)

/-- Subtracting the graph in the normal coordinates gives a definable ambient
diffeomorphism on the cylinder over the patch. -/
def localGraphFlatteningStatement : Prop :=
  ∀ {n d p : ℕ} (E : Expansion.{0,v,w} ℝ) {T : Set (Coords n)} {x : Coords n}
    {e : Coords n ≃L[ℝ] (Coords d × Coords (n - d))}
    {U V : Set (Coords d)} {f : Coords d → Coords (n - d)} {W : Set (Coords n)},
    IsLocalSmoothGraph p T x e U f W → IsOpen V → V ⊆ U →
    (∀ q ∈ V, e.symm (q, f q) ∈ W) → DefinableMap E (fun q : V => f q.val) →
    ∃ h : OpenPartialHomeomorph (Coords n) (Coords n),
      h.source = {z | (e z).1 ∈ V} ∧ h.target = h.source ∧
      ContDiffOn ℝ (p : ℕ) h h.source ∧ ContDiffOn ℝ (p : ℕ) h.symm h.target ∧
      DefinableMap E (fun z : h.source => h z.val) ∧
      h '' ((T ∩ W) ∩ h.source) = (fun q => e.symm (q, 0)) '' V

end

end Specs.JointGeometry.GEO13_FaultCharts
