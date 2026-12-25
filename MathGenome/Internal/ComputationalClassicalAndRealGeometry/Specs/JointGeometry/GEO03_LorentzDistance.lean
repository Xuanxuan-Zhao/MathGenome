import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_HyperbolicModel
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.LinearAlgebra.Span.Basic

/-! Lorentz sections and intrinsic distances for the upper unit hyperboloid. -/
set_option autoImplicit false

namespace JointGeometry.LorentzDistanceSpecs

open SmoothManifolds.AtlasData
open P202.ConnectionData P202.LeviCivitaData P202.MetricData P202.ModelPolarData
open P202.HyperboloidData (Ambient)
open SpaceFormSpecs

/-- Signature (1,1) in an orthonormal basis. The Gram matrix
`diag(-1, 1)` forces the two spanning vectors to be independent. -/
def IsLorentzPlane {n : ℕ} (W : Submodule ℝ (Ambient n)) : Prop :=
  ∃ p e : Ambient n, lorentz p p = -1 ∧ lorentz p e = 0 ∧ lorentz e e = 1 ∧
    W = Submodule.span ℝ {p, e}

def IsLorentzPlaneType := {n : ℕ} → Submodule ℝ (Ambient n) → Prop

def IsLorentzPlaneValue : IsLorentzPlaneType := @IsLorentzPlane

/-- Complete geodesic images are precisely the upper-sheet sections of
two-dimensional subspaces on which the form has signature (1,1). -/
def geodesicLine_iffType : Prop :=
  ∀ {n : ℕ} {S : SmoothManifold n .euclidean (Hyperboloid n)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)},
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ L : Set (Hyperboloid n),
      IsGeodesicLine g C L ↔
        ∃ W : Submodule ℝ (Ambient n), IsLorentzPlane W ∧ L = {p | p.val ∈ W}

/-- The intrinsic length distance in the induced unit hyperboloid metric. -/
def distance_eqType : Prop :=
  ∀ {n : ℕ} {S : SmoothManifold n .euclidean (Hyperboloid n)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)},
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ p q : Hyperboloid n, lengthDistance g p q = Real.arcosh (-lorentz p.val q.val)

/-- A distinct endpoint determines a unique Lorentz-unit radial direction
from its center, at positive radial parameter. -/
def radial_directionType : Prop :=
  ∀ {n : ℕ} (p q : Hyperboloid n), q ≠ p →
    let r := Real.arcosh (-lorentz p.val q.val)
    0 < r ∧ ∃! e : Ambient n, lorentz p.val e = 0 ∧ lorentz e e = 1 ∧
      q.val = Real.cosh r • p.val + Real.sinh r • e

end JointGeometry.LorentzDistanceSpecs
