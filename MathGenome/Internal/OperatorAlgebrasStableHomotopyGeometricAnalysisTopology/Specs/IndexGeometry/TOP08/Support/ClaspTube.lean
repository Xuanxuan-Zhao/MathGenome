import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ClaspOrientation

noncomputable section
open scoped Manifold ContDiff Topology
open Filter IndexGeometry.GEO12 JointTopology.Homotopy.HCover.Spec
namespace IndexGeometry.TOP08.ClaspTubeSpec
open ClaspSpec ClaspThickeningSpec ClaspOrientationSpec
set_option maxHeartbeats 1200000
variable {L : Level}
abbrev projection (L : Level) : Total L.base → L.M := fun x => x.1

/-- Differential of the tube chart, written in the preferred tangent coordinates. -/
def tubeD (L : Level) (e : Box L → L.M) (z : Box L) : Box L →ₗ[ℝ] V L :=
  (mfderiv 𝓘(ℝ,Box L) L.M.model e z).toLinearMap

/-- Coordinates on a thin tube. The second sheet is at height 1 and the
first crosses the axis at 0. A reparametrization can compress [-1,0] into
an arbitrarily short terminal segment. Only a central strip is used.
The local coordinates and frame coefficients may be extended with cutoffs. -/
structure Data (A : Config L) (r : Request L) where
  U : Set (Point L)
  opened : IsOpen U
  small : U ⊆ r.patch
  center : r.second ∈ U
  v : Point L → Block L
  origin : v r.second = 0
  inj : Set.InjOn v U
  coord : ∀ i, ContMDiff L.S.model 𝓘(ℝ,Block L) ∞ (fun x => v (i,x))
  edge : ∀ p ∉ U, ∀ᶠ q in 𝓝 p, q ∈ U → 1 < (∑ i, v q i ^ 2)
  e : Box L → L.M
  smooth : ContMDiff 𝓘(ℝ,Box L) L.M.model ∞ e
  initial : ∀ p ∈ U, e (0,v p,1) = A.f p
  interior : ∀ p ∈ U, ∀ z : ℝ, |z| ≤ 1 → e (0,v p,z) ∈ L.M.model.interior L.M
  regular : ∀ p ∈ U, ∀ z : ℝ, |z| ≤ 1 → Function.Bijective (tubeD L e (0,v p,z))
  separate : ∀ p ∈ U, ∀ q ∈ U, ∀ z w : ℝ, |z| ≤ 1 → |w| ≤ 1 →
    e (0,v p,z) = e (0,v q,w) → v p = v q
  clear : ∀ p ∈ U, ∀ q ∉ U, ∀ z : ℝ, |z| ≤ 1 →
    (e (0,v p,z) = A.f q ↔ p = r.second ∧ q = r.first ∧ z = 0)
  c : Point L → N L →ₗ[ℝ] Box L
  coeff : ∀ i w, ContMDiff L.S.model 𝓘(ℝ,Box L) ∞ (fun x => c (i,x) w)
  normal : ∀ p ∈ U, (tubeD L e (0,v p,1)).comp (c p) = A.frame p
  axis : C(ℝ,Total L.base)
  axis_proj : ∀ z, projection L (axis z) = e (0,0,z)
  depart : axis 1 = A.lift r.second
  arrive : axis 0 = prepend r.label⁻¹ (A.lift r.first)
  sign : orientationTest r (A.f r.first) (spatial A r.first) 0
    (plane L e (fun x => v (r.second.1,x)) r.second.2) (de L e (0,0,-4))

def normalize : Prop :=
  ∀ (L : Level) (A : Config L) (r : Request L), IsCoveringMap (projection L) →
    LocalData A r → Nonempty (Data A r)

end IndexGeometry.TOP08.ClaspTubeSpec
