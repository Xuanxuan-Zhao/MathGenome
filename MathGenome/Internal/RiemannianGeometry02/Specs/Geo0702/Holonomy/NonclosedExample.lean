import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.IrrationalTransport
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.HolonomyLieGroups
import Mathlib.Analysis.Complex.Circle

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Holonomy.NonclosedExample

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open SmoothManifolds.LieBracketData
open P202.ConnectionData _root_.Geo0702.FrameData
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.IrrationalTransport
open Specs.Geo0702.Core.Frames Specs.Geo0702.Holonomy.Accessible
open Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.ImmersedGroup
open Specs.Geo0702.Holonomy.LeafBundle
open scoped Matrix
open scoped Specs.Geo0702.Holonomy.IrrationalTransport

/-- The two independent unit complex numbers act on the two real coordinate planes. -/
def torusMatrix (z : Circle × Circle) : Mat 4 :=
  !![(z.1 : ℂ).re, -(z.1 : ℂ).im, 0, 0;
     (z.1 : ℂ).im, (z.1 : ℂ).re, 0, 0;
     0, 0, (z.2 : ℂ).re, -(z.2 : ℂ).im;
     0, 0, (z.2 : ℂ).im, (z.2 : ℂ).re]

/-- The two-torus of block rotations in the ambient orthogonal group. -/
def rotationTorus : Set (O 4) :=
  (fun k : O 4 => (k : Mat 4)) ⁻¹' range torusMatrix

/-- The holonomy of the prescribed connection has the connected topology of the
accessible fibre. Its image in the ambient orthogonal group is a proper dense
subgroup of the block rotation torus. -/
def NonclosedExampleType : Prop :=
  ConnectionType ∧
  ∀ (rate : ℝ), Irrational rate →
  ∀ (b : LocalFrame bundle univ isOpen_univ) (C : Connection bundle)
    (g : SmoothFiberMetric bundle)
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form),
    IsStandardFrame b → HasPrescribedForm rate C b → ∀ hg : IsStandardMetric g,
    ∃ (L : SmoothManifold (dim 4) .euclidean (ULift.{0} (O 4)))
      (H : LieGroupStructure L)
      (F : FramePrincipal (fun k : ULift.{0} (O 4) => (k.down : Mat 4))
        g (fun _ => True) L H)
      (ω : FrameConnection F C) (X : CoordinateLiftFamily F ω),
      letI := F.topology
      ∀ p : Euclidean 2,
        let q : Subtype (fun _ : FrameTotal g => True) :=
          ⟨⟨p, ⟨LinearEquiv.refl ℝ (Euclidean 4), hg p⟩⟩, trivial⟩
        ∃ (D : OrbitAtlas.Atlas X.field q) (K : FiberGroup hC X q D),
          Nonempty (LeafPrincipal hC X q D K) ∧
          @ConnectedSpace K.subgroup K.topology ∧
          let ambient := ULift.down '' (K.subgroup : Set (ULift.{0} (O 4)))
          (fun k : O 4 => (k : Mat 4)) '' ambient = range (rotationValue rate) ∧
          closure ambient = rotationTorus ∧ ambient ⊂ rotationTorus ∧ ¬ IsClosed ambient

end Specs.Geo0702.Holonomy.NonclosedExample
